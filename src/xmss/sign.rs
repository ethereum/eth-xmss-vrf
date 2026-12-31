//! Signing (`Sign`): `PRF_msg`, WOTS+C randomizer grinding, and Merkle authentication paths
//! (requires `std`).

use super::keygen::{
    ActiveSubtree, CACHED_LEVEL, SecretKey, SkPrf, Tree, above, subtree, surrogate, wots_secrets,
};
use super::primitives::{DIGEST_INPUT_LEN, FRAME, chain, codeword, digest_input, truncate};
use super::verify::Signature;
use super::{
    Digest, LEAF_INDEX_SIZE, LOG_LIFETIME, LeafIndex, MAX_RANDOMIZER_TRIALS, MESSAGE_LEN, Message,
    N, PUBLIC_PARAM_LEN, PublicParam, RANDOMIZER_LEN, Randomizer, Seed, V,
};
use crate::Error;
use crate::keccak::{OUT_LEN, hash_many, hash_parts, wipe};

impl SecretKey {
    /// Precomputes and caches the bottom `2^13` subtree (~320 KiB of public digests) containing
    /// `leaf_index` so subsequent [`Self::sign`] calls in that subtree avoid the cold subtree
    /// build.
    ///
    /// Calling this method is optional: [`Self::sign`] lazily populates the 2-slot cache on
    /// demand. Calling `prepare_subtree(current_leaf)` on startup eliminates the first-signature
    /// latency spike, and calling `prepare_subtree(next_subtree_leaf)` on a background thread
    /// before crossing a `2^13` leaf boundary populates the secondary cache slot without blocking
    /// concurrent [`Self::sign`] calls on the currently active subtree.
    ///
    /// Subtree builds run outside the cache mutex so warm signatures never block; concurrent cold
    /// calls targeting the *same* uncached subtree perform duplicate builds and discard the extras
    /// outside the lock, so prefer calling `prepare_subtree` from a single task ahead of signing.
    ///
    /// Returns immediately without recomputing if the subtree containing `leaf_index` is already
    /// cached (or if the key has `log_lifetime == 0`).
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLeafIndex`] if `leaf_index` is outside the key's range, or
    /// [`Error::InvalidCache`] if the recomputed level-13 subtree root does not match the key's
    /// cached node at that index.
    pub fn prepare_subtree(&self, leaf_index: LeafIndex) -> Result<(), Error> {
        if !self.leaf_indices().contains(&leaf_index) {
            return Err(Error::InvalidLeafIndex { leaf_index });
        }
        self.tree
            .prepare_subtree(&self.public_key.public_param, &self.key_seed, leaf_index)
    }

    /// Signs `message` deterministically at `leaf_index`. Never sign two different messages at the
    /// same leaf index.
    ///
    /// Lazily caches up to two bottom `2^13` subtrees (~320 KiB of public digests per slot) in
    /// memory until the key is dropped or evicted by newer subtrees. Call
    /// [`Self::prepare_subtree`] ahead of startup or a `2^13` boundary to avoid the cold subtree
    /// build on the signing critical path. Subtree builds run outside the cache mutex so
    /// background preparation never blocks warm signatures (simultaneous cold misses on the same
    /// uncached subtree may perform duplicate builds and drop extras outside the lock).
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLeafIndex`] if `leaf_index` is outside the key's range, or
    /// [`Error::InvalidCache`] if the recomputed level-13 subtree root does not match the key's
    /// cached node at that index.
    ///
    /// # Panics
    ///
    /// Panics if `2^32` randomizer trials find no codeword (probability `< exp(-2^15)`).
    pub fn sign(&self, message: &Message, leaf_index: LeafIndex) -> Result<Signature, Error> {
        if !self.leaf_indices().contains(&leaf_index) {
            return Err(Error::InvalidLeafIndex { leaf_index });
        }
        let pp = &self.public_key.public_param;
        let root = &self.public_key.merkle_root;
        let seed = &self.key_seed;
        let path = self.tree.path(pp, seed, leaf_index)?;
        let (randomizer, chain_values) =
            wots_sign(pp, root, seed, &self.sk_prf, leaf_index, message)
                .expect("an admissible encoding");
        Ok(Signature {
            leaf_index,
            randomizer,
            chain_values,
            path,
        })
    }
}

// ---------------------------------------------------------------------------
// WOTS+C signing & randomizer grinding
// ---------------------------------------------------------------------------

/// `Ots.sign`: grinds the deterministic randomizer `R_0 + c` and opens the WOTS chains.
fn wots_sign(
    pp: &PublicParam,
    root: &Digest,
    seed: &Seed,
    sk_prf: &SkPrf,
    e: LeafIndex,
    message: &Message,
) -> Option<(Randomizer, [Digest; V])> {
    let base = first_randomizer(sk_prf, pp, e, message);
    let template = digest_input(&[0; RANDOMIZER_LEN], pp, root, e, message);
    let (c, x) = least_trial(&template, &base)?;
    Some((randomizer_plus(&base, c), wots_open(pp, seed, e, &x)))
}

/// `PRF_msg`: initial signature randomizer
/// `Truncate_n(Keccak256(SK.prf | P | FRAME | M | BE32(e)))`.
fn first_randomizer(
    sk_prf: &SkPrf,
    pp: &PublicParam,
    e: LeafIndex,
    message: &Message,
) -> Randomizer {
    truncate(hash_parts(&[
        sk_prf,
        pp,
        &FRAME,
        message,
        &e.to_be_bytes(),
    ]))
}
const _: () = assert!(32 + PUBLIC_PARAM_LEN + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE == 116);

/// Candidate randomizers hashed per SIMD batch while grinding.
const GRIND_BATCH: usize = 64;

/// Finds the smallest `c < MAX_RANDOMIZER_TRIALS` such that `base + c` produces a valid codeword.
fn least_trial(
    template: &[u8; DIGEST_INPUT_LEN],
    base: &Randomizer,
) -> Option<(u64, [u8; V])> {
    let mut batch_inputs = [*template; GRIND_BATCH];
    let mut batch_digests = [[0u8; OUT_LEN]; GRIND_BATCH];

    let mut first = 0u64;
    while first < MAX_RANDOMIZER_TRIALS {
        let count = (MAX_RANDOMIZER_TRIALS - first).min(GRIND_BATCH as u64) as usize;
        for (i, input) in batch_inputs[..count].iter_mut().enumerate() {
            input[..RANDOMIZER_LEN].copy_from_slice(&randomizer_plus(base, first + i as u64));
        }
        hash_many(
            batch_inputs[..count].as_flattened(),
            DIGEST_INPUT_LEN,
            batch_digests[..count].as_flattened_mut(),
        );
        for (i, digest) in batch_digests[..count].iter().enumerate() {
            if let Some(x) = codeword(digest) {
                return Some((first + i as u64, x));
            }
        }
        first += count as u64;
    }
    None
}

/// Adds `offset` to the 160-bit big-endian randomizer `base` modulo `2^160`.
fn randomizer_plus(base: &Randomizer, offset: u64) -> Randomizer {
    let high_bytes: [u8; 4] = base[..4].try_into().unwrap();
    let low_bytes: [u8; 16] = base[4..].try_into().unwrap();
    let (low, carry) = u128::from_be_bytes(low_bytes).overflowing_add(u128::from(offset));
    let high = u32::from_be_bytes(high_bytes).wrapping_add(u32::from(carry));

    let mut out = [0u8; RANDOMIZER_LEN];
    out[..4].copy_from_slice(&high.to_be_bytes());
    out[4..].copy_from_slice(&low.to_be_bytes());
    out
}
const _: () = assert!(RANDOMIZER_LEN == 4 + 16);

/// Opens each WOTS chain of `leaf_index` to position `digits[i]`, wiping the secret chain starts.
fn wots_open(
    pp: &PublicParam,
    seed: &Seed,
    leaf_index: LeafIndex,
    digits: &[u8; V],
) -> [Digest; V] {
    let mut chain_starts = [[0u8; N]; V];
    wots_secrets(pp, seed, leaf_index, &mut chain_starts);
    let opened = core::array::from_fn(|i| {
        chain(pp, leaf_index, i, 0..usize::from(digits[i]), chain_starts[i])
    });
    wipe(&mut chain_starts);
    opened
}

// ---------------------------------------------------------------------------
// Merkle authentication path
// ---------------------------------------------------------------------------

fn copy_lower_path(
    lower: &[Vec<Digest>],
    subtree_idx: u32,
    leaf: LeafIndex,
    dst: &mut [Digest],
) {
    for (level, slot) in dst.iter_mut().enumerate() {
        let sibling = above(leaf, level) ^ 1;
        let first = subtree_idx << (CACHED_LEVEL - level);
        *slot = lower[level][(sibling - first) as usize];
    }
}

impl Tree {
    fn lock_subtrees(&self) -> std::sync::MutexGuard<'_, [Option<ActiveSubtree>; 2]> {
        self.subtrees.lock().unwrap_or_else(|poisoned| {
            self.subtrees.clear_poison();
            poisoned.into_inner()
        })
    }

    fn build_and_verify_subtree(
        &self,
        pp: &PublicParam,
        seed: &Seed,
        subtree_idx: u32,
        leaf: LeafIndex,
    ) -> Result<ActiveSubtree, Error> {
        let levels = subtree(pp, seed, self.log_lifetime, leaf);
        if levels[CACHED_LEVEL][0] != self.upper[0][subtree_idx as usize] {
            return Err(Error::InvalidCache);
        }
        Ok(ActiveSubtree {
            index: subtree_idx,
            levels,
        })
    }

    /// Precomputes and caches the bottom `2^CACHED_LEVEL` subtree containing `leaf` outside the
    /// cache lock so concurrent warm `path()` lookups never block.
    fn prepare_subtree(
        &self,
        pp: &PublicParam,
        seed: &Seed,
        leaf: LeafIndex,
    ) -> Result<(), Error> {
        let subtree_idx = above(leaf, CACHED_LEVEL);
        if (self.log_lifetime as usize).min(CACHED_LEVEL) == 0 {
            self.build_and_verify_subtree(pp, seed, subtree_idx, leaf)?;
            return Ok(());
        }
        {
            let cache = self.lock_subtrees();
            if cache
                .iter()
                .any(|slot| slot.as_ref().is_some_and(|entry| entry.index == subtree_idx))
            {
                return Ok(());
            }
        }
        let built = self.build_and_verify_subtree(pp, seed, subtree_idx, leaf)?;
        let evicted = {
            let mut cache = self.lock_subtrees();
            if cache
                .iter()
                .any(|slot| slot.as_ref().is_some_and(|entry| entry.index == subtree_idx))
            {
                Some(built)
            } else if cache[0].is_none() {
                cache[0] = Some(built);
                None
            } else {
                // Keep primary active slot 0 intact; place prepared subtree in secondary slot 1.
                cache[1].replace(built)
            }
        };
        drop(evicted);
        Ok(())
    }

    /// Authentication path for `leaf` (32 siblings, bottom-up).
    ///
    /// Lazily caches up to two bottom `2^CACHED_LEVEL` subtrees in memory (`[primary, secondary]`)
    /// so subsequent signatures in the same subtree—and boundary crossings into a prepared next
    /// subtree—reuse cached nodes without recomputing `2^13` leaves.
    fn path(
        &self,
        pp: &PublicParam,
        seed: &Seed,
        leaf: LeafIndex,
    ) -> Result<[Digest; LOG_LIFETIME], Error> {
        let mut path = [[0u8; N]; LOG_LIFETIME];
        let lower_levels = (self.log_lifetime as usize).min(CACHED_LEVEL);
        if lower_levels == 0 {
            self.build_and_verify_subtree(pp, seed, 0, leaf)?;
        } else {
            let subtree_idx = above(leaf, CACHED_LEVEL);
            let hit = {
                let mut cache = self.lock_subtrees();
                if let Some(entry) = cache[0].as_ref().filter(|e| e.index == subtree_idx) {
                    copy_lower_path(&entry.levels, subtree_idx, leaf, &mut path[..lower_levels]);
                    true
                } else if let Some(entry) = cache[1].as_ref().filter(|e| e.index == subtree_idx) {
                    copy_lower_path(&entry.levels, subtree_idx, leaf, &mut path[..lower_levels]);
                    // Promote secondary/prepared slot to primary (MRU) on boundary crossing.
                    cache.swap(0, 1);
                    true
                } else {
                    false
                }
            };
            if !hit {
                let built = self.build_and_verify_subtree(pp, seed, subtree_idx, leaf)?;
                copy_lower_path(&built.levels, subtree_idx, leaf, &mut path[..lower_levels]);
                let evicted = {
                    let mut cache = self.lock_subtrees();
                    if cache[0].as_ref().is_some_and(|e| e.index == subtree_idx) {
                        Some(built)
                    } else if cache[1].as_ref().is_some_and(|e| e.index == subtree_idx) {
                        cache.swap(0, 1);
                        Some(built)
                    } else {
                        let prev_primary = cache[0].replace(built);
                        core::mem::replace(&mut cache[1], prev_primary)
                    }
                };
                drop(evicted);
            }
        }
        for (offset, slot) in path[lower_levels..].iter_mut().enumerate() {
            let level = lower_levels + offset;
            if level >= self.log_lifetime as usize {
                debug_assert_eq!(above(leaf, level), 0);
                *slot = surrogate(pp, seed, level);
            } else {
                let sibling = above(leaf, level) ^ 1;
                *slot = self.upper[level - CACHED_LEVEL][sibling as usize];
            }
        }
        Ok(path)
    }
}

#[cfg(test)]
mod tests {
    use super::super::keygen::key_values;
    use super::super::primitives::{
        adrs, chain_step, digits, message_digest, node, wots_pk,
    };
    use super::super::verify::{
        PublicKey, chain_ends,
        tests::{KNOWN_LEAF_INDEX, known_answer, known_seed_and_message, unhex},
        verify_merkle_proof,
    };
    use super::super::{SEED_LEN, SIGNATURE_LEN, TARGET_SUM};
    use super::*;
    use crate::keccak::{hash, shake256};
    use rand::{Rng, SeedableRng, rngs::StdRng};

    fn randomizer_of_sum(
        pp: &PublicParam,
        root: &Digest,
        e: LeafIndex,
        message: &Message,
        sum: usize,
    ) -> (Randomizer, [u8; V]) {
        for c in 0u64.. {
            let r = randomizer_plus(&[0; RANDOMIZER_LEN], c);
            let x = digits(&message_digest(&r, pp, root, e, message));
            if x.iter().map(|&d| usize::from(d)).sum::<usize>() == sum {
                return (r, x);
            }
        }
        unreachable!()
    }

    fn least_trial_key() -> (SkPrf, PublicParam, Digest, LeafIndex) {
        let (pp, sk_prf) = key_values(&[7; 32], &(0..=u32::MAX));
        (*sk_prf, pp, [0x5a; N], 5)
    }

    fn least_trial_message(k: u32) -> Message {
        let mut message = [0; MESSAGE_LEN];
        message[..4].copy_from_slice(&k.to_le_bytes());
        message
    }

    fn made_up_level() -> Vec<Digest> {
        (0..1u32 << (LOG_LIFETIME - CACHED_LEVEL))
            .map(|j| core::array::from_fn(|k| j.to_le_bytes().get(k).copied().unwrap_or(0)))
            .collect()
    }

    #[test]
    fn randomizer_plus_carries() {
        let mut base = [0xff; RANDOMIZER_LEN];
        let mut expected = [0; RANDOMIZER_LEN];
        expected[RANDOMIZER_LEN - 1] = 1;
        assert_eq!(randomizer_plus(&base, 2), expected);

        base[..4].copy_from_slice(&[0, 0, 0, 7]);
        let mut expected = [0; RANDOMIZER_LEN];
        expected[3] = 8;
        assert_eq!(randomizer_plus(&base, 1), expected);
    }

    #[test]
    fn sign_takes_the_least_trial() {
        let (sk_prf, pp, root, e) = least_trial_key();
        let message = least_trial_message(1716);
        let base = first_randomizer(&sk_prf, &pp, e, &message);
        let trial = |c: u64| {
            codeword(&message_digest(
                &randomizer_plus(&base, c),
                &pp,
                &root,
                e,
                &message,
            ))
        };
        let (least, x) = least_trial(
            &digest_input(&[0; RANDOMIZER_LEN], &pp, &root, e, &message),
            &base,
        )
        .unwrap();
        assert_eq!(trial(least), Some(x));
        assert!((0..least).all(|c| trial(c).is_none()));
        let batch_end = (least / GRIND_BATCH as u64 + 1) * GRIND_BATCH as u64;
        assert!(
            (least + 1..batch_end).any(|c| trial(c).is_some()),
            "two codewords in one batch"
        );
        assert_eq!(
            wots_sign(&pp, &root, &[7; 32], &sk_prf, e, &message)
                .unwrap()
                .0,
            randomizer_plus(&base, least)
        );
    }

    #[test]
    fn first_randomizer_binds_the_leaf_index() {
        let (sk_prf, pp, _, e) = least_trial_key();
        let message = least_trial_message(0);
        assert_ne!(
            first_randomizer(&sk_prf, &pp, e, &message),
            first_randomizer(&sk_prf, &pp, e + 1, &message)
        );
    }

    #[test]
    fn verify_binds_the_leaf_index() {
        let (seed, message) = ([3; SEED_LEN], [9; MESSAGE_LEN]);
        let sk = SecretKey::from_seed(&seed, 3).unwrap();
        let pk = sk.public_key;
        let (pp, root) = (&pk.public_param, &pk.merkle_root);
        let signed = sk.sign(&message, 5).unwrap();
        let x = codeword(&message_digest(&signed.randomizer, pp, root, 5, &message)).unwrap();
        let moved = Signature {
            leaf_index: 6,
            randomizer: signed.randomizer,
            chain_values: wots_open(pp, &seed, 6, &x),
            path: sk.tree.path(pp, &seed, 6).unwrap(),
        };
        let leaf = wots_pk(pp, 6, &chain_ends(pp, 6, &x, &moved.chain_values));
        assert!(verify_merkle_proof(pp, 6, leaf, &moved.path, root));
        pk.verify(&message, &signed).unwrap();
        assert_eq!(
            pk.verify(&message, &moved),
            Err(Error::VerificationFailed { leaf_index: 6 })
        );
    }

    #[test]
    fn known_answer_verifies() {
        let (seed, message, pk, signature) = known_answer();
        pk.verify(&message, &signature).unwrap();
        let (pp, sk_prf) = key_values(&seed, &(0..=LeafIndex::MAX));
        assert_eq!(pk.public_param, pp);
        let one_time =
            wots_sign(&pp, &pk.merkle_root, &seed, &sk_prf, signature.leaf_index, &message)
                .unwrap();
        assert_eq!(one_time, (signature.randomizer, signature.chain_values));
    }

    #[test]
    fn full_tree_over_a_made_up_level() {
        let (key_seed, message, pk, signature) = known_answer();
        let (pp, e) = (&pk.public_param, signature.leaf_index);
        let mut level = made_up_level();
        level[above(e, CACHED_LEVEL) as usize] =
            subtree(pp, &key_seed, LOG_LIFETIME as u32, e)[CACHED_LEVEL][0];
        let sk = SecretKey::from_cache(&key_seed, LOG_LIFETIME as u32, &pk, level.as_flattened())
            .unwrap();
        let signed = sk.sign(&message, e).unwrap();
        sk.public_key.verify(&message, &signed).unwrap();
        // The bottom 10 levels of the real subtree match the pinned `known_answer.hex` path.
        assert_eq!(signed.path[..10], signature.path[..10]);
    }

    #[test]
    #[ignore]
    fn write_known_answers() {
        use std::fmt::Write;
        let (seed, message) = known_seed_and_message();
        let e = KNOWN_LEAF_INDEX;
        let (pp, sk_prf) = key_values(&seed, &(0..=LeafIndex::MAX));
        let mut level = made_up_level();
        let b = LOG_LIFETIME as u32;
        level[above(e, CACHED_LEVEL) as usize] = subtree(&pp, &seed, b, e)[CACHED_LEVEL][0];
        let tree = Tree::load(&pp, &seed, b, level.as_flattened()).unwrap();
        let pk = PublicKey {
            public_param: pp,
            merkle_root: tree.root(),
        };
        let sk = SecretKey {
            key_seed: seed,
            sk_prf: *sk_prf,
            public_key: pk,
            tree,
        };
        let signature = sk.sign(&message, e).unwrap();
        pk.verify(&message, &signature).unwrap();
        let hex = |bytes: &[u8]| {
            bytes.iter().fold(String::new(), |mut s, b| {
                write!(s, "{b:02x}").unwrap();
                s
            })
        };
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lean_xmss/");
        let (pkb, sigb) = (pk.to_bytes(), signature.to_bytes());
        std::fs::write(
            format!("{dir}known_answer.hex"),
            format!("{}\n{}\n", hex(&pkb), hex(&sigb)),
        )
        .unwrap();
        let mut lines = String::new();
        let mut case = |name: &str, pk: &[u8], message: &[u8], sig: &[u8]| {
            writeln!(lines, "{name} {} {} {}", hex(pk), hex(message), hex(sig)).unwrap();
        };
        let flip = |bytes: &[u8], at: usize| {
            let mut out = bytes.to_vec();
            out[at] ^= 1;
            out
        };
        let chains = LEAF_INDEX_SIZE + RANDOMIZER_LEN;
        let path = SIGNATURE_LEN - LOG_LIFETIME * N;
        for (name, at) in [
            ("leaf_index", 0),
            ("randomizer", LEAF_INDEX_SIZE),
            ("first_chain_value", chains),
            ("last_chain_value", path - 1),
            ("first_path_node", path),
            ("last_path_node", SIGNATURE_LEN - 1),
        ] {
            case(name, &pkb, &message, &flip(&sigb, at));
        }
        case("public_param", &flip(&pkb, 0), &message, &sigb);
        case("root", &flip(&pkb, N), &message, &sigb);
        case("message", &pkb, &flip(&message, 0), &sigb);
        for target in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let (randomizer, x) = randomizer_of_sum(&pp, &pk.merkle_root, e, &message, target);
            let forged = Signature {
                randomizer,
                chain_values: wots_open(&pp, &seed, e, &x),
                ..signature.clone()
            };
            case(
                &format!("digit_sum_{target}"),
                &pkb,
                &message,
                &forged.to_bytes(),
            );
        }
        std::fs::write(format!("{dir}known_answer_rejects.hex"), lines).unwrap();
    }

    /// The hash inputs byte by byte, from the layout alone, through `keccak256` directly: a chain step, a tree node, a
    /// one-time public key and the message digest with its digits, then a whole verification of a signature, with the
    /// key's derivation, the first randomizer and the revealed chain starts.
    #[test]
    fn hash_layout() {
        let pp: PublicParam = std::array::from_fn(|i| i as u8 + 1);
        let th = |input: &[u8]| -> Digest { hash(input)[..N].try_into().unwrap() };
        // `P | layer 0 | tree 0 | type | keypair | word2 | word3`, big endian.
        let prefix = |pp: &[u8], typ: u8, keypair: u32, word2: u32, word3: u32| {
            [
                pp,
                &[0; 9],
                &[typ],
                &keypair.to_be_bytes(),
                &word2.to_be_bytes(),
                &word3.to_be_bytes(),
            ]
            .concat()
        };
        assert_eq!(
            adrs(2, 0x0102_0304, 0x0506_0708, 0x090a_0b0c),
            [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
        );

        let (e, value) = (0x89ab_cdef, [9u8; N]);
        let input = [prefix(&pp, 0, e, 17, 2), value.to_vec()].concat();
        assert_eq!(input.len(), 62);
        assert_eq!(chain_step(&pp, e, 17, 2, &value), th(&input));
        let steps = chain(&pp, e, 17, 1..3, value);
        let one = th(&[prefix(&pp, 0, e, 17, 1), value.to_vec()].concat());
        assert_eq!(
            steps,
            th(&[prefix(&pp, 0, e, 17, 2), one.to_vec()].concat())
        );

        let (left, right) = ([3u8; N], [4u8; N]);
        let input = [
            prefix(&pp, 2, 0, 5, 0x0123_4567),
            left.to_vec(),
            right.to_vec(),
        ]
        .concat();
        assert_eq!(input.len(), 82);
        assert_eq!(node(&pp, 5, 0x0123_4567, &[left, right]), th(&input));

        let ends: [Digest; V] = std::array::from_fn(|i| [i as u8; N]);
        let input = [prefix(&pp, 1, e, 0, 0), ends.as_flattened().to_vec()].concat();
        assert_eq!(input.len(), 1642);
        assert_eq!(wots_pk(&pp, e, &ends), th(&input));

        let (r, root): (Randomizer, Digest) = ([0x11; N], [0x22; N]);
        let message: Message = std::array::from_fn(|i| i as u8);
        let context = b"leanXMSS:160-v1\0\0\0";
        let input = [
            &r[..],
            &pp,
            &root,
            &[0x00, 0x12],
            context,
            &message,
            &e.to_be_bytes(),
        ]
        .concat();
        assert_eq!(input.len(), 124);
        let digest = hash(&input);
        assert_eq!(message_digest(&r, &pp, &root, e, &message), digest);
        let msb_first: Vec<u8> = digest[..N]
            .iter()
            .flat_map(|b| [b >> 6, (b >> 4) & 3, (b >> 2) & 3, b & 3])
            .collect();
        assert_eq!(digits(&digest).to_vec(), msb_first);

        // A whole verification by the layout, with the key's derivation, its first randomizer and its revealed secrets.
        let test_message: Message = std::array::from_fn(|i| (i * 3 + 7) as u8);
        let seed = [6; SEED_LEN];
        let sk = SecretKey::from_seed(&seed, 2).unwrap();
        let (pk, leaf_index) = (sk.public_key().to_bytes(), 2u32);
        let bytes = sk.sign(&test_message, leaf_index).unwrap().to_bytes();
        let (pp, root) = (&pk[..N], &pk[N..]);
        assert_eq!(bytes[..4], leaf_index.to_be_bytes());
        let shake = |parts: &[&[u8]], len: usize| {
            let mut out = vec![0; len];
            shake256(parts, &mut out);
            out
        };
        // `P | SK.prf`: SHAKE256 of `"leanXMSS" | 0^4 | BE32(first) | BE32(last)`, the `KEYS` address, then the seed.
        let block = [
            &b"leanXMSS"[..],
            &[0; 4],
            &0u32.to_be_bytes(),
            &3u32.to_be_bytes(),
        ]
        .concat();
        let keys = shake(&[&block, &prefix(pp, 9, 0, 0, 0)[N..], &seed], N + 32);
        assert_eq!(keys[..N], *pp);
        // `R = R_0 + i`, big endian, `R_0` the first `n` bytes of Keccak-256(SK.prf | P | FRAME | M | BE32(e)), `i < 2^32`.
        let r_0 = [
            &keys[N..],
            pp,
            &[0x00, 0x12],
            context,
            &test_message,
            &leaf_index.to_be_bytes(),
        ]
        .concat();
        assert_eq!(r_0.len(), 116);
        let r_0 = hash(&r_0);
        let r = &bytes[4..4 + N];
        assert_eq!(r[..4], r_0[..4]);
        let r_lo = u128::from_be_bytes(r[4..].try_into().unwrap());
        let r_0_lo = u128::from_be_bytes(r_0[4..N].try_into().unwrap());
        assert!(r_lo.wrapping_sub(r_0_lo) < 1 << 32);

        let starts = shake(&[&prefix(pp, 5, leaf_index, 0, 0), &seed], V * N);
        let input = [
            r,
            pp,
            root,
            &[0x00, 0x12],
            context,
            &test_message,
            &leaf_index.to_be_bytes(),
        ]
        .concat();
        let digest = hash(&input);
        let x: Vec<u32> = digest[..N]
            .iter()
            .flat_map(|b| [b >> 6, (b >> 4) & 3, (b >> 2) & 3, b & 3])
            .map(u32::from)
            .collect();
        assert_eq!(x.iter().sum::<u32>(), 160);

        let (chains, path) = bytes[4 + N..].split_at(V * N);
        let mut ends = Vec::with_capacity(V * N);
        for (i, value) in chains.as_chunks::<N>().0.iter().enumerate() {
            // A chain opened at digit 0 reveals its start.
            if x[i] == 0 {
                assert_eq!(value, &starts[i * N..][..N]);
            }
            let mut current = value.to_vec();
            for j in x[i]..3 {
                current = th(&[prefix(pp, 0, leaf_index, i as u32, j), current].concat()).to_vec();
            }
            ends.extend_from_slice(&current);
        }

        let mut current = th(&[prefix(pp, 1, leaf_index, 0, 0), ends].concat());
        for (step, sibling) in path.as_chunks::<N>().0.iter().enumerate() {
            let z = step as u32 + 1;
            let idx = u64::from(leaf_index) >> step;
            let pair = if idx & 1 == 0 {
                [&current[..], sibling].concat()
            } else {
                [sibling, &current[..]].concat()
            };
            current = th(&[prefix(pp, 2, 0, z, (idx >> 1) as u32), pair].concat());
        }
        assert_eq!(current, root);
    }

    /// Reference implementation vectors with non-zero-based (shifted) leaf ranges (`python_key1_*`,
    /// `python_key2_*`), checked via `key_values` and `wots_sign` directly.
    #[test]
    fn reference_shifted_leaf_ranges() {
        let find_case = |target: &str| -> (PublicKey, Message, Signature) {
            let line = include_str!("../../tests/lean_xmss/reference.hex")
                .lines()
                .filter(|l| !l.starts_with('#'))
                .find(|l| l.starts_with(target) && l.as_bytes().get(target.len()) == Some(&b' '))
                .unwrap_or_else(|| panic!("missing reference case {target}"));
            let tokens: Vec<&str> = line.split(' ').collect();
            assert!(!tokens[2].starts_with('@'), "unexpected patch line for {target}");
            (
                PublicKey::from_bytes(&unhex(tokens[2])).unwrap(),
                unhex(tokens[3]).try_into().unwrap(),
                Signature::from_bytes(&unhex(tokens[4])).unwrap(),
            )
        };

        for (seed, leaves, names) in [
            (
                7,
                LeafIndex::MAX - 1023..=LeafIndex::MAX,
                &["python_key1_2", "python_key1_3"][..],
            ),
            (5, 0x0403_0000..=0x0403_03ff, &["python_key2_4"][..]),
        ] {
            let seed = [seed; SEED_LEN];
            let (pp, sk_prf) = key_values(&seed, &leaves);
            for &name in names {
                let (pk, message, reference) = find_case(name);
                let pk_bytes = pk.to_bytes();
                let (pk_pp, root) = pk_bytes.split_at(N);
                assert_eq!(pk_pp, &pp, "{name}");
                let (randomizer, chain_values) = wots_sign(
                    &pp,
                    root.try_into().unwrap(),
                    &seed,
                    &sk_prf,
                    reference.leaf_index(),
                    &message,
                )
                .unwrap();
                let sig_bytes = reference.to_bytes();
                assert_eq!(&sig_bytes[4..4 + RANDOMIZER_LEN], &randomizer, "{name}");
                assert_eq!(
                    &sig_bytes[4 + RANDOMIZER_LEN..4 + RANDOMIZER_LEN + V * N],
                    chain_values.as_flattened(),
                    "{name}"
                );
            }
        }
    }

    /// Detect changes to the encoding predicate through its grinding cost.
    #[test]
    #[ignore]
    fn encoding_grinding_bits() {
        let n = 1 << 26;
        let mut rng = StdRng::seed_from_u64(0);
        let hits = (0..n).filter(|_| codeword(&rng.random()).is_some()).count();
        let bits = (n as f64 / hits as f64).log2();
        println!("Average grinding bits: {bits:.1}");
        assert!(
            (15.9..16.9).contains(&bits),
            "grinding cost moved: {bits:.2} bits"
        );
    }

    fn cached_indices(sk: &SecretKey) -> [Option<u32>; 2] {
        let guard = sk.tree.subtrees.lock().unwrap();
        [
            guard[0].as_ref().map(|e| e.index),
            guard[1].as_ref().map(|e| e.index),
        ]
    }

    #[test]
    fn active_subtree_cache_reuses_and_evicts() {
        let seed = [0x42; SEED_LEN];
        let message = [0x77; MESSAGE_LEN];
        // b = 15 spans four bottom subtrees: indices 0..4 (0..32768).
        let sk = SecretKey::from_seed(&seed, 15).unwrap();
        let pk = sk.public_key();
        let pp = &pk.public_param;
        let cache_before = sk.cache_to_bytes();

        // Lazy: both slots unpopulated until the first signature.
        assert_eq!(cached_indices(&sk), [None, None]);

        // First sign in subtree 0 populates primary slot 0.
        let sig0 = sk.sign(&message, 0).unwrap();
        pk.verify(&message, &sig0).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0), None]);

        // Subsequent signs in subtree 0 verify cleanly without filling slot 1.
        for leaf in [1, 4096, 8191] {
            let sig = sk.sign(&message, leaf).unwrap();
            pk.verify(&message, &sig).unwrap();
            assert_eq!(cached_indices(&sk), [Some(0), None]);
        }

        // White-box sentinel proof: mutating cached leaf 2 is observed directly when computing
        // leaf 3's path (sibling = 2), proving zero recomputation.
        let sentinel = [0xFF; N];
        {
            let mut guard = sk.tree.subtrees.lock().unwrap();
            let entry = guard[0].as_mut().expect("subtree 0 cached");
            assert_ne!(entry.levels[0][2], sentinel);
            entry.levels[0][2] = sentinel;
        }
        assert_eq!(sk.tree.path(pp, &seed, 3).unwrap()[0], sentinel);

        // Out-of-range leaf fails without altering cached subtrees.
        assert_eq!(
            sk.sign(&message, 32768),
            Err(Error::InvalidLeafIndex { leaf_index: 32768 })
        );
        assert_eq!(cached_indices(&sk), [Some(0), None]);

        // Crossing into subtree 1 promotes 1 to primary slot 0 and demotes 0 to secondary slot 1.
        let sig_sub1 = sk.sign(&message, 8192).unwrap();
        pk.verify(&message, &sig_sub1).unwrap();
        assert_eq!(cached_indices(&sk), [Some(1), Some(0)]);

        // Hitting secondary slot 1 (subtree 0) reuses it directly and promotes 0 back to primary.
        assert_eq!(sk.tree.path(pp, &seed, 3).unwrap()[0], sentinel);
        assert_eq!(cached_indices(&sk), [Some(0), Some(1)]);

        // Mutate subtree 1 (currently in secondary slot 1), then sign subtree 2 -> evicts LRU (1).
        {
            let mut guard = sk.tree.subtrees.lock().unwrap();
            guard[1].as_mut().expect("subtree 1 cached").levels[0][2] = sentinel;
        }
        let sig_sub2 = sk.sign(&message, 16384).unwrap();
        pk.verify(&message, &sig_sub2).unwrap();
        assert_eq!(cached_indices(&sk), [Some(2), Some(0)]);

        // Signing subtree 1 again must rebuild it cleanly (discarding the evicted sentinel).
        let sig_sub1_leaf3 = sk.sign(&message, 8195).unwrap();
        assert_ne!(sig_sub1_leaf3.path[0], sentinel);
        pk.verify(&message, &sig_sub1_leaf3).unwrap();
        assert_eq!(cached_indices(&sk), [Some(1), Some(2)]);

        // Stepping back to subtree 0 rebuilds cleanly too (discarding the earlier sentinel).
        let sig0_again = sk.sign(&message, 0).unwrap();
        assert_eq!(sig0_again, sig0);
        let sig3 = sk.sign(&message, 3).unwrap();
        assert_ne!(sig3.path[0], sentinel);
        pk.verify(&message, &sig3).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0), Some(1)]);

        // Ephemeral subtrees are never serialized into `cache_to_bytes`.
        assert_eq!(sk.cache_to_bytes(), cache_before);

        // Reloading from cache starts empty and produces identical signatures across subtrees.
        let reloaded = SecretKey::from_cache_bytes(&seed, &pk, &cache_before).unwrap();
        assert_eq!(cached_indices(&reloaded), [None, None]);
        assert_eq!(reloaded.sign(&message, 8192).unwrap(), sig_sub1);
        assert_eq!(reloaded.sign(&message, 0).unwrap(), sig0);
    }

    #[test]
    fn prepare_subtree_warms_startup_and_boundary_without_blocking_sign() {
        let seed = [0x31; SEED_LEN];
        let message = [0x88; MESSAGE_LEN];
        let sentinel0 = [0xAA; N];
        let sentinel1 = [0xBB; N];
        let sk = SecretKey::from_seed(&seed, 15).unwrap();
        let pk = sk.public_key();
        let pp = &pk.public_param;

        // Invalid leaf fails without populating cache.
        assert_eq!(
            sk.prepare_subtree(32768),
            Err(Error::InvalidLeafIndex { leaf_index: 32768 })
        );
        assert_eq!(cached_indices(&sk), [None, None]);

        // 1. Startup warm: prepares slot 0 before any sign(); first sign hits it directly.
        sk.prepare_subtree(0).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0), None]);
        {
            let mut guard = sk.tree.subtrees.lock().unwrap();
            guard[0].as_mut().unwrap().levels[0][2] = sentinel0;
        }
        assert_eq!(sk.tree.path(pp, &seed, 3).unwrap()[0], sentinel0);

        // 2. Boundary warm: prepares subtree 1 into secondary slot 1 while keeping active slot 0.
        sk.prepare_subtree(8192).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0), Some(1)]);

        // Repeated prepare on an already-cached slot is a no-op and preserves slot ordering.
        {
            let mut guard = sk.tree.subtrees.lock().unwrap();
            guard[1].as_mut().unwrap().levels[0][2] = sentinel1;
        }
        sk.prepare_subtree(8192 + 500).unwrap();
        sk.prepare_subtree(100).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0), Some(1)]);
        // Boundary crossing hits prepared slot 1 directly and promotes it to primary slot 0.
        assert_eq!(sk.tree.path(pp, &seed, 8195).unwrap()[0], sentinel1);
        assert_eq!(cached_indices(&sk), [Some(1), Some(0)]);

        // Reset cleanly to an empty cache and warm real subtree 1 so subsequent signatures verify.
        *sk.tree.subtrees.lock().unwrap() = [None, None];
        sk.prepare_subtree(8192).unwrap();
        assert_eq!(cached_indices(&sk), [Some(1), None]);

        // 3. Concurrent background prepare of subtree 2 does not block warm signing on subtree 1:
        // verify warm path lookups complete *before* `prepare_subtree(16384)` finishes.
        let barrier = std::sync::Barrier::new(2);
        let prep_done = std::sync::atomic::AtomicBool::new(false);
        let (warm_hits_during_prep, sigs): (usize, Vec<Signature>) = std::thread::scope(|s| {
            let prep = s.spawn(|| {
                barrier.wait();
                sk.prepare_subtree(16384).unwrap();
                prep_done.store(true, std::sync::atomic::Ordering::Release);
            });
            barrier.wait();
            // Give the background thread a moment to enter `subtree(...)`, then confirm warm path
            // lookups succeed while `prepare_subtree` is still running.
            std::thread::sleep(std::time::Duration::from_millis(5));
            let mut hits = 0usize;
            while !prep_done.load(std::sync::atomic::Ordering::Acquire) {
                let _ = sk.tree.path(pp, &seed, 8193).unwrap();
                hits += 1;
                if hits >= 16 {
                    break;
                }
            }
            let signed: Vec<Signature> = (8192..8200)
                .map(|leaf| sk.sign(&message, leaf).unwrap())
                .collect();
            prep.join().unwrap();
            (hits, signed)
        });
        assert!(
            warm_hits_during_prep > 0,
            "warm path lookups should complete without waiting for background prepare_subtree"
        );
        for sig in &sigs {
            pk.verify(&message, sig).unwrap();
        }
        assert_eq!(cached_indices(&sk), [Some(1), Some(2)]);

        // Crossing into the background-prepared subtree 2 verifies cleanly and promotes 2 -> slot 0.
        let sig_sub2 = sk.sign(&message, 16384).unwrap();
        pk.verify(&message, &sig_sub2).unwrap();
        assert_eq!(cached_indices(&sk), [Some(2), Some(1)]);

        // 4. Concurrent cold race on the same uncached subtree 3 converges without duplicate slots.
        let race_barrier = std::sync::Barrier::new(2);
        let sig_sub3 = std::thread::scope(|s| {
            let prep = s.spawn(|| {
                race_barrier.wait();
                sk.prepare_subtree(24576).unwrap();
            });
            race_barrier.wait();
            let sig = sk.sign(&message, 24576).unwrap();
            prep.join().unwrap();
            sig
        });
        pk.verify(&message, &sig_sub3).unwrap();
        let indices = cached_indices(&sk);
        assert_eq!(indices[0], Some(3));
        assert_ne!(indices[1], Some(3));
    }

    #[test]
    fn active_subtree_cache_pruned_and_single_subtree_trees() {
        let seed = [0x24; SEED_LEN];
        let message = [0x19; MESSAGE_LEN];
        let sentinel = [0xEE; N];

        // b = 0: all 32 path nodes are surrogates; prepare & sign skip locking and leave cache empty.
        let sk0 = SecretKey::from_seed(&seed, 0).unwrap();
        sk0.prepare_subtree(0).unwrap();
        assert_eq!(
            sk0.prepare_subtree(1),
            Err(Error::InvalidLeafIndex { leaf_index: 1 })
        );
        let sig = sk0.sign(&message, 0).unwrap();
        sk0.public_key().verify(&message, &sig).unwrap();
        assert_eq!(cached_indices(&sk0), [None, None]);

        // b = 4 (< CACHED_LEVEL) and b = 13 (== CACHED_LEVEL): single subtree at index 0.
        for (b, sample_leaves) in [(4u32, &[1u32, 7, 15][..]), (13u32, &[1u32, 4096, 8191][..])] {
            let sk = SecretKey::from_seed(&seed, b).unwrap();
            let pk = sk.public_key();
            assert_eq!(cached_indices(&sk), [None, None]);

            let sig0 = sk.sign(&message, 0).unwrap();
            pk.verify(&message, &sig0).unwrap();
            {
                let guard = sk.tree.subtrees.lock().unwrap();
                let entry = guard[0].as_ref().unwrap();
                assert_eq!(entry.index, 0);
                assert_eq!(entry.levels[0].len(), 1 << b);
                assert!(guard[1].is_none());
            }

            for &leaf in sample_leaves {
                let sig = sk.sign(&message, leaf).unwrap();
                pk.verify(&message, &sig).unwrap();
            }

            // Prove cache reuse via sentinel mutation on leaf 2 -> leaf 3's level-0 sibling.
            {
                let mut guard = sk.tree.subtrees.lock().unwrap();
                guard[0].as_mut().unwrap().levels[0][2] = sentinel;
            }
            assert_eq!(sk.tree.path(&pk.public_param, &seed, 3).unwrap()[0], sentinel);
        }
    }

    #[test]
    fn active_subtree_cache_high_leaf_boundaries() {
        let seed = [0x91; SEED_LEN];
        let message = [0x3C; MESSAGE_LEN];
        let b = LOG_LIFETIME as u32;
        let (pp, sk_prf) = key_values(&seed, &(0..=LeafIndex::MAX));
        let mut level = made_up_level();
        // Populate the final two subtrees of a full 2^32 tree: 0x7FFFE and 0x7FFFF.
        let sub_penultimate = 0xFFFF_DFFF;
        let sub_last_start = 0xFFFF_E000;
        let sub_last_end = LeafIndex::MAX;
        level[above(sub_penultimate, CACHED_LEVEL) as usize] =
            subtree(&pp, &seed, b, sub_penultimate)[CACHED_LEVEL][0];
        level[above(sub_last_start, CACHED_LEVEL) as usize] =
            subtree(&pp, &seed, b, sub_last_start)[CACHED_LEVEL][0];

        let tree = Tree::load(&pp, &seed, b, level.as_flattened()).unwrap();
        let pk = PublicKey {
            public_param: pp,
            merkle_root: tree.root(),
        };
        let sk = SecretKey {
            key_seed: seed,
            sk_prf: *sk_prf,
            public_key: pk,
            tree,
        };

        // Sign last leaf of subtree 0x7FFFE, prepare final subtree 0x7FFFF, then roll over up to u32::MAX.
        let sig_pen = sk.sign(&message, sub_penultimate).unwrap();
        pk.verify(&message, &sig_pen).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0x7FFFE), None]);

        sk.prepare_subtree(sub_last_start).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0x7FFFE), Some(0x7FFFF)]);

        let sig_first_last = sk.sign(&message, sub_last_start).unwrap();
        pk.verify(&message, &sig_first_last).unwrap();
        assert_eq!(cached_indices(&sk), [Some(0x7FFFF), Some(0x7FFFE)]);

        let sig_max = sk.sign(&message, sub_last_end).unwrap();
        pk.verify(&message, &sig_max).unwrap();

        // Sentinel on penultimate leaf (u32::MAX - 1, offset 8190) is read by u32::MAX's path.
        let sentinel = [0xDD; N];
        {
            let mut guard = sk.tree.subtrees.lock().unwrap();
            guard[0].as_mut().unwrap().levels[0][8190] = sentinel;
        }
        assert_eq!(sk.tree.path(&pp, &seed, sub_last_end).unwrap()[0], sentinel);
    }

    #[test]
    fn active_subtree_cache_recovers_from_poisoned_mutex() {
        let seed = [0x61; SEED_LEN];
        let message = [0x2B; MESSAGE_LEN];
        let sk = SecretKey::from_seed(&seed, 4).unwrap();
        let pk = sk.public_key();
        let expected_leaf0 = SecretKey::from_seed(&seed, 4)
            .unwrap()
            .sign(&message, 0)
            .unwrap();
        let expected_leaf5 = SecretKey::from_seed(&seed, 4)
            .unwrap()
            .sign(&message, 5)
            .unwrap();

        // 1. Poison while cache is empty.
        let _ = std::thread::scope(|s| {
            s.spawn(|| {
                let _guard = sk.tree.subtrees.lock().unwrap();
                panic!("simulated panic while cache is empty");
            })
            .join()
        });
        assert!(sk.tree.subtrees.is_poisoned());
        assert_eq!(sk.sign(&message, 0).unwrap(), expected_leaf0);
        assert!(!sk.tree.subtrees.is_poisoned());

        // 2. Poison while cache is populated, then recover via `prepare_subtree` + `sign`.
        let _ = std::thread::scope(|s| {
            s.spawn(|| {
                let guard = sk.tree.subtrees.lock().unwrap();
                assert!(guard[0].is_some());
                panic!("simulated panic while cache is populated");
            })
            .join()
        });
        assert!(sk.tree.subtrees.is_poisoned());
        sk.prepare_subtree(5).unwrap();
        assert!(!sk.tree.subtrees.is_poisoned());
        let sig5 = sk.sign(&message, 5).unwrap();
        assert_eq!(sig5, expected_leaf5);
        pk.verify(&message, &sig5).unwrap();
    }

    #[test]
    fn active_subtree_cache_concurrent_signing() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<SecretKey>();

        let seed = [0x55; SEED_LEN];
        let message = [0xAA; MESSAGE_LEN];
        let sk = SecretKey::from_seed(&seed, 15).unwrap();
        let pk = sk.public_key();

        // Four threads race on a cold cache and sign concurrently across subtrees 0, 1, and 2.
        let batches: [&[LeafIndex]; 4] = [
            &[0, 1, 2, 8191],
            &[10, 11, 12, 8190],
            &[8192, 8193, 16384, 16385],
            &[8200, 16400, 5, 24575],
        ];
        let barrier = std::sync::Barrier::new(batches.len());
        let results: Vec<(LeafIndex, Signature)> = std::thread::scope(|s| {
            let handles: Vec<_> = batches
                .iter()
                .map(|&leaves| {
                    let sk = &sk;
                    let barrier = &barrier;
                    s.spawn(move || {
                        barrier.wait();
                        leaves
                            .iter()
                            .map(|&leaf| (leaf, sk.sign(&message, leaf).unwrap()))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect()
        });

        let reference = SecretKey::from_seed(&seed, 15).unwrap();
        for (leaf, sig) in results {
            pk.verify(&message, &sig).unwrap();
            assert_eq!(sig, reference.sign(&message, leaf).unwrap());
        }
    }

    #[test]
    fn sign_and_prepare_reject_corrupted_cached_node() {
        let seed = [0xA5; SEED_LEN];
        let message = [0x5A; MESSAGE_LEN];

        // b = 15 (4 cached level-13 nodes): corrupt cached node 1, rebuild matching root, and
        // load via `from_cache_bytes`.
        let good = SecretKey::from_seed(&seed, 15).unwrap();
        let pp = good.public_key().public_param;
        let mut cache = good.cache_to_bytes();
        // Flip a bit in node 1 (offset 8 + 20).
        cache[8 + N] ^= 1;
        let corrupted_tree = Tree::load(&pp, &seed, 15, &cache[8..]).unwrap();
        let forged_pk = PublicKey {
            public_param: pp,
            merkle_root: corrupted_tree.root(),
        };
        let sk = SecretKey::from_cache_bytes(&seed, &forged_pk, &cache).unwrap();

        // Both `prepare_subtree` and `sign` under the corrupted node fail with `InvalidCache`
        // without populating the cache.
        assert_eq!(sk.prepare_subtree(1 << CACHED_LEVEL), Err(Error::InvalidCache));
        assert_eq!(cached_indices(&sk), [None, None]);
        assert_eq!(
            sk.sign(&message, (1 << CACHED_LEVEL) + 42),
            Err(Error::InvalidCache)
        );
        assert_eq!(cached_indices(&sk), [None, None]);

        // Uncorrupted subtrees (0, 2, 3) still prepare, sign, and verify under `forged_pk`.
        for idx in [0u32, 2, 3] {
            let leaf = idx << CACHED_LEVEL;
            sk.prepare_subtree(leaf).unwrap();
            let sig = sk.sign(&message, leaf).unwrap();
            forged_pk.verify(&message, &sig).unwrap();
        }

        // b = 0 (single-leaf key): corrupted cached node 0 is also rejected by both calls.
        let good0 = SecretKey::from_seed(&seed, 0).unwrap();
        let pp0 = good0.public_key().public_param;
        let mut cache0 = good0.cache_to_bytes();
        cache0[8] ^= 1;
        let bad_tree0 = Tree::load(&pp0, &seed, 0, &cache0[8..]).unwrap();
        let forged_pk0 = PublicKey {
            public_param: pp0,
            merkle_root: bad_tree0.root(),
        };
        let sk0 = SecretKey::from_cache_bytes(&seed, &forged_pk0, &cache0).unwrap();
        assert_eq!(sk0.prepare_subtree(0), Err(Error::InvalidCache));
        assert_eq!(sk0.sign(&message, 0), Err(Error::InvalidCache));
    }
}
