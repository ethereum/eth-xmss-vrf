//! Key generation, tree-cache serialization, and signing (requires `std`).
//!
//! [`LeanXmssExpandedSecretKey`] caches its Merkle tree from level 10 up and recomputes the
//! bottom `2^10` subtree on each signature.

use core::ops::RangeInclusive;

use crate::hash::{SkPrf, key_values, wipe};
use crate::tree::Tree;
use crate::verify::{LeanXmssPublicKey, LeanXmssSignature};
use crate::wots::wots_sign;
use crate::{LOG_LIFETIME, LeafIndex, Message, SecretKey};

/// Expanded leanXMSS signing key holding the seed, `SK.prf`, public key, and cached upper tree
/// (from level 10 up). Wipes secret material on drop.
pub struct LeanXmssExpandedSecretKey {
    key_seed: SecretKey,
    sk_prf: SkPrf,
    public_key: LeanXmssPublicKey,
    tree: Tree,
}

impl Drop for LeanXmssExpandedSecretKey {
    fn drop(&mut self) {
        wipe(&mut self.key_seed);
        wipe(&mut self.sk_prf);
    }
}

impl core::fmt::Debug for LeanXmssExpandedSecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("LeanXmssExpandedSecretKey")
            .field("public_key", &self.public_key())
            .field("leaf_indices", &self.leaf_indices())
            .finish_non_exhaustive()
    }
}

/// Derives the full key (`b = 32`, `2^32` leaves) from `key_seed`.
///
/// Building the full tree hashes all `2^32` one-time keys; save its cache via
/// [`LeanXmssExpandedSecretKey::cache_to_bytes`] so it can be reloaded with
/// [`LeanXmssExpandedSecretKey::from_cache_bytes`].
pub fn key_gen(key_seed: &SecretKey) -> (LeanXmssExpandedSecretKey, LeanXmssPublicKey) {
    let sk = LeanXmssExpandedSecretKey::pruned(key_seed, LOG_LIFETIME as u32).expect("b = 32");
    let pk = sk.public_key;
    (sk, pk)
}

/// Derives the full key (`b = 32`, `2^32` leaves) from `key_seed` using the GPU.
#[cfg(feature = "gpu")]
pub fn key_gen_gpu(
    gpu: &crate::gpu::GpuKeygen,
    key_seed: &SecretKey,
) -> Result<(LeanXmssExpandedSecretKey, LeanXmssPublicKey), String> {
    let sk = LeanXmssExpandedSecretKey::pruned_gpu(gpu, key_seed, LOG_LIFETIME as u32)?
        .expect("b = 32");
    let pk = sk.public_key;
    Ok((sk, pk))
}

/// Inclusive leaf range `0..=2^b - 1`, or `None` if `b > 32`.
fn pruned_leaves(b: u32) -> Option<RangeInclusive<LeafIndex>> {
    (b <= LOG_LIFETIME as u32).then(|| 0..=((1u64 << b) - 1) as LeafIndex)
}

/// Signs `message` deterministically at `leaf_index`. Never sign two different messages at the
/// same leaf index.
///
/// # Panics
///
/// Panics if `leaf_index` is outside the key's range, or if `2^32` randomizer trials find no
/// codeword (probability `< exp(-2^15)`).
pub fn sign(
    sk: &LeanXmssExpandedSecretKey,
    message: &Message,
    leaf_index: LeafIndex,
) -> LeanXmssSignature {
    assert!(
        sk.leaf_indices().contains(&leaf_index),
        "leaf index {leaf_index} is outside the pruned key's range"
    );
    let pp = &sk.public_key.public_param;
    let root = &sk.public_key.merkle_root;
    let seed = &sk.key_seed;
    let (randomizer, chain_values) =
        wots_sign(pp, root, seed, &sk.sk_prf, leaf_index, message).expect("an admissible encoding");
    LeanXmssSignature {
        leaf_index,
        randomizer,
        chain_values,
        path: sk.tree.path(pp, seed, leaf_index),
    }
}

impl LeanXmssExpandedSecretKey {
    fn new(
        key_seed: &SecretKey,
        b: u32,
        cached: Option<(&LeanXmssPublicKey, &[u8])>,
    ) -> Option<Self> {
        let (public_param, mut sk_prf) = key_values(key_seed, &pruned_leaves(b)?);
        let tree = match cached {
            None => Some(Tree::build(&public_param, key_seed, b)),
            Some((public_key, _)) if public_key.public_param != public_param => None,
            Some((_, bytes)) => Tree::load(&public_param, key_seed, b, bytes),
        };
        let key = tree.map(|tree| Self {
            key_seed: *key_seed,
            sk_prf,
            public_key: LeanXmssPublicKey {
                public_param,
                merkle_root: tree.root(),
            },
            tree,
        });
        wipe(&mut sk_prf);
        key
    }

    /// Derives a pruned key over leaf indices `0..2^b` (`b <= 32`). Never use one seed with two
    /// different values of `b`.
    pub fn pruned(key_seed: &SecretKey, b: u32) -> Option<Self> {
        Self::new(key_seed, b, None)
    }

    /// Derives a pruned key over leaf indices `0..2^b` (`b <= 32`) using the GPU for leaf and
    /// level-10 subtree generation. Returns `Ok(None)` if `b > 32`.
    #[cfg(feature = "gpu")]
    pub fn pruned_gpu(
        gpu: &crate::gpu::GpuKeygen,
        key_seed: &SecretKey,
        b: u32,
    ) -> Result<Option<Self>, String> {
        let Some(leaves) = pruned_leaves(b) else {
            return Ok(None);
        };
        let (public_param, mut sk_prf) = key_values(key_seed, &leaves);
        let tree = match Tree::build_gpu(gpu, &public_param, key_seed, b) {
            Ok(tree) => tree,
            Err(err) => {
                wipe(&mut sk_prf);
                return Err(err);
            }
        };
        let key = Self {
            key_seed: *key_seed,
            sk_prf,
            public_key: LeanXmssPublicKey {
                public_param,
                merkle_root: tree.root(),
            },
            tree,
        };
        wipe(&mut sk_prf);
        Ok(Some(key))
    }

    /// Serializes the leaf range and cached tree level (contains no secret material).
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        let leaves = self.leaf_indices();
        let mut out = [leaves.start().to_le_bytes(), leaves.end().to_le_bytes()].concat();
        out.extend(self.tree.cached().as_flattened());
        out
    }

    /// Reloads a key from its seed, an authentic public key, and bytes from
    /// [`Self::cache_to_bytes`]. Returns `None` if the cache does not match `public_key`.
    ///
    /// `public_key` must come from a trusted source: a forged root and matching cache could make
    /// the key reuse a one-time key.
    pub fn from_cache_bytes(
        key_seed: &SecretKey,
        public_key: &LeanXmssPublicKey,
        bytes: &[u8],
    ) -> Option<Self> {
        let (first, rest) = bytes.split_first_chunk()?;
        let (last, cached) = rest.split_first_chunk()?;
        let first = LeafIndex::from_le_bytes(*first);
        let last = LeafIndex::from_le_bytes(*last);
        let count = u64::from(last) + 1;
        if first != 0 || !count.is_power_of_two() {
            return None;
        }
        let b = count.trailing_zeros();
        Self::new(key_seed, b, Some((public_key, cached))).filter(|sk| sk.public_key == *public_key)
    }

    /// Returns the 32-byte root secret seed.
    pub fn seed(&self) -> SecretKey {
        self.key_seed
    }

    pub fn public_key(&self) -> LeanXmssPublicKey {
        self.public_key
    }

    /// Inclusive leaf range `0..=2^b - 1`.
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        pruned_leaves(self.tree.b).expect("a key's b is at most 32")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::{Digest, N};
    use crate::tree::{CACHED_LEVEL, above, subtree, tree_fold};
    use crate::verify::tests::{KNOWN_LEAF_INDEX, known_answer, known_seed_and_message};
    use crate::verify::verify;
    use crate::wots::{
        chain_ends, codeword, message_digest, tests::randomizer_of_sum, wots_leaf, wots_open,
        wots_pk,
    };
    use crate::{LEAF_INDEX_SIZE, MESSAGE_LEN, RANDOMIZER_LEN, SECRET_KEY_LEN, SIG_SIZE, TARGET_SUM};

    fn made_up_level() -> Vec<Digest> {
        (0..1u32 << (LOG_LIFETIME - CACHED_LEVEL))
            .map(|j| core::array::from_fn(|k| j.to_le_bytes().get(k).copied().unwrap_or(0)))
            .collect()
    }

    #[test]
    fn verify_binds_the_leaf_index() {
        let (seed, message) = ([3; SECRET_KEY_LEN], [9; MESSAGE_LEN]);
        let sk = LeanXmssExpandedSecretKey::pruned(&seed, 3).unwrap();
        let pk = sk.public_key;
        let (pp, root) = (&pk.public_param, &pk.merkle_root);
        let signed = sign(&sk, &message, 5);
        let x = codeword(&message_digest(&signed.randomizer, pp, root, 5, &message)).unwrap();
        let moved = LeanXmssSignature {
            leaf_index: 6,
            randomizer: signed.randomizer,
            chain_values: wots_open(pp, &seed, 6, &x),
            path: sk.tree.path(pp, &seed, 6),
        };
        let leaf = wots_pk(pp, 6, &chain_ends(pp, 6, &x, &moved.chain_values));
        assert_eq!(tree_fold(pp, 6, leaf, &moved.path), *root);
        assert!(verify(&pk, &message, &signed));
        assert!(!verify(&pk, &message, &moved));
    }

    #[test]
    fn known_answer_verifies() {
        let (seed, message, pk, signature) = known_answer();
        assert!(verify(&pk, &message, &signature));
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
        let leaf = wots_leaf(
            pp,
            &pk.merkle_root,
            e,
            &message,
            &signature.randomizer,
            &signature.chain_values,
        )
        .unwrap();
        level[above(e, CACHED_LEVEL) as usize] =
            tree_fold(pp, e, leaf, &signature.path[..CACHED_LEVEL]);
        let cached = Some((&pk, level.as_flattened()));
        let sk = LeanXmssExpandedSecretKey::new(&key_seed, LOG_LIFETIME as u32, cached).unwrap();
        let signed = sign(&sk, &message, e);
        assert!(verify(&sk.public_key, &message, &signed));
        let below = SIG_SIZE - (LOG_LIFETIME - CACHED_LEVEL) * N;
        assert_eq!(signed.to_bytes()[..below], signature.to_bytes()[..below]);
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
        let pk = LeanXmssPublicKey {
            public_param: pp,
            merkle_root: tree.root(),
        };
        let sk = LeanXmssExpandedSecretKey {
            key_seed: seed,
            sk_prf,
            public_key: pk,
            tree,
        };
        let signature = sign(&sk, &message, e);
        assert!(verify(&pk, &message, &signature));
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
        let path = SIG_SIZE - LOG_LIFETIME * N;
        for (name, at) in [
            ("leaf_index", 0),
            ("randomizer", LEAF_INDEX_SIZE),
            ("first_chain_value", chains),
            ("last_chain_value", path - 1),
            ("first_path_node", path),
            ("last_path_node", SIG_SIZE - 1),
        ] {
            case(name, &pkb, &message, &flip(&sigb, at));
        }
        case("public_param", &flip(&pkb, 0), &message, &sigb);
        case("root", &flip(&pkb, N), &message, &sigb);
        case("message", &pkb, &flip(&message, 0), &sigb);
        for target in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let (randomizer, x) = randomizer_of_sum(&pp, &pk.merkle_root, e, &message, target);
            let forged = LeanXmssSignature {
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
}
