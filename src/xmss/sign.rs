//! Key generation, tree-cache serialization, and signing (requires `std`).
//!
//! [`SecretKey`] caches its Merkle tree from level 10 up and recomputes the bottom `2^10` subtree
//! on each signature.

use core::ops::RangeInclusive;

use super::hash::{SkPrf, key_values};
use super::tree::Tree;
use super::verify::{PublicKey, Signature};
use super::wots::wots_sign;
use super::{LOG_LIFETIME, LeafIndex, Message, SEED_LEN, Seed};
use crate::keccak_hash::wipe;
use crate::{Encoding, Error};

/// A stateful leanXMSS secret key holding the seed, `SK.prf`, public key, and cached upper tree
/// (from level 10 up).
///
/// Never sign two different messages at the same leaf index. Dropping wipes secret material, best
/// effort.
pub struct SecretKey {
    key_seed: Seed,
    sk_prf: SkPrf,
    public_key: PublicKey,
    tree: Tree,
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        wipe(&mut self.key_seed);
        wipe(&mut self.sk_prf);
    }
}

impl core::fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SecretKey")
            .field("public_key", &self.public_key)
            .finish_non_exhaustive()
    }
}

/// Inclusive leaf range `0..=2^b - 1`, or `None` if `b > 32`.
fn pruned_leaves(b: u32) -> Option<RangeInclusive<LeafIndex>> {
    (b <= LOG_LIFETIME as u32).then(|| 0..=((1u64 << b) - 1) as LeafIndex)
}

impl SecretKey {
    fn new(key_seed: &Seed, b: u32, cached: Option<(&PublicKey, &[u8])>) -> Option<Self> {
        let (public_param, mut sk_prf) = key_values(key_seed, &pruned_leaves(b)?);
        let tree = match cached {
            None => Some(Tree::build(&public_param, key_seed, b)),
            Some((public_key, _)) if public_key.public_param != public_param => None,
            Some((_, bytes)) => Tree::load(&public_param, key_seed, b, bytes),
        };
        let key = tree.map(|tree| Self {
            key_seed: *key_seed,
            sk_prf,
            public_key: PublicKey {
                public_param,
                merkle_root: tree.root(),
            },
            tree,
        });
        wipe(&mut sk_prf);
        key
    }

    /// Generates a full key (`b = 32`, `2^32` leaves) from the operating system's CSPRNG.
    ///
    /// Building the full tree hashes all `2^32` one-time keys: save its cache via
    /// [`Self::cache_to_bytes`] and reload it with [`Self::from_cache_bytes`].
    ///
    /// # Panics
    ///
    /// Panics if the operating system cannot supply randomness.
    #[must_use]
    pub fn generate() -> Self {
        Self::generate_pruned(LOG_LIFETIME as u32).expect("b = 32")
    }

    /// Generates a pruned key over leaf indices `0..2^b` (`b <= 32`) from the operating system's
    /// CSPRNG.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidPruning`] when `b > 32`.
    ///
    /// # Panics
    ///
    /// Panics if the operating system cannot supply randomness.
    pub fn generate_pruned(b: u32) -> Result<Self, Error> {
        if b > LOG_LIFETIME as u32 {
            return Err(Error::InvalidPruning { b });
        }
        let mut seed = [0u8; SEED_LEN];
        getrandom::fill(&mut seed).expect("operating system failed to provide randomness");
        let key = Self::from_seed_pruned(seed, b);
        wipe(&mut seed);
        key
    }

    /// Derives a full key (`b = 32`, `2^32` leaves) deterministically from its 32-byte seed.
    #[must_use]
    pub fn from_seed(mut seed: Seed) -> Self {
        let key = Self::new(&seed, LOG_LIFETIME as u32, None).expect("b = 32");
        wipe(&mut seed);
        key
    }

    /// Derives a pruned key over leaf indices `0..2^b` (`b <= 32`). Never use one seed with two
    /// different values of `b`.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidPruning`] when `b > 32`.
    pub fn from_seed_pruned(mut seed: Seed, b: u32) -> Result<Self, Error> {
        let key = Self::new(&seed, b, None);
        wipe(&mut seed);
        key.ok_or(Error::InvalidPruning { b })
    }

    /// Decodes a full key (`b = 32`) from its 32-byte seed. Restore a pruned key with
    /// [`Self::from_seed_pruned`] or [`Self::from_cache_bytes`].
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 32`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let mut seed: Seed = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::XmssSecretKey,
            expected: SEED_LEN,
            actual: bytes.len(),
        })?;
        let key = Self::from_seed(seed);
        wipe(&mut seed);
        Ok(key)
    }

    /// Generates a full key (`b = 32`) from OS randomness using the GPU.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::Gpu`] if GPU execution fails.
    ///
    /// # Panics
    ///
    /// Panics if the operating system cannot supply randomness.
    #[cfg(feature = "gpu")]
    pub fn generate_gpu(gpu: &super::gpu::GpuKeygen) -> Result<Self, Error> {
        Self::generate_pruned_gpu(gpu, LOG_LIFETIME as u32)
    }

    /// Generates a pruned key over leaf indices `0..2^b` (`b <= 32`) from OS randomness using the
    /// GPU.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidPruning`] when `b > 32`, or [`Error::Gpu`] if GPU execution
    /// fails.
    ///
    /// # Panics
    ///
    /// Panics if the operating system cannot supply randomness.
    #[cfg(feature = "gpu")]
    pub fn generate_pruned_gpu(gpu: &super::gpu::GpuKeygen, b: u32) -> Result<Self, Error> {
        if b > LOG_LIFETIME as u32 {
            return Err(Error::InvalidPruning { b });
        }
        let mut seed = [0u8; SEED_LEN];
        getrandom::fill(&mut seed).expect("operating system failed to provide randomness");
        let key = Self::from_seed_pruned_gpu(gpu, seed, b);
        wipe(&mut seed);
        key
    }

    /// Derives a full key (`b = 32`) from `seed` using the GPU.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::Gpu`] if GPU execution fails.
    #[cfg(feature = "gpu")]
    pub fn from_seed_gpu(gpu: &super::gpu::GpuKeygen, seed: Seed) -> Result<Self, Error> {
        Self::from_seed_pruned_gpu(gpu, seed, LOG_LIFETIME as u32)
    }

    /// Derives a pruned key over leaf indices `0..2^b` (`b <= 32`) using the GPU for leaf and
    /// level-10 subtree generation.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidPruning`] when `b > 32`, or [`Error::Gpu`] if GPU execution
    /// fails.
    #[cfg(feature = "gpu")]
    pub fn from_seed_pruned_gpu(
        gpu: &super::gpu::GpuKeygen,
        mut seed: Seed,
        b: u32,
    ) -> Result<Self, Error> {
        let Some(leaves) = pruned_leaves(b) else {
            wipe(&mut seed);
            return Err(Error::InvalidPruning { b });
        };
        let (public_param, mut sk_prf) = key_values(&seed, &leaves);
        let tree = match Tree::build_gpu(gpu, &public_param, &seed, b) {
            Ok(tree) => tree,
            Err(err) => {
                wipe(&mut seed);
                wipe(&mut sk_prf);
                return Err(err);
            }
        };
        let key = Self {
            key_seed: seed,
            sk_prf,
            public_key: PublicKey {
                public_param,
                merkle_root: tree.root(),
            },
            tree,
        };
        wipe(&mut seed);
        wipe(&mut sk_prf);
        Ok(key)
    }

    /// Encodes the key as its 32-byte secret seed.
    #[must_use]
    pub fn to_bytes(&self) -> Seed {
        self.key_seed
    }

    /// Serializes the leaf range and cached tree level (contains no secret material).
    #[must_use]
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        let leaves = self.leaf_indices();
        let mut out = [leaves.start().to_le_bytes(), leaves.end().to_le_bytes()].concat();
        out.extend(self.tree.cached().as_flattened());
        out
    }

    /// Reloads a key from its seed, an authentic public key, and bytes from
    /// [`Self::cache_to_bytes`].
    ///
    /// `public_key` must come from a trusted source: a forged root and matching cache could make
    /// the key reuse a one-time key.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidCache`] when the bytes are not this key's tree cache.
    pub fn from_cache_bytes(
        mut seed: Seed,
        public_key: &PublicKey,
        bytes: &[u8],
    ) -> Result<Self, Error> {
        let Some((first, rest)) = bytes.split_first_chunk() else {
            wipe(&mut seed);
            return Err(Error::InvalidCache);
        };
        let Some((last, cached)) = rest.split_first_chunk() else {
            wipe(&mut seed);
            return Err(Error::InvalidCache);
        };
        let first = LeafIndex::from_le_bytes(*first);
        let last = LeafIndex::from_le_bytes(*last);
        let count = u64::from(last) + 1;
        if first != 0 || !count.is_power_of_two() {
            wipe(&mut seed);
            return Err(Error::InvalidCache);
        }
        let b = count.trailing_zeros();
        let key = Self::new(&seed, b, Some((public_key, cached)))
            .filter(|sk| sk.public_key == *public_key);
        wipe(&mut seed);
        key.ok_or(Error::InvalidCache)
    }

    /// Returns the key's public key.
    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        self.public_key
    }

    /// Inclusive leaf range `0..=2^b - 1`.
    #[must_use]
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        pruned_leaves(self.tree.b).expect("a key's b is at most 32")
    }

    /// Signs `message` deterministically at `leaf_index`. Never sign two different messages at the
    /// same leaf index.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLeafIndex`] if `leaf_index` is outside the key's range.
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
        let (randomizer, chain_values) = wots_sign(pp, root, seed, &self.sk_prf, leaf_index, message)
            .expect("an admissible encoding");
        Ok(Signature {
            leaf_index,
            randomizer,
            chain_values,
            path: self.tree.path(pp, seed, leaf_index),
        })
    }
}

impl From<Seed> for SecretKey {
    fn from(seed: Seed) -> Self {
        Self::from_seed(seed)
    }
}

impl TryFrom<&[u8]> for SecretKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::super::hash::{Digest, N};
    use super::super::tree::{CACHED_LEVEL, above, compute_root, subtree, verify_merkle_proof};
    use super::super::verify::tests::{KNOWN_LEAF_INDEX, known_answer, known_seed_and_message};
    use super::super::wots::{
        chain_ends, codeword, message_digest, tests::randomizer_of_sum, wots_leaf, wots_open,
        wots_pk,
    };
    use super::super::{LEAF_INDEX_SIZE, MESSAGE_LEN, RANDOMIZER_LEN, SIGNATURE_LEN, TARGET_SUM};
    use super::*;

    fn made_up_level() -> Vec<Digest> {
        (0..1u32 << (LOG_LIFETIME - CACHED_LEVEL))
            .map(|j| core::array::from_fn(|k| j.to_le_bytes().get(k).copied().unwrap_or(0)))
            .collect()
    }

    #[test]
    fn verify_binds_the_leaf_index() {
        let (seed, message) = ([3; SEED_LEN], [9; MESSAGE_LEN]);
        let sk = SecretKey::from_seed_pruned(seed, 3).unwrap();
        let pk = sk.public_key;
        let (pp, root) = (&pk.public_param, &pk.merkle_root);
        let signed = sk.sign(&message, 5).unwrap();
        let x = codeword(&message_digest(&signed.randomizer, pp, root, 5, &message)).unwrap();
        let moved = Signature {
            leaf_index: 6,
            randomizer: signed.randomizer,
            chain_values: wots_open(pp, &seed, 6, &x),
            path: sk.tree.path(pp, &seed, 6),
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
            compute_root(pp, e, leaf, &signature.path[..CACHED_LEVEL]);
        let cached = Some((&pk, level.as_flattened()));
        let sk = SecretKey::new(&key_seed, LOG_LIFETIME as u32, cached).unwrap();
        let signed = sk.sign(&message, e).unwrap();
        sk.public_key.verify(&message, &signed).unwrap();
        let below = SIGNATURE_LEN - (LOG_LIFETIME - CACHED_LEVEL) * N;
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
        let pk = PublicKey {
            public_param: pp,
            merkle_root: tree.root(),
        };
        let sk = SecretKey {
            key_seed: seed,
            sk_prf,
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
}
