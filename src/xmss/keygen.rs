//! Key generation (`KeyGen`), cached Merkle tree construction, and [`SecretKey`] storage/cache
//! (requires `std`).
//!
//! A key pruned at `b` has real leaves `0..2^b`. At each level from `b` up to 31, node `1` is a
//! deterministic surrogate derived from the seed in place of the absent subtree.
//!
//! [`SecretKey`] caches its Merkle tree from level 10 up and recomputes the bottom `2^10` subtree
//! on each signature.

use core::ops::RangeInclusive;

use super::primitives::{
    ADRS_KEYS, ADRS_SURROGATE, ADRS_WOTS_PRF, adrs, chain_adrs, node_adrs, truncate, wots_pk_adrs,
};
use super::verify::PublicKey;
use super::{
    Adrs, CHAIN_LEN, Digest, LOG_LIFETIME, LeafIndex, N, PREFIX_LEN, PUBLIC_PARAM_LEN,
    PublicParam, SEED_LEN, SEED_TAG, Seed, V,
};
use crate::keccak_hash::{OUT_LEN, hash_many, shake256, shake256_many, wipe};
use crate::{Encoding, Error};

/// A stateful leanXMSS secret key holding the seed, `SK.prf`, public key, and cached upper tree
/// (from level 10 up).
///
/// Never sign two different messages at the same leaf index. Dropping wipes secret material, best
/// effort.
pub struct SecretKey {
    pub(super) key_seed: Seed,
    pub(super) sk_prf: SkPrf,
    pub(super) public_key: PublicKey,
    pub(super) tree: Tree,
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

impl SecretKey {
    pub(super) fn new(key_seed: &Seed, b: u32, cached: Option<(&PublicKey, &[u8])>) -> Option<Self> {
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

/// Inclusive leaf range `0..=2^b - 1`, or `None` if `b > 32`.
fn pruned_leaves(b: u32) -> Option<RangeInclusive<LeafIndex>> {
    (b <= LOG_LIFETIME as u32).then(|| 0..=((1u64 << b) - 1) as LeafIndex)
}

// ---------------------------------------------------------------------------
// Cached Merkle tree
// ---------------------------------------------------------------------------

/// Lowest tree level cached in memory by [`Tree`]: each node covers `2^10` leaves.
pub(super) const CACHED_LEVEL: usize = 10;

/// Cached upper tree (`CACHED_LEVEL..=LOG_LIFETIME`) of a key pruned at `b`.
pub(super) struct Tree {
    pub(super) b: u32,
    pub(super) upper: Vec<Vec<Digest>>,
}

impl Tree {
    fn build(pp: &PublicParam, seed: &Seed, b: u32) -> Self {
        let count = cached_nodes(b);
        let threads = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(count);
        let mut cached = vec![[0u8; N]; count];
        if threads <= 1 {
            for (j, slot) in cached.iter_mut().enumerate() {
                *slot = subtree(pp, seed, b, (j as u32) << CACHED_LEVEL)[CACHED_LEVEL][0];
            }
        } else {
            let chunk_size = count.div_ceil(threads);
            std::thread::scope(|scope| {
                for (chunk_idx, chunk) in cached.chunks_mut(chunk_size).enumerate() {
                    let start = (chunk_idx * chunk_size) as u32;
                    scope.spawn(move || {
                        for (offset, slot) in chunk.iter_mut().enumerate() {
                            let j = start + offset as u32;
                            *slot = subtree(pp, seed, b, j << CACHED_LEVEL)[CACHED_LEVEL][0];
                        }
                    });
                }
            });
        }
        Self::from_cached_level(pp, seed, b, cached)
    }

    #[cfg(feature = "gpu")]
    fn build_gpu(
        gpu: &super::gpu::GpuKeygen,
        pp: &PublicParam,
        seed: &Seed,
        b: u32,
    ) -> Result<Self, crate::Error> {
        if (b as usize) < CACHED_LEVEL {
            return Ok(Self::build(pp, seed, b));
        }
        let cached = gpu.compute_cached_level(pp, seed, cached_nodes(b))?;
        Ok(Self::from_cached_level(pp, seed, b, cached))
    }

    fn from_cached_level(pp: &PublicParam, seed: &Seed, b: u32, cached: Vec<Digest>) -> Self {
        let upper = build_levels(pp, seed, 0, CACHED_LEVEL, LOG_LIFETIME, cached);
        Self { b, upper }
    }

    pub(super) fn load(pp: &PublicParam, seed: &Seed, b: u32, cached: &[u8]) -> Option<Self> {
        let (cached, []) = cached.as_chunks::<N>() else {
            return None;
        };
        (cached.len() == cached_nodes(b))
            .then(|| Self::from_cached_level(pp, seed, b, cached.to_vec()))
    }

    fn cached(&self) -> &[Digest] {
        &self.upper[0]
    }

    pub(super) fn root(&self) -> Digest {
        self.upper[LOG_LIFETIME - CACHED_LEVEL][0]
    }
}

fn cached_nodes(b: u32) -> usize {
    1 << (b as usize).saturating_sub(CACHED_LEVEL)
}

/// Node index at `level` above `leaf`.
pub(super) fn above(leaf: LeafIndex, level: usize) -> u32 {
    (u64::from(leaf) >> level) as u32
}

// ---------------------------------------------------------------------------
// Tree construction & surrogates
// ---------------------------------------------------------------------------

/// Recomputes levels `0..=CACHED_LEVEL` for the bottom subtree containing `leaf`.
pub(super) fn subtree(
    pp: &PublicParam,
    seed: &Seed,
    b: u32,
    leaf: LeafIndex,
) -> Vec<Vec<Digest>> {
    let first = above(leaf, CACHED_LEVEL) << CACHED_LEVEL;
    let leaf_count = 1 << (b as usize).min(CACHED_LEVEL);
    let base = wots_public_leaves(pp, seed, first, leaf_count);
    build_levels(pp, seed, first, 0, CACHED_LEVEL, base)
}

/// Builds tree levels `from..=to` upward from `base` (nodes at `from`, starting at `first`).
fn build_levels(
    pp: &PublicParam,
    seed: &Seed,
    first: u32,
    from: usize,
    to: usize,
    base: Vec<Digest>,
) -> Vec<Vec<Digest>> {
    let mut levels = vec![base];
    for level in from + 1..=to {
        let below = levels.last().unwrap();
        let first_below = first >> (level - 1 - from);
        let first_here = first >> (level - from);
        let parent_count = below.len().div_ceil(2) as u32;
        let child = |c| node_or_surrogate(pp, seed, below, first_below, level - 1, c);

        let inputs = (first_here..first_here + parent_count)
            .map(|j| (node_adrs(level, j), [child(2 * j), child(2 * j + 1)]));
        levels.push(th_many(pp, inputs));
    }
    levels
}

pub(super) fn node_or_surrogate(
    pp: &PublicParam,
    seed: &Seed,
    nodes: &[Digest],
    first: u32,
    level: usize,
    j: u32,
) -> Digest {
    j.checked_sub(first)
        .and_then(|offset| nodes.get(offset as usize))
        .copied()
        .unwrap_or_else(|| surrogate(pp, seed, level, j))
}

fn surrogate(pp: &PublicParam, seed: &Seed, level: usize, j: u32) -> Digest {
    let mut out = [[0u8; N]];
    secrets(pp, seed, &adrs(ADRS_SURROGATE, 0, level as u32, j), &mut out);
    out[0]
}

// ---------------------------------------------------------------------------
// Batched WOTS+C leaf generation
// ---------------------------------------------------------------------------

/// Computes `n` consecutive WOTS Merkle leaves starting at `first`, batching secret derivation,
/// chain steps, and public key compression across all `n` leaves.
fn wots_public_leaves(
    pp: &PublicParam,
    seed: &Seed,
    first: LeafIndex,
    n: usize,
) -> Vec<Digest> {
    let mut values = wots_secrets_many(pp, seed, first, n);
    for step in 0..CHAIN_LEN - 1 {
        let inputs = values.iter().enumerate().map(|(idx, &val)| {
            let leaf = first + (idx / V) as u32;
            let chain_idx = idx % V;
            (chain_adrs(leaf, chain_idx, step), [val])
        });
        let next = th_many(pp, inputs);
        wipe(&mut values);
        values = next;
    }

    let pk_inputs = values
        .as_chunks::<V>()
        .0
        .iter()
        .enumerate()
        .map(|(k, &ends)| (wots_pk_adrs(first + k as u32), ends));
    let leaves = th_many(pp, pk_inputs);
    wipe(&mut values);
    leaves
}

fn wots_secrets_many(pp: &PublicParam, seed: &Seed, first: LeafIndex, n: usize) -> Vec<Digest> {
    const INPUT_LEN: usize = PREFIX_LEN + SEED_LEN;
    let mut inputs = Vec::with_capacity(n * INPUT_LEN);
    for k in 0..n as u32 {
        inputs.extend_from_slice(pp);
        inputs.extend_from_slice(&adrs(ADRS_WOTS_PRF, first + k, 0, 0));
        inputs.extend_from_slice(seed);
    }
    let mut out = vec![[0u8; N]; n * V];
    shake256_many(&inputs, INPUT_LEN, out.as_flattened_mut(), V * N);
    wipe(&mut inputs);
    out
}

/// Derives the `v` WOTS chain secrets for leaf `e` directly into `out` (caller wipes `out`).
pub(super) fn wots_secrets(pp: &PublicParam, seed: &Seed, e: LeafIndex, out: &mut [Digest; V]) {
    secrets(pp, seed, &adrs(ADRS_WOTS_PRF, e, 0, 0), out);
}

// ---------------------------------------------------------------------------
// Key derivation & batched hashing
// ---------------------------------------------------------------------------

/// Secret PRF key `SK.prf` used to derive the initial signature randomizer.
pub(super) type SkPrf = [u8; 32];

/// Derives `(P, SK.prf)` from `seed` and leaf range `leaves`:
/// `P | SK.prf = SHAKE256("leanXMSS" | 0^4 | BE32(first) | BE32(last) | ADRSc(KEYS) | S)`.
pub(super) fn key_values(seed: &Seed, leaves: &RangeInclusive<LeafIndex>) -> (PublicParam, SkPrf) {
    let mut prefix = [0u8; PUBLIC_PARAM_LEN];
    prefix[..SEED_TAG.len()].copy_from_slice(SEED_TAG);
    prefix[12..16].copy_from_slice(&leaves.start().to_be_bytes());
    prefix[16..].copy_from_slice(&leaves.end().to_be_bytes());

    let mut out = [0u8; PUBLIC_PARAM_LEN + 32];
    shake256(&[&prefix, &adrs(ADRS_KEYS, 0, 0, 0), seed], &mut out);
    let (pp, sk_prf) = out.split_first_chunk().unwrap();
    let values = (*pp, sk_prf.try_into().unwrap());
    wipe(&mut out);
    values
}
const _: () = assert!(SEED_TAG.len() + 4 == 12 && PUBLIC_PARAM_LEN == 20);

/// Derives secret digests via one SHAKE256 call on `P | A | S`.
fn secrets(pp: &PublicParam, seed: &Seed, a: &Adrs, out: &mut [Digest]) {
    shake256(&[pp, a, seed], out.as_flattened_mut());
}

/// Batched `th_digests` over many equal-sized inputs (`K` digests each), wiping all intermediate
/// input/output buffers before returning.
fn th_many<const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Adrs, [Digest; K])>,
) -> Vec<Digest> {
    let input_len = PREFIX_LEN + K * N;
    let mut data = Vec::with_capacity(inputs.len() * input_len);
    for (a, values) in inputs {
        data.extend_from_slice(pp);
        data.extend_from_slice(&a);
        data.extend_from_slice(values.as_flattened());
    }
    let count = data.len() / input_len;
    let mut wide = vec![[0u8; OUT_LEN]; count];
    hash_many(&data, input_len, wide.as_flattened_mut());
    let out = wide.iter().map(|&digest| truncate(digest)).collect();
    wipe(&mut data);
    wipe(&mut wide);
    out
}

#[cfg(test)]
mod tests {
    use super::super::primitives::{ADRS_CHAIN, chain, node, th_digests, wots_pk};
    use super::*;

    fn one_key_leaf(pp: &PublicParam, seed: &Seed, e: LeafIndex) -> Digest {
        let mut chain_starts = [[0; N]; V];
        wots_secrets(pp, seed, e, &mut chain_starts);
        let ends = core::array::from_fn(|i| chain(pp, e, i, 0, CHAIN_LEN - 1, chain_starts[i]));
        wots_pk(pp, e, &ends)
    }

    fn by_the_rule(pp: &PublicParam, seed: &Seed, b: u32, level: usize, j: u32) -> Digest {
        if u64::from(j) > ((1u64 << b) - 1) >> level {
            node_or_surrogate(pp, seed, &[], 0, level, j)
        } else if level == 0 {
            one_key_leaf(pp, seed, j)
        } else {
            let child = |c| by_the_rule(pp, seed, b, level - 1, c);
            node(pp, level, j, &[child(2 * j), child(2 * j + 1)])
        }
    }

    #[test]
    fn th_many_is_th() {
        let pp = [3; PUBLIC_PARAM_LEN];
        let inputs = (0..70u8).map(|i| (adrs(ADRS_CHAIN, i.into(), 0, 0), [[i; N], [!i; N]]));
        let digests = th_many(&pp, inputs.clone());
        assert_eq!(
            digests,
            Vec::from_iter(inputs.map(|(a, values)| th_digests(&pp, &a, &values)))
        );
        assert_eq!(digests.capacity(), digests.len());
    }

    #[test]
    fn batched_leaves_match_one_key() {
        let seed = [7; 32];
        let (pp, _) = key_values(&seed, &(0..=u32::MAX));
        for (first, n) in [(3, 1), (0x1_0005, 18), (u32::MAX - 4, 5)] {
            let leaves = wots_public_leaves(&pp, &seed, first, n);
            assert_eq!(leaves.len(), n);
            for (k, &leaf) in leaves.iter().enumerate() {
                let e = first + k as u32;
                assert_eq!(leaf, one_key_leaf(&pp, &seed, e), "key {e}");
            }
        }
    }

    #[test]
    fn root_follows_the_rule() {
        let seed = [5; 32];
        for b in [0, 1, 3, 10, 11, 12] {
            let (pp, _) = key_values(&seed, &(0..=((1u64 << b) - 1) as LeafIndex));
            let root = Tree::build(&pp, &seed, b).root();
            assert_eq!(root, by_the_rule(&pp, &seed, b, LOG_LIFETIME, 0), "b = {b}");
        }
    }

    #[test]
    fn key_values_differ_across_leaf_ranges() {
        let seed = [4; SEED_LEN];
        let params = [
            key_values(&seed, &(0..=3)).0,
            key_values(&seed, &(0..=7)).0,
            key_values(&seed, &(0..=LeafIndex::MAX)).0,
        ];
        assert!(params[0] != params[1] && params[0] != params[2] && params[1] != params[2]);
    }
}
