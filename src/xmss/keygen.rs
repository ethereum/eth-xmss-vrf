//! Key generation (`KeyGen`), cached Merkle tree construction, and [`SecretKey`] storage/cache
//! (requires `std`).
//!
//! A key pruned at `b` has real leaves `0..2^b`. At each level from `b` up to 31, node `1` is a
//! deterministic surrogate derived from the seed in place of the absent subtree.
//!
//! [`SecretKey`] caches its Merkle tree from level 10 up and recomputes the bottom `2^10` subtree
//! on each signature.

use core::num::NonZeroUsize;
use core::ops::RangeInclusive;

use zeroize::Zeroizing;

use super::fused::{wots_leaves_fused, xmss_merkle_nodes};
use super::primitives::{ADRS_KEYS, ADRS_SURROGATE, ADRS_WOTS_PRF, adrs};
use super::verify::PublicKey;
use super::{
    Adrs, Digest, LOG_LIFETIME, LeafIndex, N, PUBLIC_PARAM_LEN, PublicParam, SEED_TAG, Seed, V,
};
use crate::keccak::{shake256, wipe};
#[cfg(feature = "gpu")]
use crate::keygen::{BatchProgress, verify_gpu_nodes};
use crate::keygen::par_fill_vec_scaled;
use crate::{Error, KeygenOptions};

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
    fn from_tree(
        key_seed: &Seed,
        public_param: PublicParam,
        sk_prf: Zeroizing<SkPrf>,
        tree: Tree,
    ) -> Self {
        Self {
            key_seed: *key_seed,
            sk_prf: *sk_prf,
            public_key: PublicKey {
                public_param,
                merkle_root: tree.root(),
            },
            tree,
        }
    }

    pub(super) fn from_cache(
        key_seed: &Seed,
        log_lifetime: u32,
        public_key: &PublicKey,
        cached: &[u8],
    ) -> Option<Self> {
        let (public_param, sk_prf) = key_values(key_seed, &leaf_range(log_lifetime)?);
        if public_key.public_param != public_param {
            return None;
        }
        let tree = Tree::load(&public_param, key_seed, log_lifetime, cached)?;
        Some(Self::from_tree(key_seed, public_param, sk_prf, tree))
    }

    /// Derives a key over leaf indices `0..2^log_lifetime` (`log_lifetime <= 32`) deterministically
    /// from its 32-byte seed.
    ///
    /// Pass `32` ([`LOG_LIFETIME`]) for the full `2^32`-leaf tree; smaller values build a pruned
    /// key with a distinct public key. Never reuse one seed with two different values of
    /// `log_lifetime`. Building a large tree hashes all `2^log_lifetime` one-time keys: save its
    /// cache via [`Self::cache_to_bytes`] and reload it with [`Self::from_cache_bytes`].
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no longer
    /// needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLogLifetime`] when `log_lifetime > 32`.
    pub fn from_seed(seed: &Seed, log_lifetime: u32) -> Result<Self, Error> {
        Self::from_seed_with_options(seed, log_lifetime, KeygenOptions::new())
    }

    /// Derives a key over leaf indices `0..2^log_lifetime` (`log_lifetime <= 32`) deterministically
    /// from its 32-byte seed using custom [`KeygenOptions`] (thread count, cooperative
    /// cancellation, and/or calling-thread progress callback).
    ///
    /// Pass `32` ([`LOG_LIFETIME`]) for the full `2^32`-leaf tree; smaller values build a pruned
    /// key with a distinct public key. Never reuse one seed with two different values of
    /// `log_lifetime`.
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no longer
    /// needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLogLifetime`] when `log_lifetime > 32`, or [`Error::Cancelled`]
    /// if cancelled via [`KeygenOptions::with_cancel`] or [`KeygenOptions::with_cancel_check`].
    pub fn from_seed_with_options(
        seed: &Seed,
        log_lifetime: u32,
        options: KeygenOptions<'_>,
    ) -> Result<Self, Error> {
        let Some(leaves) = leaf_range(log_lifetime) else {
            return Err(Error::InvalidLogLifetime { log_lifetime });
        };
        let (public_param, sk_prf) = key_values(seed, &leaves);
        let tree = Tree::build(&public_param, seed, log_lifetime, options)?;
        Ok(Self::from_tree(seed, public_param, sk_prf, tree))
    }

    /// Derives a key over leaf indices `0..2^log_lifetime` (`log_lifetime <= 32`) using the GPU for
    /// leaf and level-10 subtree generation.
    ///
    /// Pass `32` ([`LOG_LIFETIME`]) for the full `2^32`-leaf tree; smaller values build a pruned
    /// key with a distinct public key. Never reuse one seed with two different values of
    /// `log_lifetime`.
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no longer
    /// needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLogLifetime`] when `log_lifetime > 32`, or [`Error::Gpu`] if GPU
    /// execution fails.
    #[cfg(feature = "gpu")]
    pub fn from_seed_gpu(
        gpu: &crate::GpuKeygen,
        seed: &Seed,
        log_lifetime: u32,
    ) -> Result<Self, Error> {
        Self::from_seed_gpu_with_options(gpu, seed, log_lifetime, KeygenOptions::new())
    }

    /// Derives a key over leaf indices `0..2^log_lifetime` (`log_lifetime <= 32`) on the GPU using
    /// custom [`KeygenOptions`] (cooperative cancellation and/or calling-thread progress callback
    /// checked between GPU batches; `with_threads` applies only if `log_lifetime < 10` falls back
    /// to CPU).
    ///
    /// Pass `32` ([`LOG_LIFETIME`]) for the full `2^32`-leaf tree; smaller values build a pruned
    /// key with a distinct public key. Never reuse one seed with two different values of
    /// `log_lifetime`.
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no longer
    /// needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLogLifetime`] when `log_lifetime > 32`, [`Error::Cancelled`] if
    /// cancelled via [`KeygenOptions::with_cancel`] or [`KeygenOptions::with_cancel_check`], or
    /// [`Error::Gpu`] if GPU execution fails.
    #[cfg(feature = "gpu")]
    pub fn from_seed_gpu_with_options(
        gpu: &crate::GpuKeygen,
        seed: &Seed,
        log_lifetime: u32,
        options: KeygenOptions<'_>,
    ) -> Result<Self, Error> {
        let Some(leaves) = leaf_range(log_lifetime) else {
            return Err(Error::InvalidLogLifetime { log_lifetime });
        };
        let (public_param, sk_prf) = key_values(seed, &leaves);
        let tree = Tree::build_gpu(gpu, &public_param, seed, log_lifetime, options)?;
        Ok(Self::from_tree(seed, public_param, sk_prf, tree))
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
    /// the key reuse a one-time key. The caller retains ownership of `seed` and is responsible for
    /// zeroizing it when no longer needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidCache`] when the bytes are not this key's tree cache.
    pub fn from_cache_bytes(
        seed: &Seed,
        public_key: &PublicKey,
        bytes: &[u8],
    ) -> Result<Self, Error> {
        let Some((first, rest)) = bytes.split_first_chunk() else {
            return Err(Error::InvalidCache);
        };
        let Some((last, cached)) = rest.split_first_chunk() else {
            return Err(Error::InvalidCache);
        };
        let first = LeafIndex::from_le_bytes(*first);
        let last = LeafIndex::from_le_bytes(*last);
        let count = u64::from(last) + 1;
        if first != 0 || !count.is_power_of_two() {
            return Err(Error::InvalidCache);
        }
        let log_lifetime = count.trailing_zeros();
        Self::from_cache(seed, log_lifetime, public_key, cached)
            .filter(|sk| sk.public_key == *public_key)
            .ok_or(Error::InvalidCache)
    }

    /// Returns the key's public key.
    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        self.public_key
    }

    /// Inclusive leaf range `0..=2^log_lifetime - 1`.
    #[must_use]
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        leaf_range(self.tree.log_lifetime).expect("a key's log_lifetime is at most 32")
    }
}

/// Inclusive leaf range `0..=2^log_lifetime - 1`, or `None` if `log_lifetime > 32`.
fn leaf_range(log_lifetime: u32) -> Option<RangeInclusive<LeafIndex>> {
    (log_lifetime <= LOG_LIFETIME as u32).then(|| 0..=((1u64 << log_lifetime) - 1) as LeafIndex)
}

// ---------------------------------------------------------------------------
// Cached Merkle tree
// ---------------------------------------------------------------------------

/// Lowest tree level cached in memory by [`Tree`]: each node covers `2^10` leaves.
pub(super) const CACHED_LEVEL: usize = 10;

/// Cached upper tree (`CACHED_LEVEL..=LOG_LIFETIME`) of a key with `2^log_lifetime` leaves.
pub(super) struct Tree {
    pub(super) log_lifetime: u32,
    pub(super) upper: Vec<Vec<Digest>>,
}

impl Tree {
    fn build(
        pp: &PublicParam,
        seed: &Seed,
        log_lifetime: u32,
        options: KeygenOptions<'_>,
    ) -> Result<Self, Error> {
        let count = cached_nodes(log_lifetime);
        let hw = std::thread::available_parallelism().map_or(1, usize::from);
        let unit_log = xmss_unit_log(log_lifetime, options.requested_threads(), hw);
        let num_units = 1usize << (log_lifetime as usize - unit_log);
        let unit_scale = (num_units / count) as u64;

        let (unit_roots, mut progress) = par_fill_vec_scaled(
            num_units,
            1,
            unit_scale,
            [0u8; N],
            options,
            |chunk_idx, dst| {
                dst[0] = subtree_chunk_root(pp, seed, (chunk_idx as u32) << unit_log, unit_log);
            },
        )?;
        progress.check_cancelled()?;
        let cached = if unit_log == CACHED_LEVEL {
            unit_roots
        } else {
            let mut levels = build_levels(pp, seed, 0, unit_log, CACHED_LEVEL, unit_roots);
            let top = levels.pop().unwrap();
            debug_assert_eq!(top.len(), count);
            top
        };
        let tree = Self::from_cached_level(pp, seed, log_lifetime, cached);
        progress.finish()?;
        Ok(tree)
    }

    #[cfg(feature = "gpu")]
    fn build_gpu(
        gpu: &crate::GpuKeygen,
        pp: &PublicParam,
        seed: &Seed,
        log_lifetime: u32,
        options: KeygenOptions<'_>,
    ) -> Result<Self, crate::Error> {
        if (log_lifetime as usize) < CACHED_LEVEL {
            return Self::build(pp, seed, log_lifetime, options);
        }
        let count = cached_nodes(log_lifetime);
        let mut progress = BatchProgress::new(count as u64, options)?;
        let cached = gpu.compute_xmss_cached_level(pp, seed, count, &mut progress)?;
        verify_gpu_nodes("leanXMSS", &cached, &mut progress, |idx| {
            subtree(pp, seed, log_lifetime, (idx as u32) << CACHED_LEVEL)[CACHED_LEVEL][0]
        })?;
        progress.check_cancelled()?;
        let tree = Self::from_cached_level(pp, seed, log_lifetime, cached);
        progress.into_final().finish()?;
        Ok(tree)
    }

    fn from_cached_level(
        pp: &PublicParam,
        seed: &Seed,
        log_lifetime: u32,
        cached: Vec<Digest>,
    ) -> Self {
        let upper = build_levels(pp, seed, 0, CACHED_LEVEL, LOG_LIFETIME, cached);
        Self {
            log_lifetime,
            upper,
        }
    }

    pub(super) fn load(
        pp: &PublicParam,
        seed: &Seed,
        log_lifetime: u32,
        cached: &[u8],
    ) -> Option<Self> {
        let (cached, []) = cached.as_chunks::<N>() else {
            return None;
        };
        (cached.len() == cached_nodes(log_lifetime))
            .then(|| Self::from_cached_level(pp, seed, log_lifetime, cached.to_vec()))
    }

    fn cached(&self) -> &[Digest] {
        &self.upper[0]
    }

    pub(super) fn root(&self) -> Digest {
        self.upper[LOG_LIFETIME - CACHED_LEVEL][0]
    }
}

fn cached_nodes(log_lifetime: u32) -> usize {
    1 << (log_lifetime as usize).saturating_sub(CACHED_LEVEL)
}

/// Chooses the leaf-subtree height `unit_log` (`<= min(log_lifetime, CACHED_LEVEL)`) for each
/// parallel keygen work unit.
///
/// On multiple threads, subdivides below `CACHED_LEVEL` when `cached_nodes(log_lifetime)` is too
/// small to saturate cores, down to `2^5 = 32` leaves (8 full 4-wide SIMD groups). Effective
/// subdivision parallelism is capped at `hardware_threads` and total subdivided units are bounded
/// to `MAX_SUBDIVIDE_UNITS` so arbitrarily large `threads` requests (e.g. `NonZeroUsize::MAX`)
/// can never inflate memory or overflow address space on 32-bit targets.
fn xmss_unit_log(
    log_lifetime: u32,
    requested_threads: Option<NonZeroUsize>,
    hardware_threads: usize,
) -> usize {
    const MIN_UNIT_LOG: usize = 5;
    /// Hard cap on subdivided initial work units (16,384 × 20 B = 320 KiB).
    const MAX_SUBDIVIDE_UNITS: usize = 1 << 14;

    let log_n = log_lifetime as usize;
    let max_unit = log_n.min(CACHED_LEVEL);
    let hw = hardware_threads.max(1);
    let eff_threads = requested_threads.map_or(hw, usize::from).min(hw);
    if eff_threads <= 1 {
        return max_unit;
    }

    let min_unit = MIN_UNIT_LOG.min(max_unit);
    let target_units = eff_threads.saturating_mul(8).min(MAX_SUBDIVIDE_UNITS);
    let mut unit_log = max_unit;
    while unit_log > min_unit {
        let cur_shift = log_n - unit_log;
        if cur_shift >= usize::BITS as usize {
            break;
        }
        let cur_units = 1usize << cur_shift;
        if cur_units >= target_units || cur_units > MAX_SUBDIVIDE_UNITS / 2 {
            break;
        }
        unit_log -= 1;
    }
    unit_log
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
    log_lifetime: u32,
    leaf: LeafIndex,
) -> Vec<Vec<Digest>> {
    let first = above(leaf, CACHED_LEVEL) << CACHED_LEVEL;
    let leaf_count = 1 << (log_lifetime as usize).min(CACHED_LEVEL);
    let base = wots_public_leaves(pp, seed, first, leaf_count);
    build_levels(pp, seed, first, 0, CACHED_LEVEL, base)
}

/// Computes the root of a full `2^height` (`height <= CACHED_LEVEL`) leaf subtree starting at
/// `first`, using the L1-fused WOTS kernel and heap-backed scratch buffers to keep thread stacks
/// small.
fn subtree_chunk_root(pp: &PublicParam, seed: &Seed, first: LeafIndex, height: usize) -> Digest {
    debug_assert!(height <= CACHED_LEVEL);
    let leaf_count = 1usize << height;
    let mut nodes = vec![[0u8; N]; leaf_count];
    wots_leaves_fused(pp, seed, first, &mut nodes);
    if height == 0 {
        return nodes[0];
    }
    let mut parents = vec![[0u8; N]; leaf_count / 2];
    let mut count = leaf_count;
    for level in 1..=height {
        let parent_count = count / 2;
        xmss_merkle_nodes(
            pp,
            level as u32,
            first >> level,
            &nodes[..count],
            &mut parents[..parent_count],
        );
        core::mem::swap(&mut nodes, &mut parents);
        count = parent_count;
    }
    nodes[0]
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
        let parent_count = below.len().div_ceil(2);
        let mut parents = vec![[0u8; N]; parent_count];
        if first_below & 1 == 0 && below.len() == parent_count * 2 {
            // Complete level: children are already contiguous in `below`, avoiding an extra copy
            // (80 MiB at b=32).
            xmss_merkle_nodes(pp, level as u32, first_here, below, &mut parents);
        } else {
            let mut pair = [[0u8; N]; 2];
            for (i, dst) in parents.iter_mut().enumerate() {
                let j = first_here + i as u32;
                pair[0] = node_or_surrogate(pp, seed, below, first_below, level - 1, 2 * j);
                pair[1] = node_or_surrogate(pp, seed, below, first_below, level - 1, 2 * j + 1);
                xmss_merkle_nodes(pp, level as u32, j, &pair, core::slice::from_mut(dst));
            }
        }
        levels.push(parents);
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

/// Computes `n` consecutive WOTS Merkle leaves starting at `first`, fusing secret derivation,
/// chain steps, and public key compression in L1 cache.
fn wots_public_leaves(
    pp: &PublicParam,
    seed: &Seed,
    first: LeafIndex,
    n: usize,
) -> Vec<Digest> {
    let mut leaves = vec![[0u8; N]; n];
    wots_leaves_fused(pp, seed, first, &mut leaves);
    leaves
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
pub(super) fn key_values(
    seed: &Seed,
    leaves: &RangeInclusive<LeafIndex>,
) -> (PublicParam, Zeroizing<SkPrf>) {
    let mut prefix = [0u8; PUBLIC_PARAM_LEN];
    prefix[..SEED_TAG.len()].copy_from_slice(SEED_TAG);
    prefix[12..16].copy_from_slice(&leaves.start().to_be_bytes());
    prefix[16..].copy_from_slice(&leaves.end().to_be_bytes());

    let mut out = Zeroizing::new([0u8; PUBLIC_PARAM_LEN + 32]);
    shake256(&[&prefix, &adrs(ADRS_KEYS, 0, 0, 0), seed], &mut *out);
    let (pp, sk_prf) = out.split_first_chunk().unwrap();
    (*pp, Zeroizing::new(sk_prf.try_into().unwrap()))
}
const _: () = assert!(SEED_TAG.len() + 4 == 12 && PUBLIC_PARAM_LEN == 20);

/// Derives secret digests via one SHAKE256 call on `P | A | S`.
fn secrets(pp: &PublicParam, seed: &Seed, a: &Adrs, out: &mut [Digest]) {
    shake256(&[pp, a, seed], out.as_flattened_mut());
}

/// Batched `th_digests` over many equal-sized inputs (`K` digests each), wiping all intermediate
/// input/output buffers before returning, best effort.
#[cfg(test)]
fn th_many<const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Adrs, [Digest; K])>,
) -> Vec<Digest> {
    use super::PREFIX_LEN;
    use super::primitives::truncate;
    use crate::keccak::{OUT_LEN, hash_many};
    let input_len = PREFIX_LEN + K * N;
    let mut data = Zeroizing::new(Vec::with_capacity(inputs.len() * input_len));
    for (a, values) in inputs {
        data.extend_from_slice(pp);
        data.extend_from_slice(&a);
        data.extend_from_slice(values.as_flattened());
    }
    let count = data.len() / input_len;
    let mut wide = Zeroizing::new(vec![[0u8; OUT_LEN]; count]);
    hash_many(&data, input_len, wide.as_flattened_mut());
    wide.iter().map(|&digest| truncate(digest)).collect()
}

#[cfg(test)]
mod tests {
    use super::super::primitives::{ADRS_CHAIN, chain, node, th_digests, wots_pk};
    use super::super::{CHAIN_LEN, MESSAGE_LEN, SEED_LEN};
    use super::*;

    fn one_key_leaf(pp: &PublicParam, seed: &Seed, e: LeafIndex) -> Digest {
        let mut chain_starts = [[0; N]; V];
        wots_secrets(pp, seed, e, &mut chain_starts);
        let ends = core::array::from_fn(|i| chain(pp, e, i, 0..CHAIN_LEN - 1, chain_starts[i]));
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
            let root = Tree::build(&pp, &seed, b, KeygenOptions::new()).unwrap().root();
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

    #[test]
    fn cancel_before_upper_tree_folding_aborts_xmss_keygen() {
        let seed = [8; SEED_LEN];
        let mut checks = 0usize;
        let mut saw_final = false;
        let opts = KeygenOptions::new()
            .with_threads(core::num::NonZeroUsize::new(1).unwrap())
            .with_cancel_check(|| {
                checks += 1;
                // Call 1 is preflight; call 2 is the pre-folding check after the single chunk.
                checks >= 2
            })
            .with_progress(|done, total| {
                if done == total {
                    saw_final = true;
                }
            });
        let err = SecretKey::from_seed_with_options(&seed, 4, opts).unwrap_err();
        assert_eq!(err, Error::Cancelled);
        assert_eq!(checks, 2);
        assert!(!saw_final);
    }

    #[test]
    fn xmss_unit_log_stays_bounded_under_extreme_threads() {
        for hw in [1usize, 4, 32, 1024, usize::MAX] {
            for b in [0u32, 1, 4, 10, 12, 16, 20, 24, 32] {
                let unit_log = xmss_unit_log(b, Some(NonZeroUsize::MAX), hw);
                let max_unit = (b as usize).min(CACHED_LEVEL);
                assert!(unit_log <= max_unit, "b={b} hw={hw} unit_log={unit_log}");
                let count = cached_nodes(b);
                let num_units = 1usize << (b as usize - unit_log);
                assert!(num_units >= count);
                if b >= 24 {
                    // Already >= 2^14 cached nodes: must never subdivide further.
                    assert_eq!(unit_log, CACHED_LEVEL, "b={b} hw={hw}");
                    assert_eq!(num_units, count, "b={b} hw={hw}");
                } else {
                    assert!(num_units <= (1 << 14), "b={b} hw={hw} num_units={num_units}");
                }
                if hw == 1 {
                    assert_eq!(unit_log, max_unit);
                }
            }
        }

        // End-to-end keygen with `NonZeroUsize::MAX` threads produces the exact same key.
        let seed = [0x44; SEED_LEN];
        let expected = SecretKey::from_seed(&seed, 12).unwrap();
        let actual = SecretKey::from_seed_with_options(
            &seed,
            12,
            KeygenOptions::new().with_threads(NonZeroUsize::MAX),
        )
        .unwrap();
        assert_eq!(actual.public_key(), expected.public_key());
        assert_eq!(actual.cache_to_bytes(), expected.cache_to_bytes());
    }

    #[test]
    fn xmss_keygen_succeeds_on_constrained_stack() {
        let seed = [0x66; SEED_LEN];
        let msg = [0x33u8; MESSAGE_LEN];

        let (pk, sig) = std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(move || {
                let sk = SecretKey::from_seed_with_options(
                    &seed,
                    10,
                    KeygenOptions::new().with_threads(NonZeroUsize::new(1).unwrap()),
                )
                .unwrap();
                let pk = sk.public_key();
                let sig = sk.sign(&msg, 777).unwrap();
                (pk, sig)
            })
            .expect("spawn constrained-stack thread")
            .join()
            .expect("xmss keygen on 128 KiB stack");
        pk.verify(&msg, &sig).unwrap();
    }
}
