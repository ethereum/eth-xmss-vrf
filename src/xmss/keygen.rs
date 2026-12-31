//! Key generation (`KeyGen`), cached Merkle tree construction, and [`SecretKey`] storage/cache
//! (requires `std`).
//!
//! A key pruned at `b` has real leaves `0..2^b`. At each level from `b` up to 31, node `1` is a
//! deterministic surrogate derived from the seed in place of the absent subtree.
//!
//! [`SecretKey`] caches its Merkle tree from level 13 up and maintains a lazy 2-slot in-memory
//! cache of bottom `2^13` subtrees (active + optional pre-warmed next subtree, up to ~640 KiB
//! total, ephemeral and never serialized).

use core::ops::RangeInclusive;
use std::sync::Mutex;

use zeroize::Zeroizing;

use super::fused::{wots_leaves_fused, xmss_merkle_nodes};
use super::primitives::{ADRS_KEYS, ADRS_SURROGATE, ADRS_WOTS_PRF, adrs, node};
use super::verify::PublicKey;
use super::{
    Adrs, Digest, LOG_LIFETIME, LeafIndex, N, PUBLIC_PARAM_LEN, PublicParam, SEED_TAG, Seed, V,
};
use crate::keccak::{shake256, wipe};
#[cfg(feature = "gpu")]
use crate::keygen::{BatchChecker, BatchProgress};
use crate::keygen::par_fill_vec;
use crate::{Error, KeygenOptions};

/// A stateful leanXMSS secret key holding the seed, `SK.prf`, public key, cached upper tree
/// (from level 13 up), and a lazy 2-slot ephemeral cache of bottom `2^13` subtrees (up to
/// ~640 KiB once both slots are populated, kept in memory until dropped and never serialized).
///
/// Call [`Self::prepare_subtree`] ahead of startup or a `2^13` leaf boundary to warm a slot off
/// the signing critical path.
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
    /// leaf and level-13 subtree generation.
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
    /// checked between GPU batches; `with_threads` bounds CPU threads used for per-batch GPU/CPU
    /// cross-checking or CPU fallback when `log_lifetime < 13`).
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

/// Lowest tree level cached in memory by [`Tree`]: each node covers `2^13` leaves (matching
/// ERC-8519's level-13 XMSS cache interchange level).
pub(super) const CACHED_LEVEL: usize = 13;

/// Cached bottom `2^CACHED_LEVEL` subtree for a single subtree index (`~320 KiB` of public
/// digests).
pub(super) struct ActiveSubtree {
    pub(super) index: u32,
    pub(super) levels: Vec<Vec<Digest>>,
}

/// Cached upper tree (`CACHED_LEVEL..=LOG_LIFETIME`) of a key with `2^log_lifetime` leaves, plus
/// a lazy 2-slot (`[primary, secondary]`) in-memory cache of bottom subtrees.
pub(super) struct Tree {
    pub(super) log_lifetime: u32,
    pub(super) upper: Vec<Vec<Digest>>,
    pub(super) subtrees: Mutex<[Option<ActiveSubtree>; 2]>,
}

impl Tree {
    fn build(
        pp: &PublicParam,
        seed: &Seed,
        log_lifetime: u32,
        options: KeygenOptions<'_>,
    ) -> Result<Self, Error> {
        let (cached, mut progress) =
            par_fill_vec(cached_nodes(log_lifetime), 1, [0u8; N], options, |chunk_idx, dst| {
                dst[0] = cached_subtree_root(pp, seed, log_lifetime, (chunk_idx as u32) << CACHED_LEVEL);
            })?;
        progress.check_cancelled()?;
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
        let verify_threads = progress.verify_threads();
        let mut checker = BatchChecker::new("leanXMSS", count, seed, |idx| {
            cached_subtree_root_with_threads(
                pp,
                seed,
                log_lifetime,
                (idx as u32) << CACHED_LEVEL,
                verify_threads,
            )
        });
        let cached = gpu.compute_xmss_cached_level(pp, seed, count, &mut progress, &mut checker)?;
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
        let real_top = (log_lifetime as usize).max(CACHED_LEVEL);
        let mut upper = build_merkle(pp, 0, CACHED_LEVEL, real_top, cached);
        extend_spine(pp, seed, real_top, LOG_LIFETIME, &mut upper);
        Self {
            log_lifetime,
            upper,
            subtrees: Mutex::new([None, None]),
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
    let real_top = (log_lifetime as usize).min(CACHED_LEVEL);
    let base = wots_public_leaves(pp, seed, first, 1 << real_top);
    let mut levels = build_merkle(pp, first, 0, real_top, base);
    extend_spine(pp, seed, real_top, CACHED_LEVEL, &mut levels);
    levels
}

/// Computes the level-`CACHED_LEVEL` root for the subtree starting at `first` without retaining
/// intermediate levels for full subtrees (`log_lifetime >= CACHED_LEVEL`).
pub(crate) fn cached_subtree_root(
    pp: &PublicParam,
    seed: &Seed,
    log_lifetime: u32,
    first: LeafIndex,
) -> Digest {
    cached_subtree_root_with_threads(pp, seed, log_lifetime, first, 1)
}

/// Computes the level-`CACHED_LEVEL` root for the subtree starting at `first`, optionally
/// splitting its `2^CACHED_LEVEL` WOTS leaves across up to `threads` CPU threads.
fn cached_subtree_root_with_threads(
    pp: &PublicParam,
    seed: &Seed,
    log_lifetime: u32,
    first: LeafIndex,
    threads: usize,
) -> Digest {
    if (log_lifetime as usize) < CACHED_LEVEL {
        return subtree(pp, seed, log_lifetime, first)[CACHED_LEVEL][0];
    }
    let leaf_count = 1usize << CACHED_LEVEL;
    let mut nodes = vec![[0u8; N]; leaf_count];
    let workers = threads.clamp(1, leaf_count);
    if workers == 1 {
        wots_leaves_fused(pp, seed, first, &mut nodes);
    } else {
        let chunk_size = leaf_count.div_ceil(workers);
        std::thread::scope(|s| {
            let mut rest = nodes.as_mut_slice();
            let mut chunk_first = first;
            while rest.len() > chunk_size {
                let (head, tail) = rest.split_at_mut(chunk_size);
                let start = chunk_first;
                s.spawn(move || wots_leaves_fused(pp, seed, start, head));
                chunk_first += chunk_size as u32;
                rest = tail;
            }
            wots_leaves_fused(pp, seed, chunk_first, rest);
        });
    }
    let mut parents = vec![[0u8; N]; leaf_count / 2];
    let mut count = leaf_count;
    for level in 1..=CACHED_LEVEL {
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

/// Builds real Merkle levels `from..=to` upward from `base` (nodes at `from`, starting at `first`).
fn build_merkle(
    pp: &PublicParam,
    first: u32,
    from: usize,
    to: usize,
    base: Vec<Digest>,
) -> Vec<Vec<Digest>> {
    debug_assert_eq!(base.len(), 1 << (to - from));
    let mut levels = Vec::with_capacity(to - from + 1);
    levels.push(base);
    for level in from + 1..=to {
        let below = levels.last().unwrap();
        let first_here = first >> (level - from);
        let mut parents = vec![[0u8; N]; below.len() / 2];
        xmss_merkle_nodes(pp, level as u32, first_here, below, &mut parents);
        levels.push(parents);
    }
    levels
}

/// Extends `levels` (whose top is node `0` at `from`) up to level `to` by hashing with each
/// level's surrogate at node `1`.
fn extend_spine(
    pp: &PublicParam,
    seed: &Seed,
    from: usize,
    to: usize,
    levels: &mut Vec<Vec<Digest>>,
) {
    for level in from..to {
        let top = levels.last().unwrap()[0];
        let parent = node(pp, level + 1, 0, &[top, surrogate(pp, seed, level)]);
        levels.push(vec![parent]);
    }
}

/// Surrogate of node `1` at `level` (`level >= log_lifetime`), standing in for the absent right
/// subtree above leaves `2^level..2^(level + 1)`.
pub(super) fn surrogate(pp: &PublicParam, seed: &Seed, level: usize) -> Digest {
    let mut out = [[0u8; N]];
    secrets(pp, seed, &adrs(ADRS_SURROGATE, 0, level as u32, 1), &mut out);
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

#[cfg(test)]
mod tests {
    use super::super::primitives::{chain, node, wots_pk};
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
            debug_assert_eq!(j, 1);
            surrogate(pp, seed, level)
        } else if level == 0 {
            one_key_leaf(pp, seed, j)
        } else {
            let child = |c| by_the_rule(pp, seed, b, level - 1, c);
            node(pp, level, j, &[child(2 * j), child(2 * j + 1)])
        }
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
    fn xmss_keygen_succeeds_on_constrained_stack() {
        let seed = [0x66; SEED_LEN];
        let msg = [0x33u8; MESSAGE_LEN];

        let (pk, sig) = std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(move || {
                let sk = SecretKey::from_seed_with_options(
                    &seed,
                    10,
                    KeygenOptions::new().with_threads(core::num::NonZeroUsize::new(1).unwrap()),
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
