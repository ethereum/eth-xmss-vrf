//! leanVRF key generation, tree caching, and proving (requires `std`).

#[path = "fused.rs"]
mod fused;

use core::ops::{Range, RangeInclusive};

use zeroize::Zeroizing;

use super::{
    LEAF_INPUT_LEN, NODE_INPUT_LEN, Proof, PublicKey, SECRET_INPUT_LEN, Seed, Slot, TREE_DEPTH,
    VALUE_LEN, VRF_LEAF_DOMAIN, VRF_SECRET_DOMAIN, VRF_SURROGATE_DOMAIN, Value, shake40,
};
use crate::keccak::{shake256_many, wipe};
#[cfg(feature = "gpu")]
use crate::keygen::{BatchProgress, verify_gpu_nodes};
use crate::keygen::par_fill_vec;
use crate::{Error, KeygenOptions};
use fused::{vrf_batch_subtrees, vrf_hash_nodes};

/// Height of the subtree one secret batch covers: `2^SECRET_BATCH_LOG` = 1,024 secrets.
const SECRET_BATCH_LOG: usize = 10;

/// Number of 40-byte secrets squeezed from one `VRF_SECRET` SHAKE256 stream.
const SECRET_BATCH_SIZE: usize = 1 << SECRET_BATCH_LOG;

/// `2^CHUNK_LOG` is the single-thread slot chunk size.
const CHUNK_LOG: usize = 16;

/// Number of consecutive 1,024-slot secret batches processed per multi-threaded work unit
/// (2 full 4-wide SIMD groups on x86-64 AVX2/AVX-512, keeping cores dynamically balanced).
const BATCHES_PER_UNIT: usize = 8;

/// Maximum number of secret batches materialized together in one multi-node fold pass when
/// `level > SECRET_BATCH_LOG` (`64 * 40 B = 2.5 KiB` scratch).
const MAX_FOLD_BATCHES: usize = 64;

/// A leanVRF secret key holding its 32-byte seed, inclusive slot range, and cached upper tree.
///
/// Caches one layer of about `sqrt(R)` nodes for a range of `R` slots and all levels above it.
/// Dropping wipes the seed, best effort.
#[derive(Clone)]
pub struct SecretKey {
    seed: Seed,
    /// The range of covered slots, end exclusive.
    slots: Range<u64>,
    /// Height of the cached layer.
    level: usize,
    /// Levels from the cached layer up to the root (left-to-right nodes covering `slots`).
    upper: Vec<Vec<Value>>,
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        wipe(&mut self.seed);
    }
}

impl core::fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SecretKey")
            .field("slots", &self.slots())
            .field("public_key", &self.public_key())
            .finish_non_exhaustive()
    }
}

impl SecretKey {
    /// Derives a key over `slots` (inclusive) from its 32-byte seed.
    ///
    /// Pass `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key
    /// whose root depends on the range. Never reuse one seed with two different slot ranges.
    /// Building hashes every slot of the range once (in parallel across CPU cores when large):
    /// save its cache via [`Self::cache_to_bytes`] and reload it with
    /// [`Self::from_cache_bytes`].
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
    /// longer needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty.
    pub fn from_seed(seed: &Seed, slots: RangeInclusive<Slot>) -> Result<Self, Error> {
        Self::from_seed_with_options(seed, slots, KeygenOptions::new())
    }

    /// Derives a key over `slots` (inclusive) from its 32-byte seed using custom
    /// [`KeygenOptions`] (thread count, cooperative cancellation, and/or calling-thread
    /// progress callback).
    ///
    /// Pass `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key
    /// whose root depends on the range. Never reuse one seed with two different slot ranges.
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
    /// longer needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty, or [`Error::Cancelled`] if
    /// cancelled via [`KeygenOptions::with_cancel`] or [`KeygenOptions::with_cancel_check`].
    pub fn from_seed_with_options(
        seed: &Seed,
        slots: RangeInclusive<Slot>,
        options: KeygenOptions<'_>,
    ) -> Result<Self, Error> {
        let Some(range) = span(&slots) else {
            return Err(Error::InvalidVrfRange {
                first: *slots.start(),
                last: *slots.end(),
            });
        };
        let (level, first, last) = layer(&range);
        let count = (last + 1 - first) as usize;
        let avail = options.requested_threads().map_or_else(
            || std::thread::available_parallelism().map_or(1, usize::from),
            usize::from,
        );
        // On multiple threads, target `BATCHES_PER_UNIT` (8) secret batches per work unit across
        // both `level <= 10` and `level > 10` so all cores stay dynamically balanced and 4-wide
        // SIMD lanes stay saturated. On a single thread, keep the 2^16-slot chunk size.
        let chunk = if avail > 1 {
            if level <= SECRET_BATCH_LOG {
                let nodes_per_batch = 1usize << (SECRET_BATCH_LOG - level);
                (BATCHES_PER_UNIT * nodes_per_batch).min(count).max(1)
            } else {
                let batches_per_node = 1usize << (level - SECRET_BATCH_LOG);
                (BATCHES_PER_UNIT / batches_per_node).min(count).max(1)
            }
        } else {
            (1usize << CHUNK_LOG >> level).max(1)
        };
        let range_ref = &range;
        let (cache, mut progress) =
            par_fill_vec(count, chunk, [0u8; VALUE_LEN], options, |chunk_idx, dst| {
                let j = first + (chunk_idx * chunk) as u64;
                compute_cached_range(seed, range_ref, level, j, dst);
            })?;
        progress.check_cancelled()?;
        let key = Self::cached(*seed, range, level, cache);
        progress.finish()?;
        Ok(key)
    }

    /// Derives a key over `slots` (inclusive) from its 32-byte seed using the GPU for full
    /// cached subtrees when `slots` spans enough slots to benefit from GPU execution.
    ///
    /// Produces the exact same public key and cache bytes as [`Self::from_seed`]. Pass
    /// `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key whose
    /// root depends on the range. Never reuse one seed with two different slot ranges.
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
    /// longer needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty, or [`Error::Gpu`] if GPU
    /// execution fails.
    #[cfg(feature = "gpu")]
    pub fn from_seed_gpu(
        gpu: &crate::GpuKeygen,
        seed: &Seed,
        slots: RangeInclusive<Slot>,
    ) -> Result<Self, Error> {
        Self::from_seed_gpu_with_options(gpu, seed, slots, KeygenOptions::new())
    }

    /// Derives a key over `slots` (inclusive) on the GPU using custom [`KeygenOptions`]
    /// (cooperative cancellation and/or calling-thread progress callback checked between GPU
    /// batches; `with_threads` applies only if a small range falls back to CPU).
    ///
    /// Pass `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key
    /// whose root depends on the range. Never reuse one seed with two different slot ranges.
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
    /// longer needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty, [`Error::Cancelled`] if
    /// cancelled via [`KeygenOptions::with_cancel`] or [`KeygenOptions::with_cancel_check`],
    /// or [`Error::Gpu`] if GPU execution fails.
    #[cfg(feature = "gpu")]
    pub fn from_seed_gpu_with_options(
        gpu: &crate::GpuKeygen,
        seed: &Seed,
        slots: RangeInclusive<Slot>,
        options: KeygenOptions<'_>,
    ) -> Result<Self, Error> {
        let Some(range) = span(&slots) else {
            return Err(Error::InvalidVrfRange {
                first: *slots.start(),
                last: *slots.end(),
            });
        };
        let (level, first, last) = layer(&range);
        // When `level < SECRET_BATCH_LOG` (range <= 2^18 slots), each cached node is smaller
        // than one 1,024-slot secret batch and CPU construction already finishes in
        // milliseconds.
        if level < SECRET_BATCH_LOG {
            return Self::from_seed_with_options(seed, slots, options);
        }

        let end = last + 1;
        let count = (end - first) as usize;
        let mut progress = BatchProgress::new(count as u64, options)?;

        // A cached node `j` contains no surrogates iff `[j << level, (j + 1) << level)` lies
        // wholly inside `range`. Only the first and last cached nodes can be partial.
        let left_partial = (first << level) < range.start;
        let right_partial = ((last + 1) << level) > range.end;
        let full_first = first + u64::from(left_partial);
        let full_end = end - u64::from(right_partial);

        let mut cache = vec![[0u8; VALUE_LEN]; count];

        let compute_cpu_node = |j: u64| -> Value {
            let mut node = [[0u8; VALUE_LEN]];
            compute_cached_range(seed, &range, level, j, &mut node);
            node[0]
        };
        if left_partial {
            progress.check_cancelled()?;
            cache[0] = compute_cpu_node(first);
            progress.advance(1)?;
        }

        if full_first < full_end {
            let full_count = (full_end - full_first) as usize;
            let fold_steps = level - SECRET_BATCH_LOG;
            debug_assert!(fold_steps <= 6);
            let dst_start = (full_first - first) as usize;
            let gpu_nodes = gpu.compute_vrf_cached_level(
                seed,
                full_first,
                full_count,
                fold_steps,
                &mut progress,
                dst_start as u64,
            )?;
            verify_gpu_nodes("leanVRF", &gpu_nodes, &mut progress, |idx| {
                compute_cpu_node(full_first + idx as u64)
            })?;
            cache[dst_start..dst_start + full_count].copy_from_slice(&gpu_nodes);
        }

        if right_partial && last > first {
            progress.check_cancelled()?;
            cache[count - 1] = compute_cpu_node(last);
        }

        progress.check_cancelled()?;
        let key = Self::cached(*seed, range, level, cache);
        progress.into_final().finish()?;
        Ok(key)
    }

    /// Rebuilds a key from its 32-byte seed, authentic 40-byte public key (root), and cache
    /// bytes from [`Self::cache_to_bytes`], without hashing the slot range.
    ///
    /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
    /// longer needed.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidCache`] if the cache is malformed or does not lead to
    /// `public_key`.
    pub fn from_cache_bytes(
        seed: &Seed,
        public_key: &PublicKey,
        bytes: &[u8],
    ) -> Result<Self, Error> {
        Self::parse_cache_bytes(seed, public_key, bytes).ok_or(Error::InvalidCache)
    }

    fn parse_cache_bytes(seed: &Seed, public_key: &PublicKey, bytes: &[u8]) -> Option<Self> {
        let (first, rest) = bytes.split_first_chunk::<4>()?;
        let (last, nodes) = rest.split_first_chunk::<4>()?;
        let (first_slot, last_slot) = (u32::from_le_bytes(*first), u32::from_le_bytes(*last));
        let slots = span(&(first_slot..=last_slot))?;
        let (level, first, last) = layer(&slots);
        let (nodes, []) = nodes.as_chunks::<VALUE_LEN>() else {
            return None;
        };
        if nodes.len() != (last - first + 1) as usize {
            return None;
        }
        let key = Self::cached(*seed, slots, level, nodes.to_vec());
        // The root pins the cached nodes, not where the range ends inside the first and
        // last cached subtrees: verify both boundary slots open under `public_key`.
        let opens = |slot: u32| {
            key.prove(slot)
                .is_ok_and(|proof| public_key.verify(slot.into(), &proof).is_ok())
        };
        (key.public_key() == *public_key && opens(first_slot) && opens(last_slot)).then_some(key)
    }

    /// Encodes the key as its 32-byte secret seed.
    #[must_use]
    pub fn to_bytes(&self) -> Seed {
        self.seed
    }

    /// Encodes the cache: the range's first and last slot (4 little-endian bytes each), then
    /// the cached layer (about `40 * sqrt(R)` bytes). Holds no secret material.
    #[must_use]
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        let (first, last) = self.slots().into_inner();
        [
            &first.to_le_bytes(),
            &last.to_le_bytes(),
            self.upper[0].as_flattened(),
        ]
        .concat()
    }

    /// Returns the 40-byte VRF public key (root of the tree).
    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        PublicKey::from(self.upper[TREE_DEPTH - self.level][0])
    }

    /// Returns the inclusive slot range covered by this key.
    #[must_use]
    pub fn slots(&self) -> RangeInclusive<Slot> {
        (self.slots.start as Slot)..=((self.slots.end - 1) as Slot)
    }

    /// Produces the 1,320-byte VRF proof for `slot` (its 40-byte secret plus 32 siblings).
    ///
    /// Rebuilds the slot's cached subtree in about `2 * sqrt(R)` permutations plus at most
    /// 302 permutations per secret batch in that subtree.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidVrfSlot`] if `slot` is outside the key's range.
    pub fn prove(&self, slot: Slot) -> Result<Proof, Error> {
        if !self.slots.contains(&u64::from(slot)) {
            return Err(Error::InvalidVrfSlot { slot });
        }
        let (slot_u64, level) = (u64::from(slot), self.level);
        let below = (slot_u64 >> level) << level..((slot_u64 >> level) + 1) << level;
        let (secs, levels) = subtrees(&self.seed, &self.slots, below.clone(), level);
        let secret = secs[(slot_u64 - below.start) as usize];
        drop(secs);
        let mut path = [[0u8; VALUE_LEN]; TREE_DEPTH];
        for z in 0..TREE_DEPTH {
            let sibling = (slot_u64 >> z) ^ 1;
            path[z] = if z < level {
                levels[z][(sibling - (below.start >> z)) as usize]
            } else {
                self.node(z, sibling)
            };
        }
        Ok(Proof { secret, path })
    }

    fn cached(seed: Seed, slots: Range<u64>, level: usize, cache: Vec<Value>) -> Self {
        let mut key = Self {
            seed,
            slots,
            level,
            upper: vec![cache],
        };
        for z in level + 1..=TREE_DEPTH {
            let start = key.slots.start >> z;
            let end = (key.slots.end - 1) >> z;
            let count = (end - start + 1) as usize;
            let mut children = Vec::with_capacity(count * 2);
            for j in start..=end {
                children.push(key.node(z - 1, 2 * j));
                children.push(key.node(z - 1, 2 * j + 1));
            }
            let mut parents = vec![[0u8; VALUE_LEN]; count];
            vrf_hash_nodes(&children, &mut parents);
            key.upper.push(parents);
        }
        key
    }

    fn node(&self, level: usize, index: u64) -> Value {
        if outside(&self.slots, level, index) {
            return surrogate(&self.seed, level, index);
        }
        self.upper[level - self.level][(index - (self.slots.start >> level)) as usize]
    }
}

/// Computes cached nodes `first_node..first_node + out.len()` at height `level`, using the
/// L1-fused streaming batch kernel for all full in-range 1,024-slot secret batches.
fn compute_cached_range(
    seed: &Seed,
    range: &Range<u64>,
    level: usize,
    first_node: u64,
    out: &mut [Value],
) {
    if out.is_empty() {
        return;
    }
    if level <= SECRET_BATCH_LOG {
        let nodes_per_batch = 1usize << (SECRET_BATCH_LOG - level);
        let below_start = first_node << level;
        let below_end = (first_node + out.len() as u64) << level;
        // Fast path: aligned to whole 1,024-slot batches and completely inside `range`.
        if (below_start & ((1 << SECRET_BATCH_LOG) - 1)) == 0
            && (below_end & ((1 << SECRET_BATCH_LOG) - 1)) == 0
            && below_start >= range.start
            && below_end <= range.end
        {
            let first_batch = below_start >> SECRET_BATCH_LOG;
            let num_batches = ((below_end - below_start) >> SECRET_BATCH_LOG) as usize;
            debug_assert_eq!(out.len(), num_batches * nodes_per_batch);
            vrf_batch_subtrees(seed, first_batch, num_batches, level, out);
            return;
        }
        // Split into prefix / full in-range interior batches / suffix so interior batches still
        // take the fused SIMD path.
        let first_full_batch =
            (below_start.max(range.start) + ((1 << SECRET_BATCH_LOG) - 1)) >> SECRET_BATCH_LOG;
        let end_full_batch = below_end.min(range.end) >> SECRET_BATCH_LOG;
        if first_full_batch < end_full_batch {
            let mid_start_node = first_full_batch << (SECRET_BATCH_LOG - level);
            let mid_end_node = end_full_batch << (SECRET_BATCH_LOG - level);
            let pre_len = (mid_start_node - first_node) as usize;
            let mid_len = (mid_end_node - mid_start_node) as usize;
            if pre_len > 0 {
                compute_general_nodes(seed, range, level, first_node, &mut out[..pre_len]);
            }
            vrf_batch_subtrees(
                seed,
                first_full_batch,
                (end_full_batch - first_full_batch) as usize,
                level,
                &mut out[pre_len..pre_len + mid_len],
            );
            if pre_len + mid_len < out.len() {
                compute_general_nodes(
                    seed,
                    range,
                    level,
                    mid_end_node,
                    &mut out[pre_len + mid_len..],
                );
            }
            return;
        }
        compute_general_nodes(seed, range, level, first_node, out);
    } else {
        // `level > SECRET_BATCH_LOG`: batch adjacent cached nodes' secret batches together into a
        // contiguous multi-batch fused pass (avoiding half-utilized 2-batch calls at height 11),
        // then fold levels `SECRET_BATCH_LOG + 1..=level` in lockstep.
        let shift = level - SECRET_BATCH_LOG;
        let batches_per_node = 1usize << shift;
        let nodes_per_pass = (MAX_FOLD_BATCHES / batches_per_node).max(1);

        let mut offset = 0usize;
        while offset < out.len() {
            let chunk_nodes = (out.len() - offset).min(nodes_per_pass);
            let chunk_first_node = first_node + offset as u64;
            let first_b = chunk_first_node << shift;
            let total_batches = chunk_nodes * batches_per_node;

            let mut cur = vec![[0u8; VALUE_LEN]; total_batches];
            compute_cached_range(seed, range, SECRET_BATCH_LOG, first_b, &mut cur);
            let mut next = vec![[0u8; VALUE_LEN]; total_batches / 2];

            let mut count = total_batches;
            let mut cur_first = first_b;
            for z in SECRET_BATCH_LOG + 1..=level {
                let parent_count = count / 2;
                vrf_hash_nodes(&cur[..count], &mut next[..parent_count]);
                cur_first >>= 1;
                let span_start = cur_first << z;
                let span_end = (cur_first + parent_count as u64) << z;
                if span_start < range.start || span_end > range.end {
                    for (off, val) in next[..parent_count].iter_mut().enumerate() {
                        let j = cur_first + off as u64;
                        if outside(range, z, j) {
                            *val = surrogate(seed, z, j);
                        }
                    }
                }
                core::mem::swap(&mut cur, &mut next);
                count = parent_count;
            }
            debug_assert_eq!(count, chunk_nodes);
            out[offset..offset + chunk_nodes].copy_from_slice(&cur[..chunk_nodes]);
            offset += chunk_nodes;
        }
    }
}

fn compute_general_nodes(
    seed: &Seed,
    range: &Range<u64>,
    level: usize,
    first_node: u64,
    out: &mut [Value],
) {
    // Emit O(1) surrogates for any node wholly outside `range`, and only run `subtrees` on
    // contiguous sub-slices that overlap `range`.
    let mut i = 0;
    while i < out.len() {
        let j = first_node + i as u64;
        if outside(range, level, j) {
            out[i] = surrogate(seed, level, j);
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        while i < out.len() && !outside(range, level, first_node + i as u64) {
            i += 1;
        }
        let first = first_node + start as u64;
        let count = (i - start) as u64;
        let below = first << level..(first + count) << level;
        let (secs, mut levels) = subtrees(seed, range, below, level);
        drop(secs);
        out[start..i].copy_from_slice(&levels.pop().expect("a subtree has a top level"));
    }
}

/// Secrets of `below` and levels `0..=height` over them, with pruned nodes replaced by
/// surrogates. Secrets are wrapped in [`Zeroizing`] so they wipe automatically on drop.
fn subtrees(
    seed: &Seed,
    range: &Range<u64>,
    below: Range<u64>,
    height: usize,
) -> (Zeroizing<Vec<Value>>, Vec<Vec<Value>>) {
    let secs = secrets(seed, below.clone());
    let leaves: Zeroizing<Vec<[u8; LEAF_INPUT_LEN]>> = Zeroizing::new(
        below
            .clone()
            .zip(secs.iter())
            .map(|(i, secret)| {
                concat::<LEAF_INPUT_LEN>(&[VRF_LEAF_DOMAIN, secret, &i.to_le_bytes()])
            })
            .collect(),
    );
    let mut levels = vec![shake40_each(&leaves)];
    drop(leaves);
    for z in 0..=height {
        if z > 0 {
            levels.push(shake40_each(
                levels[z - 1].as_flattened().as_chunks::<NODE_INPUT_LEN>().0,
            ));
        }
        for (j, value) in (below.start >> z..).zip(&mut levels[z]) {
            if outside(range, z, j) {
                *value = surrogate(seed, z, j);
            }
        }
    }
    (secs, levels)
}

/// Whether the subtree at `(level, index)` holds no slot of `range`.
fn outside(range: &Range<u64>, level: usize, index: u64) -> bool {
    let below = index << level..(index + 1) << level;
    below.end <= range.start || below.start >= range.end
}

fn surrogate(seed: &Seed, level: usize, index: u64) -> Value {
    shake40(&[
        VRF_SURROGATE_DOMAIN,
        seed,
        &index.to_le_bytes(),
        &[level as u8],
    ])
}

/// Secrets for non-empty `slots`, squeezing each covering 1024-slot batch in lockstep.
fn secrets(seed: &Seed, slots: Range<u64>) -> Zeroizing<Vec<Value>> {
    let first_batch = slots.start >> SECRET_BATCH_LOG;
    let last_batch = (slots.end - 1) >> SECRET_BATCH_LOG;
    let batch_count = (last_batch - first_batch + 1) as usize;
    // When only one batch is needed, squeeze only up to the highest requested slot in that batch.
    let secrets_per_batch = if batch_count > 1 {
        SECRET_BATCH_SIZE
    } else {
        (slots.end - (first_batch << SECRET_BATCH_LOG)) as usize
    };
    let bytes_per_batch = VALUE_LEN * secrets_per_batch;

    let mut inputs = Zeroizing::new(Vec::with_capacity(batch_count * SECRET_INPUT_LEN));
    for batch_idx in first_batch..=last_batch {
        inputs.extend_from_slice(VRF_SECRET_DOMAIN);
        inputs.extend_from_slice(seed);
        inputs.extend_from_slice(&batch_idx.to_le_bytes());
    }

    let mut stream = Zeroizing::new(vec![0u8; batch_count * bytes_per_batch]);
    shake256_many(&inputs, SECRET_INPUT_LEN, &mut stream, bytes_per_batch);
    drop(inputs);

    let values = stream.as_chunks::<VALUE_LEN>().0;
    Zeroizing::new(
        slots
            .map(|slot| {
                let batch_offset = ((slot >> SECRET_BATCH_LOG) - first_batch) as usize;
                let slot_in_batch = (slot as usize) & (SECRET_BATCH_SIZE - 1);
                values[batch_offset * secrets_per_batch + slot_in_batch]
            })
            .collect(),
    )
}

fn shake40_each<const N: usize>(inputs: &[[u8; N]]) -> Vec<Value> {
    let mut out = vec![[0u8; VALUE_LEN]; inputs.len()];
    shake256_many(
        inputs.as_flattened(),
        N,
        out.as_flattened_mut(),
        VALUE_LEN,
    );
    out
}

fn concat<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    let mut out = [0u8; N];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    debug_assert_eq!(at, N);
    out
}

fn span(slots: &RangeInclusive<Slot>) -> Option<Range<u64>> {
    (!slots.is_empty()).then(|| u64::from(*slots.start())..u64::from(*slots.end()) + 1)
}

/// Cached layer height (~half the range's subtree height) and first/last node indices.
fn layer(slots: &Range<u64>) -> (usize, u64, u64) {
    let level = (slots.end - slots.start)
        .next_power_of_two()
        .ilog2()
        .div_ceil(2) as usize;
    (level, slots.start >> level, (slots.end - 1) >> level)
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::ops::{Range, RangeInclusive};

    use super::{SecretKey, TREE_DEPTH, VALUE_LEN, Value, compute_cached_range};
    use crate::Error;
    use crate::keccak::{hash, shake256};

    const HIGH: u32 = u32::MAX - 2999;

    const RANGES: [RangeInclusive<u32>; 9] = [
        0..=0,
        0..=1023,
        5..=5,
        3..=999,
        700..=1700,
        1023..=1024,
        (1 << 31) - 3..=(1 << 31) + 2,
        HIGH..=HIGH + 1999,
        u32::MAX - 4..=u32::MAX,
    ];

    const ROOTS: [&str; 9] = [
        "b21394cc8ae2c395cfbb6a4e95b0797eff67b7f9bf9cfb400690aae48cbd52c1584aae4ae3b0e691",
        "c1ca81441b463b03d6f9ab54e692637c18279265b9bc3ce03f40a63e4c63d347c1db9b425108149f",
        "ac5340712811b71e34e47adf17e4a65706451bccfd2a52efd5a6d91933b773b68ae3e9dbdc39cf54",
        "609a86e82fa32c4359b418c3d510a9c514e56efe3c0ec4b4c633985d838e5851f6f71f9f26202b38",
        "a15bca7202a459294a7bd73941849ff98b6535bcd60c9432a396ecb760ce13babea6b0c0f38a1eef",
        "2ee5c79df70d71f385d5d79a3736420c02d2dcb26b8f2724806d3837ddc4df028726d0db25c03f4b",
        "6405e59729dec5164b0e05beff7045899cf075a9b11331203621f67cb19f77964edea0bd16dc9d75",
        "b7b1e30a1687181181e8439646d1c5abcfd85d1e9cb0e34c7eff9238d1bc859bcc8c4abcc8b4c60f",
        "295413220c0280a4d38e9e5ce22a6ca0ab81bb3c3d4aea5350194657fdadd68b3ee5a7c405698b1a",
    ];

    fn seed() -> [u8; 32] {
        hash(b"leanxmss vrf test")
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    /// The tree as `doc/lean_vrf/main.tex` defines it, one hash at a time.
    struct Spec {
        seed: [u8; 32],
        slots: Range<u64>,
        batch: RefCell<(u64, Vec<u8>)>,
    }

    impl Spec {
        fn new(seed: [u8; 32], slots: RangeInclusive<u32>) -> Self {
            let slots = u64::from(*slots.start())..u64::from(*slots.end()) + 1;
            Self {
                seed,
                slots,
                batch: RefCell::new((u64::MAX, Vec::new())),
            }
        }

        fn shake40(parts: &[&[u8]]) -> Value {
            let mut out = [0u8; 40];
            shake256(parts, &mut out);
            out
        }

        fn secret(&self, slot: u64) -> Value {
            let mut batch = self.batch.borrow_mut();
            if batch.0 != slot / 1024 {
                let mut bytes = vec![0u8; 1024 * 40];
                shake256(
                    &[b"VRF_SECRET", &self.seed, &(slot / 1024).to_le_bytes()],
                    &mut bytes,
                );
                *batch = (slot / 1024, bytes);
            }
            batch.1[40 * (slot % 1024) as usize..][..40]
                .try_into()
                .unwrap()
        }

        fn node(&self, height: usize, index: u64) -> Value {
            let below = index << height..(index + 1) << height;
            if below.end <= self.slots.start || below.start >= self.slots.end {
                return Self::shake40(&[
                    b"VRF_SURROGATE",
                    &self.seed,
                    &index.to_le_bytes(),
                    &[height as u8],
                ]);
            }
            if height == 0 {
                return Self::shake40(&[b"VRF_LEAF", &self.secret(index), &index.to_le_bytes()]);
            }
            Self::shake40(&[
                &self.node(height - 1, 2 * index),
                &self.node(height - 1, 2 * index + 1),
            ])
        }
    }

    #[test]
    fn vrf_ranges_match_spec_and_pinned_roots() {
        assert_eq!(
            seed(),
            [
                0xae, 0x8a, 0xd4, 0x09, 0x1d, 0xca, 0x43, 0x64, 0x1a, 0x47, 0xec, 0xcc, 0x40, 0x10,
                0xf7, 0xf8, 0x4a, 0x6e, 0x9c, 0x8f, 0x2d, 0xf7, 0xf4, 0xee, 0x92, 0x96, 0x38, 0xeb,
                0xfc, 0xfa, 0xd0, 0x26,
            ]
        );
        for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
            let key = SecretKey::from_seed(&seed(), slots.clone()).unwrap();
            let pk = key.public_key();
            let spec = Spec::new(seed(), slots.clone());
            assert_eq!(pk.to_bytes(), spec.node(TREE_DEPTH, 0), "{slots:?}");
            assert_eq!(hex(&pk.to_bytes()), expected, "{slots:?}");
            assert_eq!(key.slots(), slots);
            for slot in slots.clone() {
                let proof = key.prove(slot).unwrap();
                assert_eq!(proof.output(), spec.secret(slot.into()), "{slots:?}, slot {slot}");
                let output = pk.verify(slot.into(), &proof).unwrap();
                assert_eq!(output, proof.output());
            }
            let (before, after) = (slots.start().wrapping_sub(1), slots.end().wrapping_add(1));
            assert_eq!(
                key.prove(before).unwrap_err(),
                Error::InvalidVrfSlot { slot: before }
            );
            assert_eq!(
                key.prove(after).unwrap_err(),
                Error::InvalidVrfSlot { slot: after }
            );
        }
    }

    #[test]
    fn vrf_many_cached_nodes_matches_spec() {
        let slots = 12_345..=162_344;
        let key = SecretKey::from_seed(&seed(), slots.clone()).unwrap();
        assert_eq!(
            key.public_key().to_bytes(),
            Spec::new(seed(), slots).node(TREE_DEPTH, 0)
        );
    }

    #[test]
    fn cancel_before_upper_tree_folding_aborts_vrf_keygen() {
        let mut checks = 0usize;
        let mut saw_final = false;
        let opts = crate::KeygenOptions::new()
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
        let err = SecretKey::from_seed_with_options(&seed(), 0..=15, opts).unwrap_err();
        assert_eq!(err, Error::Cancelled);
        assert_eq!(checks, 2);
        assert!(!saw_final);
    }

    /// Independent differential tests for heights 11, 12, and 16 against the scalar `Spec` oracle,
    /// covering multi-node batched `compute_cached_range`, unaligned boundaries, and multi-level
    /// out-of-range surrogates.
    #[test]
    fn vrf_large_subtrees_heights_11_12_16_match_spec() {
        let s = seed();

        // 1. Height 11: full in-range multi-node batch (4 nodes = 8 secret batches) + unaligned
        //    partial range spanning both left and right boundaries.
        {
            let full_slots = 0..=(1u32 << 22) - 1;
            let full_range = 0..(1u64 << 22);
            let spec = Spec::new(s, full_slots);
            let mut got = [[0u8; VALUE_LEN]; 4];
            compute_cached_range(&s, &full_range, 11, 3, &mut got);
            for (k, val) in got.iter().enumerate() {
                assert_eq!(*val, spec.node(11, 3 + k as u64), "h=11 full node {k}");
            }

            let part_slots = 500..=2499;
            let part_range = 500..2500u64;
            let spec = Spec::new(s, part_slots);
            let mut got = [[0u8; VALUE_LEN]; 2];
            compute_cached_range(&s, &part_range, 11, 0, &mut got);
            assert_eq!(got[0], spec.node(11, 0), "h=11 partial node 0");
            assert_eq!(got[1], spec.node(11, 1), "h=11 partial node 1");
        }

        // 2. Height 12: exercises multi-level folding above `SECRET_BATCH_LOG` AND out-of-range
        //    surrogate replacement at both `z = 10` and `z = 11`.
        {
            // Full in-range height-12 subtrees at node indices 2 and 3 (slots 8192..16384).
            let full_slots = 8192..=16383;
            let full_range = 8192..16384u64;
            let spec = Spec::new(s, full_slots);
            let mut got = [[0u8; VALUE_LEN]; 2];
            compute_cached_range(&s, &full_range, 12, 2, &mut got);
            assert_eq!(got[0], spec.node(12, 2), "h=12 full node 2");
            assert_eq!(got[1], spec.node(12, 3), "h=12 full node 3");

            // Unaligned partial ranges inside node 1 (slots 4096..8192) where one entire level-11
            // half is outside `range` (forcing surrogate replacement at z = 10 AND z = 11).
            for (first, last) in [
                (4096 + 500u32, 4096 + 1500u32),
                (4096 + 2500u32, 4096 + 3800u32),
            ] {
                let range = u64::from(first)..u64::from(last) + 1;
                let spec = Spec::new(s, first..=last);
                let mut got = [[0u8; VALUE_LEN]];
                compute_cached_range(&s, &range, 12, 1, &mut got);
                assert_eq!(got[0], spec.node(12, 1), "h=12 partial {first}..={last}");
            }
        }

        // 3. Height 16 (cached level of a full `2^32`-slot VRF tree):
        //    (a) Unaligned partial range inside node 5 where 59 of 64 batches and multiple upper
        //        levels (`z = 10..16`) are out-of-range surrogates.
        //    (b) Full in-range height-16 node at high index 100 (`65,536` slots) verified against
        //        `Spec`.
        {
            let base = 5u64 << 16;
            let first = (base + 777) as u32;
            let last = (base + 5500) as u32;
            let range = u64::from(first)..u64::from(last) + 1;
            let spec = Spec::new(s, first..=last);
            let mut got = [[0u8; VALUE_LEN]];
            compute_cached_range(&s, &range, 16, 5, &mut got);
            assert_eq!(got[0], spec.node(16, 5), "h=16 partial node 5");

            let base_full = 100u64 << 16;
            let full_first = base_full as u32;
            let full_last = (base_full + (1 << 16) - 1) as u32;
            let full_range = base_full..base_full + (1 << 16);
            let spec = Spec::new(s, full_first..=full_last);
            let mut got = [[0u8; VALUE_LEN]];
            compute_cached_range(&s, &full_range, 16, 100, &mut got);
            assert_eq!(got[0], spec.node(16, 100), "h=16 full node 100");
        }
    }

    #[test]
    fn vrf_level_above_secret_batch_proves_and_verifies() {
        // 2^20 + 1 slots -> cached level 11 (> SECRET_BATCH_LOG = 10) with unaligned boundaries,
        // exercising fused keygen (`compute_cached_range`) for `level > 10` end-to-end with
        // cache reload and proving/verification.
        let slots = 500..=(1u32 << 20) + 500;
        let key = SecretKey::from_seed(&seed(), slots.clone()).unwrap();
        let pk = key.public_key();
        let cache = key.cache_to_bytes();
        let reloaded = SecretKey::from_cache_bytes(&seed(), &pk, &cache).unwrap();
        assert_eq!(reloaded.public_key(), pk);
        for slot in [500, 1023, 1024, 2047, 2048, 524_288, (1u32 << 20) + 500] {
            let proof = key.prove(slot).unwrap();
            assert_eq!(pk.verify(slot.into(), &proof).unwrap(), proof.output());
            assert_eq!(reloaded.prove(slot).unwrap(), proof);
        }
    }

    #[test]
    fn vrf_keygen_succeeds_on_constrained_stack() {
        let s = seed();
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(move || {
                // Exercise `compute_cached_range` at heights 10, 11, and 12 on a 128 KiB stack.
                let mut out10 = [[0u8; VALUE_LEN]; 2];
                compute_cached_range(&s, &(0..2048), 10, 0, &mut out10);
                assert_ne!(out10[0], [0u8; VALUE_LEN]);

                let mut out11 = [[0u8; VALUE_LEN]; 2];
                compute_cached_range(&s, &(0..4096), 11, 0, &mut out11);
                assert_ne!(out11[0], [0u8; VALUE_LEN]);

                let mut out12 = [[0u8; VALUE_LEN]];
                compute_cached_range(&s, &(4096..8192), 12, 1, &mut out12);
                assert_ne!(out12[0], [0u8; VALUE_LEN]);
            })
            .expect("spawn constrained-stack thread")
            .join()
            .expect("vrf keygen on 128 KiB stack");
    }
}
