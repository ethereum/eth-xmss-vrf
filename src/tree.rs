//! The Merkle tree over the `2^32` one-time keys.
//!
//! A key pruned at `b` has real leaves `0..2^b`. At each level from `b` up to 31, node `1` is a
//! deterministic surrogate derived from the seed in place of the absent subtree.

use crate::LeafIndex;
use crate::hash::{ADRS_TREE, Adrs, Digest, PublicParam, adrs, th_digests};

/// Lowest tree level cached in memory by [`Tree`]: each node covers `2^10` leaves.
pub(crate) const CACHED_LEVEL: usize = 10;

/// Merkle parent at height `level` and index `j`: `Th(P, ADRSc(TREE, 0, level, j), left | right)`.
pub fn node(pp: &PublicParam, level: usize, j: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pp, &node_adrs(level, j), children)
}

/// Address of Merkle node `j` at `level`.
pub fn node_adrs(level: usize, j: u32) -> Adrs {
    adrs(ADRS_TREE, 0, level as u32, j)
}

/// Computes the Merkle root above `leaf` at `leaf_index` by hashing up through `path`.
pub(crate) fn compute_root(
    pp: &PublicParam,
    leaf_index: LeafIndex,
    mut current: Digest,
    path: &[Digest],
) -> Digest {
    let mut index = leaf_index;
    for (step, &sibling) in path.iter().enumerate() {
        let children = if index & 1 == 0 {
            [current, sibling]
        } else {
            [sibling, current]
        };
        index >>= 1;
        current = node(pp, step + 1, index, &children);
    }
    current
}

/// Checks whether `leaf` at `leaf_index` hashes up through `path` to `expected_root`.
pub(crate) fn verify_merkle_proof(
    pp: &PublicParam,
    leaf_index: LeafIndex,
    leaf: Digest,
    path: &[Digest],
    expected_root: &Digest,
) -> bool {
    compute_root(pp, leaf_index, leaf, path) == *expected_root
}

/// Node index at `level` above `leaf`.
pub(crate) fn above(leaf: LeafIndex, level: usize) -> u32 {
    (u64::from(leaf) >> level) as u32
}

#[cfg(feature = "std")]
pub(crate) use build::Tree;
#[cfg(all(test, feature = "std"))]
pub(crate) use build::subtree;

#[cfg(feature = "std")]
mod build {
    use super::{CACHED_LEVEL, above, node, node_adrs};
    use crate::hash::{ADRS_SURROGATE, Digest, N, PublicParam, adrs, secrets, th_many};
    use crate::wots::wots_public_leaves;
    use crate::{LOG_LIFETIME, LeafIndex, Seed};

    /// Surrogate of node `1` at `level` (`level >= b`), standing in for the absent right subtree
    /// above leaves `2^level..2^(level + 1)`.
    fn surrogate(pp: &PublicParam, seed: &Seed, level: usize) -> Digest {
        let mut out = [[0u8; N]];
        secrets(pp, seed, &adrs(ADRS_SURROGATE, 0, level as u32, 1), &mut out);
        out[0]
    }

    /// Builds real Merkle levels `from..=to` above `base` (starting at node index `first`).
    fn build_merkle(
        pp: &PublicParam,
        first: u32,
        from: usize,
        to: usize,
        base: Vec<Digest>,
    ) -> Vec<Vec<Digest>> {
        debug_assert_eq!(base.len(), 1 << (to - from));
        let mut levels = vec![base];
        for level in from + 1..=to {
            let below = levels.last().unwrap();
            let first_here = first >> (level - from);
            let inputs = below
                .as_chunks::<2>()
                .0
                .iter()
                .enumerate()
                .map(|(k, &pair)| (node_adrs(level, first_here + k as u32), pair));
            levels.push(th_many(pp, inputs));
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

    fn cached_nodes(b: u32) -> usize {
        1 << (b as usize).saturating_sub(CACHED_LEVEL)
    }

    /// Recomputes levels `0..=CACHED_LEVEL` for the bottom subtree containing `leaf`.
    pub(crate) fn subtree(
        pp: &PublicParam,
        seed: &Seed,
        b: u32,
        leaf: LeafIndex,
    ) -> Vec<Vec<Digest>> {
        let first = above(leaf, CACHED_LEVEL) << CACHED_LEVEL;
        let real_top = (b as usize).min(CACHED_LEVEL);
        let base = wots_public_leaves(pp, seed, first, 1 << real_top);
        let mut levels = build_merkle(pp, first, 0, real_top, base);
        extend_spine(pp, seed, real_top, CACHED_LEVEL, &mut levels);
        levels
    }

    /// Cached upper tree (`CACHED_LEVEL..=LOG_LIFETIME`) of a key pruned at `b`.
    pub(crate) struct Tree {
        pub(crate) b: u32,
        upper: Vec<Vec<Digest>>,
    }

    impl Tree {
        pub(crate) fn build(pp: &PublicParam, seed: &Seed, b: u32) -> Self {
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
        pub(crate) fn build_gpu(
            gpu: &crate::gpu::GpuKeygen,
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
            let real_top = (b as usize).max(CACHED_LEVEL);
            let mut upper = build_merkle(pp, 0, CACHED_LEVEL, real_top, cached);
            extend_spine(pp, seed, real_top, LOG_LIFETIME, &mut upper);
            Self { b, upper }
        }

        pub(crate) fn load(pp: &PublicParam, seed: &Seed, b: u32, cached: &[u8]) -> Option<Self> {
            let (cached, []) = cached.as_chunks::<N>() else {
                return None;
            };
            (cached.len() == cached_nodes(b))
                .then(|| Self::from_cached_level(pp, seed, b, cached.to_vec()))
        }

        pub(crate) fn cached(&self) -> &[Digest] {
            &self.upper[0]
        }

        pub(crate) fn root(&self) -> Digest {
            self.upper[LOG_LIFETIME - CACHED_LEVEL][0]
        }

        /// Authentication path for `leaf` (32 siblings, bottom-up).
        pub(crate) fn path(
            &self,
            pp: &PublicParam,
            seed: &Seed,
            leaf: LeafIndex,
        ) -> [Digest; LOG_LIFETIME] {
            let lower = subtree(pp, seed, self.b, leaf);
            core::array::from_fn(|level| {
                if level >= self.b as usize {
                    debug_assert_eq!(above(leaf, level), 0);
                    return surrogate(pp, seed, level);
                }
                let sibling = above(leaf, level) ^ 1;
                if level < CACHED_LEVEL {
                    let first = above(leaf, CACHED_LEVEL) << (CACHED_LEVEL - level);
                    lower[level][(sibling - first) as usize]
                } else {
                    self.upper[level - CACHED_LEVEL][sibling as usize]
                }
            })
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::hash::key_values;

        fn by_the_rule(pp: &PublicParam, seed: &Seed, b: u32, level: usize, j: u32) -> Digest {
            if u64::from(j) > ((1u64 << b) - 1) >> level {
                assert_eq!(j, 1);
                surrogate(pp, seed, level)
            } else if level == 0 {
                crate::wots::tests::one_key_leaf(pp, seed, j)
            } else {
                let child = |c| by_the_rule(pp, seed, b, level - 1, c);
                node(pp, level, j, &[child(2 * j), child(2 * j + 1)])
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
    }
}
