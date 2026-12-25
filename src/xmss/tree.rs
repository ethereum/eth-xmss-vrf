//! Shared Merkle tree primitives (`no_std`) over the `2^32` one-time keys.

use super::LeafIndex;
use super::hash::{ADRS_TREE, Adrs, Digest, PublicParam, adrs, th_digests};

/// Lowest tree level cached in memory by a secret key: each node covers `2^10` leaves.
pub(super) const CACHED_LEVEL: usize = 10;

/// Merkle parent at height `level` and index `j`: `Th(P, ADRSc(TREE, 0, level, j), left | right)`.
pub fn node(pp: &PublicParam, level: usize, j: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pp, &node_adrs(level, j), children)
}

/// Address of Merkle node `j` at `level`.
pub fn node_adrs(level: usize, j: u32) -> Adrs {
    adrs(ADRS_TREE, 0, level as u32, j)
}

/// Node index at `level` above `leaf`.
pub(super) fn above(leaf: LeafIndex, level: usize) -> u32 {
    (u64::from(leaf) >> level) as u32
}
