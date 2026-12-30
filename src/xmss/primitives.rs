//! Shared `no_std` leanXMSS building blocks:
//!
//! - Domain separation, FIPS 205 compressed addresses ([`adrs`], layer 0, tree 0), and tweakable
//!   hash `Th(P, A, x) = Truncate_n(Keccak256(P | A | x))` ([`th`], [`th_digests`]).
//! - WOTS+C one-time signature primitives: `v = 80` hash chains of `w - 1 = 3` steps with a
//!   target-sum code (`T = 160`) over `Keccak256(R | P | root | FRAME | M | BE32(e))`.
//! - Merkle tree node hashing over the `2^32` one-time keys.

use super::{
    ADRS_LEN, Adrs, CHAIN_LEN, Digest, LEAF_INDEX_SIZE, LeafIndex, MESSAGE_LEN, Message, N,
    PUBLIC_PARAM_LEN, PublicParam, RANDOMIZER_LEN, Randomizer, TARGET_SUM, V, W,
};
use crate::keccak::{Hash, RATE, hash, hash_parts};

// ---------------------------------------------------------------------------
// Tweakable hash & FIPS 205 addressing
// ---------------------------------------------------------------------------

/// Address type for WOTS+ chain steps.
pub(super) const ADRS_CHAIN: u8 = 0;
/// Address type for WOTS+ public key compression.
pub(super) const ADRS_WOTS_PK: u8 = 1;
/// Address type for Merkle tree internal nodes.
pub(super) const ADRS_TREE: u8 = 2;
/// Address type for WOTS+ secret key derivation.
pub(super) const ADRS_WOTS_PRF: u8 = 5;
/// Address type for surrogate nodes of pruned keys.
pub(super) const ADRS_SURROGATE: u8 = 8;
/// Address type for root key derivation (`P | SK.prf`).
pub(super) const ADRS_KEYS: u8 = 9;

/// FIPS 205 compressed address at layer 0, tree 0:
/// `0u8 (layer) | 0u64 (tree) | typ | BE32(keypair) | BE32(word2) | BE32(word3)`.
pub(super) fn adrs(typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    let mut a = [0u8; ADRS_LEN];
    a[9] = typ;
    a[10..14].copy_from_slice(&keypair.to_be_bytes());
    a[14..18].copy_from_slice(&word2.to_be_bytes());
    a[18..22].copy_from_slice(&word3.to_be_bytes());
    a
}

/// First `N` bytes of a 32-byte Keccak-256 digest.
pub(super) fn truncate(digest: Hash) -> Digest {
    digest[..N].try_into().unwrap()
}

/// FIPS 205 pure-mode context framing: `0x00 | len(context) | context`.
const fn frame<const F: usize>(context: &[u8]) -> [u8; F] {
    assert!(context.len() <= u8::MAX as usize);
    assert!(F == context.len() + 2);
    let mut out = [0u8; F];
    out[1] = context.len() as u8;
    let mut i = 0;
    while i < context.len() {
        out[2 + i] = context[i];
        i += 1;
    }
    out
}

/// Tweakable hash `Th(P, A, x) = Truncate_n(Keccak256(P | A | x))`.
fn th(pp: &PublicParam, a: &Adrs, x: &[u8]) -> Digest {
    truncate(hash_parts(&[pp, a, x]))
}

/// Tweakable hash over `K` concatenated `N`-byte digests.
pub(super) fn th_digests<const K: usize>(pp: &PublicParam, a: &Adrs, values: &[Digest; K]) -> Digest {
    th(pp, a, values.as_flattened())
}

// ---------------------------------------------------------------------------
// WOTS+C primitives
// ---------------------------------------------------------------------------

/// Domain context string: `leanXMSS:160-v1` padded with 3 zero bytes (18 bytes).
const CONTEXT: [u8; 18] = *b"leanXMSS:160-v1\0\0\0";
/// FIPS 205 pure-mode framing: `0x00 | len(CONTEXT) | CONTEXT`.
pub(super) const FRAME: [u8; CONTEXT.len() + 2] = frame(&CONTEXT);
/// Byte length of the message digest input `R | P | root | FRAME | M | BE32(e)` (124 bytes < 136).
pub(super) const DIGEST_INPUT_LEN: usize =
    RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE;
const _: () = assert!(DIGEST_INPUT_LEN == 124 && DIGEST_INPUT_LEN < RATE);

/// One step of chain `i` for leaf `e`, from position `j` to `j + 1`.
pub(super) fn chain_step(pp: &PublicParam, e: LeafIndex, i: usize, j: usize, value: &Digest) -> Digest {
    th(pp, &chain_adrs(e, i, j), value)
}

/// Walks `steps` (positions `start..end`) of chain `chain_index` for `leaf_index`.
pub(super) fn chain(
    pp: &PublicParam,
    leaf_index: LeafIndex,
    chain_index: usize,
    steps: core::ops::Range<usize>,
    mut value: Digest,
) -> Digest {
    debug_assert!(steps.end < CHAIN_LEN);
    for step in steps {
        value = chain_step(pp, leaf_index, chain_index, step, &value);
    }
    value
}

/// Address of chain `i`, step `j` for leaf `e`.
pub(super) fn chain_adrs(e: LeafIndex, i: usize, j: usize) -> Adrs {
    adrs(ADRS_CHAIN, e, i as u32, j as u32)
}

/// Address of leaf `e`'s WOTS public key compression.
pub(super) fn wots_pk_adrs(e: LeafIndex) -> Adrs {
    adrs(ADRS_WOTS_PK, e, 0, 0)
}

/// Compresses the `v` WOTS chain ends into leaf `e`'s Merkle leaf digest.
pub(super) fn wots_pk(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &wots_pk_adrs(e), ends)
}

/// Builds the 124-byte message digest input `R | P | root | FRAME | M | BE32(e)`.
pub(super) fn digest_input(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0u8; DIGEST_INPUT_LEN];
    let parts: [&[u8]; 6] = [randomizer, pp, root, &FRAME, message, &e.to_be_bytes()];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    out
}

/// Message digest `Keccak256(R | P | root | FRAME | M | BE32(e))`.
pub(super) fn message_digest(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> Hash {
    hash(&digest_input(randomizer, pp, root, e, message))
}

/// Extracts the `v = 80` base-4 digits from the first 20 bytes of `digest` (MSB first).
pub(super) fn digits(digest: &Hash) -> [u8; V] {
    const _: () = assert!(W == 2);
    core::array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// Returns the digits of `digest` if they sum to `TARGET_SUM`, else `None`.
pub(super) fn codeword(digest: &Hash) -> Option<[u8; V]> {
    let x = digits(digest);
    let sum: usize = x.iter().map(|&d| usize::from(d)).sum();
    (sum == TARGET_SUM).then_some(x)
}

// ---------------------------------------------------------------------------
// Merkle tree primitives
// ---------------------------------------------------------------------------

/// Merkle parent at height `level` and index `j`: `Th(P, ADRSc(TREE, 0, level, j), left | right)`.
pub(super) fn node(pp: &PublicParam, level: usize, j: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pp, &node_adrs(level, j), children)
}

/// Address of Merkle node `j` at `level`.
pub(super) fn node_adrs(level: usize, j: u32) -> Adrs {
    adrs(ADRS_TREE, 0, level as u32, j)
}
