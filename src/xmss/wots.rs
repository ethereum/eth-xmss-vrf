//! Shared WOTS+C one-time signature primitives (`no_std`): `v = 80` hash chains of `w - 1 = 3`
//! steps with a target-sum code (`T = 160`) in place of a Winternitz checksum.
//!
//! The message digest for leaf `e` is `Keccak256(R | P | root | FRAME | M | BE32(e))`, whose first
//! `n = 20` bytes are read as `v = 80` base-4 digits (MSB first). It is a valid codeword when the
//! digits sum to `T = 160`. Signing grinds `R = R_0 + c` until a codeword is found.

use super::hash::{
    ADRS_CHAIN, ADRS_WOTS_PK, Adrs, Digest, N, PUBLIC_PARAM_LEN, PublicParam, adrs, frame, th,
    th_digests,
};
use super::{
    CHAIN_LEN, LEAF_INDEX_SIZE, LeafIndex, MESSAGE_LEN, Message, RANDOMIZER_LEN, Randomizer,
    TARGET_SUM, V, W,
};
use crate::keccak_hash::{Hash, RATE, hash};

/// Domain context string: `leanXMSS:160-v1` padded with 3 zero bytes (18 bytes).
pub const CONTEXT: [u8; 18] = *b"leanXMSS:160-v1\0\0\0";
/// FIPS 205 pure-mode framing: `0x00 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = frame(&CONTEXT);
/// Byte length of the message digest input `R | P | root | FRAME | M | BE32(e)` (124 bytes < 136).
pub const DIGEST_INPUT_LEN: usize =
    RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE;
const _: () = assert!(DIGEST_INPUT_LEN == 124 && DIGEST_INPUT_LEN < RATE);

/// One step of chain `i` for leaf `e`, from position `j` to `j + 1`.
pub fn chain_step(pp: &PublicParam, e: LeafIndex, i: usize, j: usize, value: &Digest) -> Digest {
    th(pp, &chain_adrs(e, i, j), value)
}

/// Walks `steps` steps of chain `i` for leaf `e`, starting at position `start`.
pub fn chain(
    pp: &PublicParam,
    e: LeafIndex,
    i: usize,
    start: usize,
    steps: usize,
    mut value: Digest,
) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    for j in start..start + steps {
        value = chain_step(pp, e, i, j, &value);
    }
    value
}

/// Address of chain `i`, step `j` for leaf `e`.
pub fn chain_adrs(e: LeafIndex, i: usize, j: usize) -> Adrs {
    adrs(ADRS_CHAIN, e, i as u32, j as u32)
}

/// Address of leaf `e`'s WOTS public key compression.
pub fn wots_pk_adrs(e: LeafIndex) -> Adrs {
    adrs(ADRS_WOTS_PK, e, 0, 0)
}

/// Compresses the `v` WOTS chain ends into leaf `e`'s Merkle leaf digest.
pub fn wots_pk(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &wots_pk_adrs(e), ends)
}

/// Builds the 124-byte message digest input `R | P | root | FRAME | M | BE32(e)`.
pub fn digest_input(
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
pub fn message_digest(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> Hash {
    hash(&digest_input(randomizer, pp, root, e, message))
}

/// Adds `offset` to the 160-bit big-endian randomizer `base` modulo `2^160`.
pub(super) fn randomizer_plus(base: &Randomizer, offset: u64) -> Randomizer {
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

/// Extracts the `v = 80` base-4 digits from the first 20 bytes of `digest` (MSB first).
pub fn digits(digest: &Hash) -> [u8; V] {
    const _: () = assert!(W == 2);
    core::array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// Returns the digits of `digest` if they sum to `TARGET_SUM`, else `None`.
pub fn codeword(digest: &Hash) -> Option<[u8; V]> {
    let x = digits(digest);
    let sum: usize = x.iter().map(|&d| usize::from(d)).sum();
    (sum == TARGET_SUM).then_some(x)
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
