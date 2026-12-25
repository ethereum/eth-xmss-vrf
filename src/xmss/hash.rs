//! Domain separation, FIPS 205 compressed addresses ([`adrs`], layer 0, tree 0), and tweakable
//! hash `Th(P, A, x) = Truncate_n(Keccak256(P | A | x))` ([`th`], [`th_digests`]).

use crate::keccak_hash::{Hash, hash_parts};

/// `n`: truncated hash digest and Merkle node length, in bytes (160 bits).
pub const N: usize = 20;
/// A 20-byte truncated Keccak-256 digest / Merkle node.
pub type Digest = [u8; N];

/// Byte length of the public parameter `P`.
pub const PUBLIC_PARAM_LEN: usize = N;
/// Public parameter `P`, unique per key.
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

/// Byte length of a FIPS 205 compressed address `ADRS^c`.
pub const ADRS_LEN: usize = 22;
/// A 22-byte FIPS 205 compressed address (layer 0, tree 0).
pub type Adrs = [u8; ADRS_LEN];

/// Byte length of `P | A`, where the tweakable hash payload begins.
pub const PREFIX_LEN: usize = PUBLIC_PARAM_LEN + ADRS_LEN;

/// Address type for WOTS+ chain steps.
pub const ADRS_CHAIN: u8 = 0;
/// Address type for WOTS+ public key compression.
pub const ADRS_WOTS_PK: u8 = 1;
/// Address type for Merkle tree internal nodes.
pub const ADRS_TREE: u8 = 2;
/// Address type for WOTS+ secret key derivation.
pub const ADRS_WOTS_PRF: u8 = 5;
/// Address type for surrogate nodes of pruned keys.
pub const ADRS_SURROGATE: u8 = 8;
/// Address type for root key derivation (`P | SK.prf`).
pub const ADRS_KEYS: u8 = 9;

/// FIPS 205 compressed address at layer 0, tree 0:
/// `0u8 (layer) | 0u64 (tree) | typ | BE32(keypair) | BE32(word2) | BE32(word3)`.
pub fn adrs(typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    let mut a = [0u8; ADRS_LEN];
    a[9] = typ;
    a[10..14].copy_from_slice(&keypair.to_be_bytes());
    a[14..18].copy_from_slice(&word2.to_be_bytes());
    a[18..22].copy_from_slice(&word3.to_be_bytes());
    a
}

/// First `N` bytes of a 32-byte Keccak-256 digest.
pub fn truncate(digest: Hash) -> Digest {
    digest[..N].try_into().unwrap()
}

/// FIPS 205 pure-mode context framing: `0x00 | len(context) | context`.
pub const fn frame<const F: usize>(context: &[u8]) -> [u8; F] {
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
pub fn th(pp: &PublicParam, a: &Adrs, x: &[u8]) -> Digest {
    truncate(hash_parts(&[pp, a, x]))
}

/// Tweakable hash over `K` concatenated `N`-byte digests.
pub fn th_digests<const K: usize>(pp: &PublicParam, a: &Adrs, values: &[Digest; K]) -> Digest {
    th(pp, a, values.as_flattened())
}
