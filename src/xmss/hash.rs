//! Domain separation, FIPS 205 compressed addresses ([`adrs`], layer 0, tree 0), tweakable hash
//! `Th(P, A, x) = Truncate_n(Keccak256(P | A | x))` ([`th`], [`th_many`]), key derivation
//! ([`key_values`], [`secrets`]), and `PRF_msg` ([`first_randomizer`]).

#[cfg(feature = "std")]
use core::ops::RangeInclusive;

#[cfg(feature = "std")]
use super::wots::FRAME;
#[cfg(feature = "std")]
use super::{LEAF_INDEX_SIZE, LeafIndex, MESSAGE_LEN, Message, Randomizer, SEED_TAG, Seed};
use crate::keccak_hash::{Hash, hash_parts};

#[cfg(feature = "std")]
use crate::keccak_hash::{OUT_LEN, hash_many, shake256, wipe};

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

/// Batched [`th_digests`] over many equal-sized inputs (`K` digests each), wiping all intermediate
/// input/output buffers before returning.
#[cfg(feature = "std")]
pub(crate) fn th_many<const K: usize>(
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

/// Secret PRF key `SK.prf` used to derive the initial signature randomizer.
#[cfg(feature = "std")]
pub type SkPrf = [u8; 32];

/// Derives `(P, SK.prf)` from `seed` and leaf range `leaves`:
/// `P | SK.prf = SHAKE256("leanXMSS" | 0^4 | BE32(first) | BE32(last) | ADRSc(KEYS) | S)`.
#[cfg(feature = "std")]
pub fn key_values(seed: &Seed, leaves: &RangeInclusive<LeafIndex>) -> (PublicParam, SkPrf) {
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
#[cfg(feature = "std")]
const _: () = assert!(SEED_TAG.len() + 4 == 12 && PUBLIC_PARAM_LEN == 20);

/// Derives secret digests via one SHAKE256 call on `P | A | S`.
#[cfg(feature = "std")]
pub(crate) fn secrets(pp: &PublicParam, seed: &Seed, a: &Adrs, out: &mut [Digest]) {
    shake256(&[pp, a, seed], out.as_flattened_mut());
}

/// `PRF_msg`: initial signature randomizer
/// `Truncate_n(Keccak256(SK.prf | P | FRAME | M | BE32(e)))`.
#[cfg(feature = "std")]
pub(crate) fn first_randomizer(
    sk_prf: &SkPrf,
    pp: &PublicParam,
    e: LeafIndex,
    message: &Message,
) -> Randomizer {
    truncate(hash_parts(&[
        sk_prf,
        pp,
        &FRAME,
        message,
        &e.to_be_bytes(),
    ]))
}
#[cfg(feature = "std")]
const _: () = assert!(32 + PUBLIC_PARAM_LEN + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE == 116);

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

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
}
