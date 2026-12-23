//! Hashing and domain separation for leanXMSS:
//! - Ethereum Keccak-256 and FIPS 202 SHAKE256 backed by RustCrypto (`sha3`, `keccak`, `zeroize`),
//!   with parallel SIMD batching ([`hash_many`], [`shake256_many`]) via runtime-detected AVX-512,
//!   AVX2, or AArch64 SHA3 backends.
//! - FIPS 205 compressed addresses ([`adrs`], layer 0, tree 0), tweakable hash
//!   `Th(P, A, x) = Truncate_n(Keccak256(P | A | x))` ([`th`], [`th_many`]), key derivation
//!   ([`key_values`], [`secrets`]), and `PRF_msg` ([`first_randomizer`]).

use core::cell::Cell;
use core::ops::RangeInclusive;

use keccak::{Backend, BackendClosure, Keccak, ParState1600, State1600};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Digest as Sha3Digest, Keccak256, Shake256};
use zeroize::Zeroize;

use crate::wots::FRAME;
use crate::{LEAF_INDEX_SIZE, LeafIndex, MESSAGE_LEN, Message, Randomizer, SEED_TAG, SecretKey};

// ---------------------------------------------------------------------------
// Keccak-256 & SHAKE256 primitives (RustCrypto `sha3` + parallel `keccak`)
// ---------------------------------------------------------------------------

/// Full Keccak-256 digest length in bytes.
pub const OUT_LEN: usize = 32;
/// A 32-byte Keccak-256 digest.
pub type Hash = [u8; OUT_LEN];
/// Sponge rate in bytes for both Keccak-256 and SHAKE256: `(1600 - 2 * 256) / 8`.
pub const RATE: usize = 136;
const RATE_LANES: usize = RATE / 8;

/// Domain separation byte for Ethereum's original Keccak-256 (not NIST SHA3-256's `0x06`).
const KECCAK_PAD: u8 = 0x01;
/// Domain separation byte for FIPS 202 SHAKE256.
const SHAKE_PAD: u8 = 0x1F;
/// Closing padding bit of both Keccak-256 and SHAKE256.
const PAD_LAST: u8 = 0x80;

/// Number of Keccak-f\[1600\] permutations required to absorb `len` bytes.
pub const fn permutations(len: usize) -> usize {
    len / RATE + 1
}

/// Number of Keccak-f\[1600\] states processed in parallel by the active RustCrypto backend.
pub fn lanes() -> usize {
    struct Width<'a>(&'a Cell<usize>);
    impl BackendClosure for Width<'_> {
        fn call_once<B: Backend>(self) {
            self.0.set(ParState1600::<B>::default().len());
        }
    }
    let width = Cell::new(1);
    Keccak::new().with_backend(Width(&width));
    width.get()
}

/// Zeroes `items`, best effort, using `zeroize`.
pub fn wipe<T: Zeroize>(items: &mut [T]) {
    for item in items {
        item.zeroize();
    }
}

/// Keccak-256 of `data`.
pub fn hash(data: &[u8]) -> Hash {
    Keccak256::digest(data).into()
}

/// Keccak-256 of `parts` concatenated. With `sha3`'s `zeroize` feature, the internal sponge state
/// is wiped on drop.
pub fn hash_parts(parts: &[&[u8]]) -> Hash {
    let mut hasher = Keccak256::new();
    for part in parts {
        Sha3Digest::update(&mut hasher, part);
    }
    hasher.finalize().into()
}

/// FIPS 202 SHAKE256 of `parts` concatenated, squeezed into `out`.
/// With `sha3`'s `zeroize` feature, the internal sponge state is wiped on drop.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut hasher = Shake256::default();
    for part in parts {
        Update::update(&mut hasher, part);
    }
    hasher.finalize_xof().read(out);
}

#[inline]
fn xor_full_block(state: &mut State1600, block: &[u8]) {
    for (lane, &chunk) in state[..RATE_LANES].iter_mut().zip(block.as_chunks::<8>().0) {
        *lane ^= u64::from_le_bytes(chunk);
    }
}

#[inline]
fn xor_padded_tail(state: &mut State1600, tail: &[u8], pad_first: u8) {
    let mut block = [0u8; RATE];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] ^= pad_first;
    block[RATE - 1] ^= PAD_LAST;
    xor_full_block(state, &block);
    block.zeroize();
}

#[inline]
fn read_bytes(state: &State1600, dst: &mut [u8]) {
    let (full, rem) = dst.as_chunks_mut::<8>();
    for (lane, chunk) in state.iter().zip(full.iter_mut()) {
        *chunk = lane.to_le_bytes();
    }
    if !rem.is_empty() {
        rem.copy_from_slice(&state[full.len()].to_le_bytes()[..rem.len()]);
    }
}

/// Batched Keccak-256 of `n = data.len() / len` equal-length inputs (`len` bytes each), writing
/// `n * OUT_LEN` bytes to `out` using RustCrypto's parallel SIMD `keccak` backend.
pub fn hash_many(data: &[u8], len: usize, out: &mut [u8]) {
    assert!(len > 0, "hash_many requires non-zero input length");
    let count = data.len() / len;
    assert_eq!(data.len(), count * len);
    assert_eq!(out.len(), count * OUT_LEN);

    struct Runner<'a> {
        data: &'a [u8],
        len: usize,
        out: &'a mut [u8],
    }

    impl BackendClosure for Runner<'_> {
        fn call_once<B: Backend>(self) {
            let par_f1600 = B::get_par_f1600();
            let mut states = ParState1600::<B>::default();
            let width = states.len();
            let full_blocks = self.len / RATE;
            let tail_offset = full_blocks * RATE;

            let mut in_chunks = self.data.chunks_exact(width * self.len);
            let mut out_chunks = self.out.chunks_exact_mut(width * OUT_LEN);

            for (in_group, out_group) in in_chunks.by_ref().zip(out_chunks.by_ref()) {
                for state in states.iter_mut() {
                    *state = [0u64; 25];
                }
                for block_idx in 0..full_blocks {
                    let off = block_idx * RATE;
                    for (lane, state) in states.iter_mut().enumerate() {
                        let base = lane * self.len + off;
                        xor_full_block(state, &in_group[base..base + RATE]);
                    }
                    par_f1600(&mut states);
                }
                for (lane, state) in states.iter_mut().enumerate() {
                    let base = lane * self.len + tail_offset;
                    xor_padded_tail(state, &in_group[base..lane * self.len + self.len], KECCAK_PAD);
                }
                par_f1600(&mut states);
                for (lane, state) in states.iter().enumerate() {
                    read_bytes(state, &mut out_group[lane * OUT_LEN..(lane + 1) * OUT_LEN]);
                }
            }

            for (inp, dst) in in_chunks
                .remainder()
                .chunks_exact(self.len)
                .zip(out_chunks.into_remainder().as_chunks_mut::<OUT_LEN>().0)
            {
                *dst = hash(inp);
            }
        }
    }

    Keccak::new().with_backend(Runner { data, len, out });
}

/// Batched FIPS 202 SHAKE256 of `n = data.len() / len` equal-length one-block inputs
/// (`0 < len < RATE`), squeezing `out_len` bytes per input into `out` and wiping all intermediate
/// sponge states.
pub fn shake256_many(data: &[u8], len: usize, out: &mut [u8], out_len: usize) {
    assert!(len > 0 && len < RATE, "shake256_many expects one-block inputs");
    let count = data.len() / len;
    assert_eq!(data.len(), count * len);
    assert_eq!(out.len(), count * out_len);

    struct Runner<'a> {
        data: &'a [u8],
        len: usize,
        out: &'a mut [u8],
        out_len: usize,
    }

    impl BackendClosure for Runner<'_> {
        fn call_once<B: Backend>(self) {
            let par_f1600 = B::get_par_f1600();
            let mut states = ParState1600::<B>::default();
            let width = states.len();

            let mut in_chunks = self.data.chunks_exact(width * self.len);
            let mut out_chunks = self.out.chunks_exact_mut(width * self.out_len);

            for (in_group, out_group) in in_chunks.by_ref().zip(out_chunks.by_ref()) {
                for (lane, state) in states.iter_mut().enumerate() {
                    *state = [0u64; 25];
                    xor_padded_tail(
                        state,
                        &in_group[lane * self.len..(lane + 1) * self.len],
                        SHAKE_PAD,
                    );
                }
                let mut written = 0;
                while written < self.out_len {
                    par_f1600(&mut states);
                    let take = (self.out_len - written).min(RATE);
                    for (lane, state) in states.iter().enumerate() {
                        let base = lane * self.out_len + written;
                        read_bytes(state, &mut out_group[base..base + take]);
                    }
                    written += take;
                }
            }

            for state in states.iter_mut() {
                state.zeroize();
            }

            for (inp, dst) in in_chunks
                .remainder()
                .chunks_exact(self.len)
                .zip(out_chunks.into_remainder().chunks_exact_mut(self.out_len))
            {
                shake256(&[inp], dst);
            }
        }
    }

    Keccak::new().with_backend(Runner {
        data,
        len,
        out,
        out_len,
    });
}

// ---------------------------------------------------------------------------
// leanXMSS domain separation, FIPS 205 addresses, and tweakable hash `Th`
// ---------------------------------------------------------------------------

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

/// Permutations Keccak-256 spends on `Th` of a `payload`-byte `x`.
pub const fn blocks(payload: usize) -> usize {
    permutations(PREFIX_LEN + payload)
}

/// Tweakable hash `Th(P, A, x) = Truncate_n(Keccak256(P | A | x))`.
pub fn th(pp: &PublicParam, a: &Adrs, x: &[u8]) -> Digest {
    truncate(hash_parts(&[pp, a, x]))
}

/// Tweakable hash over `K` concatenated `N`-byte digests.
pub fn th_digests<const K: usize>(pp: &PublicParam, a: &Adrs, values: &[Digest; K]) -> Digest {
    th(pp, a, values.as_flattened())
}

/// Batched [`th`] over many equal-sized inputs (`K` blocks of `L` bytes each), wiping all
/// intermediate input/output buffers before returning.
#[cfg(feature = "std")]
pub(crate) fn th_many<const L: usize, const K: usize>(
    pp: &PublicParam,
    inputs: impl ExactSizeIterator<Item = (Adrs, [[u8; L]; K])>,
) -> Vec<Digest> {
    let input_len = PREFIX_LEN + K * L;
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
    wipe(wide.as_flattened_mut());
    out
}

/// Secret PRF key `SK.prf` used to derive the initial signature randomizer.
pub type SkPrf = [u8; 32];

/// Derives `(P, SK.prf)` from `seed` and leaf range `leaves`:
/// `P | SK.prf = SHAKE256("leanXMSS" | 0^4 | BE32(first) | BE32(last) | ADRSc(KEYS) | S)`.
pub fn key_values(seed: &SecretKey, leaves: &RangeInclusive<LeafIndex>) -> (PublicParam, SkPrf) {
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
pub(crate) fn secrets(pp: &PublicParam, seed: &SecretKey, a: &Adrs, out: &mut [Digest]) {
    shake256(&[pp, a, seed], out.as_flattened_mut());
}

/// `PRF_msg`: initial signature randomizer
/// `Truncate_n(Keccak256(SK.prf | P | FRAME | M | BE32(e)))`.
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
const _: () = assert!(32 + PUBLIC_PARAM_LEN + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE == 116);

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    #[test]
    fn batched_hash_matches_one_shot() {
        for len in [1, 32, 62, 135, 136, 137, 272, 300] {
            for count in [0, 1, 3, 4, 5, 9] {
                let data: Vec<u8> = (0..count * len).map(|i| (i * 37 + 13) as u8).collect();
                let mut got = vec![0u8; count * OUT_LEN];
                hash_many(&data, len, &mut got);
                for i in 0..count {
                    assert_eq!(
                        &got[i * OUT_LEN..(i + 1) * OUT_LEN],
                        &hash(&data[i * len..(i + 1) * len])[..],
                        "len={len} count={count} i={i}"
                    );
                }
            }
        }
    }

    #[test]
    fn batched_shake_matches_one_shot() {
        for len in [1, 32, 74, 135] {
            for out_len in [20, 40, 136, 137, 1600] {
                for count in [0, 1, 3, 4, 5, 9] {
                    let data: Vec<u8> = (0..count * len).map(|i| (i * 19 + 5) as u8).collect();
                    let mut got = vec![0u8; count * out_len];
                    shake256_many(&data, len, &mut got, out_len);
                    for i in 0..count {
                        let mut want = vec![0u8; out_len];
                        shake256(&[&data[i * len..(i + 1) * len]], &mut want);
                        assert_eq!(
                            &got[i * out_len..(i + 1) * out_len],
                            &want[..],
                            "len={len} out_len={out_len} count={count} i={i}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn wipe_zeroes() {
        let mut buf = [0xA5u8; 32];
        wipe(&mut buf);
        assert_eq!(buf, [0u8; 32]);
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
}
