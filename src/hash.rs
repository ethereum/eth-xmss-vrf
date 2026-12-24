//! Hashing and domain separation for leanXMSS:
//! - Ethereum Keccak-256 and FIPS 202 SHAKE256 backed by RustCrypto (`sha3`, `keccak`, `zeroize`),
//!   with parallel SIMD batching ([`hash_many`], [`shake256_many`]) via runtime-detected AVX-512,
//!   AVX2, or AArch64 SHA3 backends.
//! - FIPS 205 compressed addresses ([`adrs`], layer 0, tree 0), tweakable hash
//!   `Th(P, A, x) = Truncate_n(Keccak256(P | A | x))` ([`th`], [`th_many`]), key derivation
//!   ([`key_values`], [`secrets`]), and `PRF_msg` ([`first_randomizer`]).

use core::ops::RangeInclusive;

use keccak::{Backend, BackendClosure, Keccak, ParState1600, State1600};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Digest as Sha3Digest, Keccak256, Shake256};
use zeroize::Zeroize;

use crate::wots::FRAME;
use crate::{LEAF_INDEX_SIZE, LeafIndex, MESSAGE_LEN, Message, Randomizer, SEED_TAG, Seed};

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

/// Dispatches parallel Keccak-f\[1600\] operations to the runtime-selected RustCrypto backend
/// (`AVX-512`, `AVX2`, `AArch64 SHA3`, or scalar), monomorphized per backend.
enum ParOp<'a> {
    Width(&'a mut usize),
    Hash {
        data: &'a [u8],
        len: usize,
        out: &'a mut [u8],
    },
    Shake {
        data: &'a [u8],
        len: usize,
        out: &'a mut [u8],
        out_len: usize,
    },
    #[cfg(feature = "std")]
    WotsLeaves {
        pp: &'a PublicParam,
        seed: &'a Seed,
        first: LeafIndex,
        out: &'a mut [Digest],
    },
}

impl BackendClosure for ParOp<'_> {
    fn call_once<B: Backend>(self) {
        match self {
            Self::Width(w) => *w = ParState1600::<B>::default().len(),
            Self::Hash { data, len, out } => hash_many_with::<B>(data, len, out),
            Self::Shake {
                data,
                len,
                out,
                out_len,
            } => shake256_many_with::<B>(data, len, out, out_len),
            #[cfg(feature = "std")]
            Self::WotsLeaves {
                pp,
                seed,
                first,
                out,
            } => wots_leaves_with::<B>(pp, seed, first, out),
        }
    }
}

/// Number of Keccak-f\[1600\] states processed in parallel by the active RustCrypto backend.
pub fn lanes() -> usize {
    let mut width = 1;
    Keccak::new().with_backend(ParOp::Width(&mut width));
    width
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
    Keccak::new().with_backend(ParOp::Hash { data, len, out });
}

fn hash_many_with<B: Backend>(data: &[u8], len: usize, out: &mut [u8]) {
    let par_f1600 = B::get_par_f1600();
    let mut states = ParState1600::<B>::default();
    let width = states.len();
    let count = data.len() / len;
    let full_blocks = len / RATE;
    let tail_offset = full_blocks * RATE;

    let mut i = 0;
    while i + width <= count {
        states.fill([0u64; 25]);
        for block in 0..full_blocks {
            let off = block * RATE;
            for lane in 0..width {
                let start = (i + lane) * len + off;
                xor_full_block(&mut states[lane], &data[start..start + RATE]);
            }
            par_f1600(&mut states);
        }
        for lane in 0..width {
            let start = (i + lane) * len;
            xor_padded_tail(
                &mut states[lane],
                &data[start + tail_offset..start + len],
                KECCAK_PAD,
            );
        }
        par_f1600(&mut states);
        for lane in 0..width {
            let dst = (i + lane) * OUT_LEN;
            read_bytes(&states[lane], &mut out[dst..dst + OUT_LEN]);
        }
        i += width;
    }

    wipe(&mut states);

    for k in i..count {
        let digest = hash(&data[k * len..(k + 1) * len]);
        out[k * OUT_LEN..(k + 1) * OUT_LEN].copy_from_slice(&digest);
    }
}

/// Batched FIPS 202 SHAKE256 of `n = data.len() / len` equal-length one-block inputs
/// (`0 < len < RATE`), squeezing `out_len` bytes per input into `out` and wiping all intermediate
/// sponge states.
pub fn shake256_many(data: &[u8], len: usize, out: &mut [u8], out_len: usize) {
    assert!(len > 0 && len < RATE, "shake256_many expects one-block inputs");
    let count = data.len() / len;
    assert_eq!(data.len(), count * len);
    assert_eq!(out.len(), count * out_len);
    Keccak::new().with_backend(ParOp::Shake {
        data,
        len,
        out,
        out_len,
    });
}

fn shake256_many_with<B: Backend>(data: &[u8], len: usize, out: &mut [u8], out_len: usize) {
    let par_f1600 = B::get_par_f1600();
    let mut states = ParState1600::<B>::default();
    let width = states.len();
    let count = data.len() / len;

    let mut i = 0;
    while i + width <= count {
        states.fill([0u64; 25]);
        for lane in 0..width {
            let start = (i + lane) * len;
            xor_padded_tail(&mut states[lane], &data[start..start + len], SHAKE_PAD);
        }
        let mut written = 0;
        while written < out_len {
            par_f1600(&mut states);
            let take = (out_len - written).min(RATE);
            for lane in 0..width {
                let dst = (i + lane) * out_len + written;
                read_bytes(&states[lane], &mut out[dst..dst + take]);
            }
            written += take;
        }
        i += width;
    }

    wipe(&mut states);

    for k in i..count {
        shake256(
            &[&data[k * len..(k + 1) * len]],
            &mut out[k * out_len..(k + 1) * out_len],
        );
    }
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

/// Computes `out.len()` consecutive WOTS+C Merkle leaves starting at `first`, fusing secret
/// derivation, all 3 chain steps, and WOTS public-key compression in L1 cache with zero per-step
/// allocations.
#[cfg(feature = "std")]
pub(crate) fn wots_leaves_fused(
    pp: &PublicParam,
    seed: &Seed,
    first: LeafIndex,
    out: &mut [Digest],
) {
    Keccak::new().with_backend(ParOp::WotsLeaves {
        pp,
        seed,
        first,
        out,
    });
}

#[cfg(feature = "std")]
fn wots_leaves_with<B: Backend>(
    pp: &PublicParam,
    seed: &Seed,
    first: LeafIndex,
    out: &mut [Digest],
) {
    use crate::{CHAIN_LEN, SEED_LEN, V};
    const WOTS_BYTES: usize = V * N;
    const PK_INPUT_LEN: usize = PREFIX_LEN + WOTS_BYTES;

    let par_f1600 = B::get_par_f1600();
    let mut states = ParState1600::<B>::default();
    let width = states.len();

    // Pre-unpack the 20-byte public parameter `P` into the first 3 little-endian Keccak lanes.
    let p0 = u64::from_le_bytes(pp[0..8].try_into().unwrap());
    let p1 = u64::from_le_bytes(pp[8..16].try_into().unwrap());
    let p2 = u64::from_le_bytes([pp[16], pp[17], pp[18], pp[19], 0, 0, 0, 0]);

    // L1-resident scratch buffers reused across all `width`-leaf chunks (`width * 1,642` bytes).
    let mut pk_bufs = vec![[0u8; PK_INPUT_LEN]; width];
    let mut lane3_chain = vec![0u64; width];
    let mut lane4_base = vec![0u64; width];
    let mut d0 = vec![0u64; width];
    let mut d1 = vec![0u64; width];
    let mut d2 = vec![0u64; width];

    let mut prf_in = [0u8; PREFIX_LEN + SEED_LEN];
    prf_in[..PUBLIC_PARAM_LEN].copy_from_slice(pp);
    prf_in[PREFIX_LEN..].copy_from_slice(seed);

    let mut base = 0;
    while base < out.len() {
        let batch = (out.len() - base).min(width);

        // 1. Batched SHAKE256 secret derivation directly into `pk_bufs[lane][PREFIX_LEN..]`.
        states.fill([0u64; 25]);
        for lane in 0..batch {
            let e = first + (base + lane) as u32;
            let e_be = e.to_be_bytes();
            // Bytes 24..40 of the chain input: 0^5 | ADRS_CHAIN(0) | BE32(e) | BE32(i) | 0^2.
            lane3_chain[lane] = (u64::from(e_be[0]) << 48) | (u64::from(e_be[1]) << 56);
            lane4_base[lane] = u64::from(e_be[2]) | (u64::from(e_be[3]) << 8);

            prf_in[PUBLIC_PARAM_LEN..PREFIX_LEN].copy_from_slice(&adrs(ADRS_WOTS_PRF, e, 0, 0));
            xor_padded_tail(&mut states[lane], &prf_in, SHAKE_PAD);

            pk_bufs[lane][..PUBLIC_PARAM_LEN].copy_from_slice(pp);
            pk_bufs[lane][PUBLIC_PARAM_LEN..PREFIX_LEN]
                .copy_from_slice(&adrs(ADRS_WOTS_PK, e, 0, 0));
        }
        let mut written = 0;
        while written < WOTS_BYTES {
            par_f1600(&mut states);
            let take = (WOTS_BYTES - written).min(RATE);
            for lane in 0..batch {
                let dst = PREFIX_LEN + written;
                read_bytes(&states[lane], &mut pk_bufs[lane][dst..dst + take]);
            }
            written += take;
        }

        // 2. Fused 3-step WOTS chains directly in Keccak lanes (zero byte copies between steps).
        //    62-byte chain input layout in 8-byte little-endian lanes:
        //      lanes 0..2: P[0..20] | 0^4
        //      lane  3:    0^5 | ADRS_CHAIN(0) | e[0..2]
        //      lane  4:    e[2..4] | 0^3 | i(u8) | 0^2
        //      lanes 5..7: 0 | step(u8) | digest[0..20] | KECCAK_PAD(0x01) | 0
        //      lane  16:   0^7 | PAD_LAST(0x80)
        for i in 0..V {
            let off = PREFIX_LEN + i * N;
            let i_word = (i as u64) << 40;
            for lane in 0..batch {
                let s = &pk_bufs[lane][off..off + N];
                d0[lane] = u64::from_le_bytes(s[0..8].try_into().unwrap());
                d1[lane] = u64::from_le_bytes(s[8..16].try_into().unwrap());
                d2[lane] = u64::from(u32::from_le_bytes(s[16..20].try_into().unwrap()));
            }
            for step in 0..CHAIN_LEN - 1 {
                let step_word = (step as u64) << 8;
                for lane in 0..batch {
                    let st = &mut states[lane];
                    *st = [0u64; 25];
                    st[0] = p0;
                    st[1] = p1;
                    st[2] = p2;
                    st[3] = lane3_chain[lane];
                    st[4] = lane4_base[lane] | i_word;
                    st[5] = step_word | (d0[lane] << 16);
                    st[6] = (d0[lane] >> 48) | (d1[lane] << 16);
                    st[7] = (d1[lane] >> 48) | (d2[lane] << 16) | (u64::from(KECCAK_PAD) << 48);
                    st[16] = u64::from(PAD_LAST) << 56;
                }
                par_f1600(&mut states);
                for lane in 0..batch {
                    d0[lane] = states[lane][0];
                    d1[lane] = states[lane][1];
                    d2[lane] = states[lane][2] & 0xffff_ffff;
                }
            }
            for lane in 0..batch {
                let s = &mut pk_bufs[lane][off..off + N];
                s[0..8].copy_from_slice(&d0[lane].to_le_bytes());
                s[8..16].copy_from_slice(&d1[lane].to_le_bytes());
                s[16..20].copy_from_slice(&(d2[lane] as u32).to_le_bytes());
            }
        }

        // 3. Batched `wots_pk` directly from `pk_bufs[lane]` (1,642 bytes).
        states.fill([0u64; 25]);
        let full_blocks = PK_INPUT_LEN / RATE;
        for block in 0..full_blocks {
            let off = block * RATE;
            for lane in 0..batch {
                xor_full_block(&mut states[lane], &pk_bufs[lane][off..off + RATE]);
            }
            par_f1600(&mut states);
        }
        let tail_offset = full_blocks * RATE;
        for lane in 0..batch {
            xor_padded_tail(&mut states[lane], &pk_bufs[lane][tail_offset..], KECCAK_PAD);
        }
        par_f1600(&mut states);
        for lane in 0..batch {
            read_bytes(&states[lane], &mut out[base + lane]);
        }

        base += batch;
    }

    wipe(&mut prf_in);
    wipe(&mut states);
    wipe(&mut d0);
    wipe(&mut d1);
    wipe(&mut d2);
    for buf in &mut pk_bufs {
        wipe(buf);
    }
}

/// Secret PRF key `SK.prf` used to derive the initial signature randomizer.
pub type SkPrf = [u8; 32];

/// Derives `(P, SK.prf)` from `seed` and leaf range `leaves`:
/// `P | SK.prf = SHAKE256("leanXMSS" | 0^4 | BE32(first) | BE32(last) | ADRSc(KEYS) | S)`.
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
const _: () = assert!(SEED_TAG.len() + 4 == 12 && PUBLIC_PARAM_LEN == 20);

/// Derives secret digests via one SHAKE256 call on `P | A | S`.
pub(crate) fn secrets(pp: &PublicParam, seed: &Seed, a: &Adrs, out: &mut [Digest]) {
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
