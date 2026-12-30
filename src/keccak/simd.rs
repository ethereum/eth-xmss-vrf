//! RustCrypto-backed Ethereum Keccak-256 and FIPS 202 SHAKE256 primitives with parallel SIMD
//! batching (`hash_many`, `shake256_many`) and generic backend dispatch (`with_backend`,
//! `ZeroizingParState`) via runtime-detected AVX-512, AVX2, AArch64 SHA3, or scalar backends.
//!
//! In `keccak 0.2.x`, parallel widths (`ParSize1600`) are 4 lanes (`U4`) for both `Avx2Backend`
//! and `Avx512Backend`, 2 lanes (`U2`) for AArch64 SHA3, 1 lane (`U1`) for scalar, and up to 8
//! lanes (`U8`) under nightly `portable_simd`.

use core::ops::{Deref, DerefMut};

pub(crate) use ::keccak::{Backend, BackendClosure, ParState1600, State1600};
use ::keccak::Keccak;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Digest as Sha3Digest, Keccak256, Shake256};
use zeroize::{Zeroize, Zeroizing};

use super::{Hash, OUT_LEN, RATE};

/// Sponge rate in 64-bit little-endian Keccak lanes (`136 / 8 = 17`).
pub(crate) const RATE_LANES: usize = RATE / 8;

/// Domain separation byte for Ethereum's original Keccak-256 (not NIST SHA3-256's `0x06`).
pub(crate) const KECCAK_PAD: u8 = 0x01;
/// Domain separation byte for FIPS 202 SHAKE256.
pub(crate) const SHAKE_PAD: u8 = 0x1F;
/// Closing padding bit of both Keccak-256 and SHAKE256.
pub(crate) const PAD_LAST: u8 = 0x80;
/// `PAD_LAST` placed in byte 135 (high byte of lane 16).
pub(crate) const PAD_LAST_LANE: u64 = (PAD_LAST as u64) << 56;

/// Upper bound on active parallel lanes for fixed-size stack scratch arrays in fused kernels.
/// Covers all `keccak 0.2.x` backends (`U1` scalar, `U2` AArch64 SHA3, `U4` AVX2/AVX-512, up to
/// `U8` nightly `portable_simd`); fused kernels clamp their active batch width to
/// `width.min(MAX_PAR_WIDTH)` so wider future backends remain safe without heap allocations.
pub(crate) const MAX_PAR_WIDTH: usize = 8;

/// RAII wrapper around `ParState1600<B>` that wipes every Keccak state on drop (including panic
/// unwinds), best effort.
pub(crate) struct ZeroizingParState<B: Backend>(ParState1600<B>);

impl<B: Backend> ZeroizingParState<B> {
    #[inline]
    pub(crate) fn new() -> Self {
        Self(ParState1600::<B>::default())
    }
}

impl<B: Backend> Deref for ZeroizingParState<B> {
    type Target = ParState1600<B>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<B: Backend> DerefMut for ZeroizingParState<B> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<B: Backend> Drop for ZeroizingParState<B> {
    fn drop(&mut self) {
        wipe(&mut self.0);
    }
}

/// Executes `op` on the runtime-selected RustCrypto Keccak backend (`AVX-512`, `AVX2`,
/// `AArch64 SHA3`, or scalar), monomorphized per backend.
#[inline]
pub(crate) fn with_backend<C: BackendClosure>(op: C) {
    Keccak::new().with_backend(op);
}

/// Dispatches generic parallel Keccak-f\[1600\] operations to the runtime-selected backend.
enum ParOp<'a> {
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
}

impl BackendClosure for ParOp<'_> {
    fn call_once<B: Backend>(self) {
        match self {
            Self::Hash { data, len, out } => hash_many_with::<B>(data, len, out),
            Self::Shake {
                data,
                len,
                out,
                out_len,
            } => shake256_many_with::<B>(data, len, out, out_len),
        }
    }
}

/// Zeroes `items`, best effort, using `zeroize`.
pub(crate) fn wipe<T: Zeroize>(items: &mut [T]) {
    for item in items {
        item.zeroize();
    }
}

/// Keccak-256 of `data`.
pub(crate) fn hash(data: &[u8]) -> Hash {
    Keccak256::digest(data).into()
}

/// Keccak-256 of `parts` concatenated. With `sha3`'s `zeroize` feature, the internal sponge state
/// is wiped on drop, best effort.
pub(crate) fn hash_parts(parts: &[&[u8]]) -> Hash {
    let mut hasher = Keccak256::new();
    for part in parts {
        Sha3Digest::update(&mut hasher, part);
    }
    hasher.finalize().into()
}

/// FIPS 202 SHAKE256 of `parts` concatenated, squeezed into `out`.
/// With `sha3`'s `zeroize` feature, the internal sponge state is wiped on drop, best effort.
pub(crate) fn shake256(parts: &[&[u8]], out: &mut [u8]) {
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
    let mut block = Zeroizing::new([0u8; RATE]);
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] ^= pad_first;
    block[RATE - 1] ^= PAD_LAST;
    xor_full_block(state, &*block);
}

/// Copies the first `dst.len()` little-endian bytes out of `state`.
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
pub(crate) fn hash_many(data: &[u8], len: usize, out: &mut [u8]) {
    assert!(len > 0, "hash_many requires non-zero input length");
    let count = data.len() / len;
    assert_eq!(data.len(), count * len);
    assert_eq!(out.len(), count * OUT_LEN);
    with_backend(ParOp::Hash { data, len, out });
}

fn hash_many_with<B: Backend>(data: &[u8], len: usize, out: &mut [u8]) {
    let par_f1600 = B::get_par_f1600();
    let mut states = ZeroizingParState::<B>::new();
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

    drop(states);

    for k in i..count {
        let digest = hash(&data[k * len..(k + 1) * len]);
        out[k * OUT_LEN..(k + 1) * OUT_LEN].copy_from_slice(&digest);
    }
}

/// Batched FIPS 202 SHAKE256 of `n = data.len() / len` equal-length one-block inputs
/// (`0 < len < RATE`), squeezing `out_len` bytes per input into `out` and wiping intermediate
/// sponge states on drop, best effort.
pub(crate) fn shake256_many(data: &[u8], len: usize, out: &mut [u8], out_len: usize) {
    assert!(len > 0 && len < RATE, "shake256_many expects one-block inputs");
    let count = data.len() / len;
    assert_eq!(data.len(), count * len);
    assert_eq!(out.len(), count * out_len);
    with_backend(ParOp::Shake {
        data,
        len,
        out,
        out_len,
    });
}

fn shake256_many_with<B: Backend>(data: &[u8], len: usize, out: &mut [u8], out_len: usize) {
    let par_f1600 = B::get_par_f1600();
    let mut states = ZeroizingParState::<B>::new();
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

    drop(states);

    for k in i..count {
        shake256(
            &[&data[k * len..(k + 1) * len]],
            &mut out[k * out_len..(k + 1) * out_len],
        );
    }
}

/// Pure-Rust width-1 scalar `Backend` for explicit scalar-vs-SIMD backend parity tests.
#[cfg(test)]
pub(crate) struct ScalarBackend;

#[cfg(test)]
impl Backend for ScalarBackend {
    type ParSize1600 = sha3::digest::consts::U1;

    fn get_p1600<const ROUNDS: usize>() -> ::keccak::Fn1600 {
        assert_eq!(ROUNDS, 24, "ScalarBackend only implements full 24-round Keccak-f[1600]");
        super::scalar::keccak_f_test
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batched_hash_matches_one_shot_and_scalar_backend() {
        for len in [1, 32, 62, 135, 136, 137, 272, 300] {
            for count in [0, 1, 3, 4, 5, 9] {
                let data: Vec<u8> = (0..count * len).map(|i| (i * 37 + 13) as u8).collect();
                let mut got_simd = vec![0u8; count * OUT_LEN];
                let mut got_scalar = vec![0u8; count * OUT_LEN];
                hash_many(&data, len, &mut got_simd);
                hash_many_with::<ScalarBackend>(&data, len, &mut got_scalar);
                assert_eq!(got_simd, got_scalar, "len={len} count={count}");
                for i in 0..count {
                    assert_eq!(
                        &got_simd[i * OUT_LEN..(i + 1) * OUT_LEN],
                        &hash(&data[i * len..(i + 1) * len])[..],
                        "len={len} count={count} i={i}"
                    );
                }
            }
        }
    }

    #[test]
    fn batched_shake_matches_one_shot_and_scalar_backend() {
        for len in [1, 32, 74, 135] {
            for out_len in [20, 40, 136, 137, 1600] {
                for count in [0, 1, 3, 4, 5, 9] {
                    let data: Vec<u8> = (0..count * len).map(|i| (i * 19 + 5) as u8).collect();
                    let mut got_simd = vec![0u8; count * out_len];
                    let mut got_scalar = vec![0u8; count * out_len];
                    shake256_many(&data, len, &mut got_simd, out_len);
                    shake256_many_with::<ScalarBackend>(&data, len, &mut got_scalar, out_len);
                    assert_eq!(
                        got_simd, got_scalar,
                        "len={len} out_len={out_len} count={count}"
                    );
                    for i in 0..count {
                        let mut want = vec![0u8; out_len];
                        shake256(&[&data[i * len..(i + 1) * len]], &mut want);
                        assert_eq!(
                            &got_simd[i * out_len..(i + 1) * out_len],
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
}
