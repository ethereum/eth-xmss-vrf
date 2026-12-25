//! Shared Ethereum Keccak-256 and FIPS 202 SHAKE256 primitives.
//!
//! Under `std`, backed by RustCrypto (`sha3`, `keccak`, `zeroize`) with parallel SIMD batching
//! ([`hash_many`], [`shake256_many`]) via runtime-detected AVX-512, AVX2, or AArch64 SHA3
//! backends. Under `no_std` (`--no-default-features`), backed by the zero-dependency scalar
//! implementation in [`crate::keccak_scalar`].

#[cfg(feature = "std")]
use keccak::{Backend, BackendClosure, Keccak, ParState1600, State1600};
#[cfg(feature = "std")]
use sha3::digest::{ExtendableOutput, Update, XofReader};
#[cfg(feature = "std")]
use sha3::{Digest as Sha3Digest, Keccak256, Shake256};
#[cfg(feature = "std")]
use zeroize::Zeroize;

/// Full Keccak-256 digest length in bytes.
pub const OUT_LEN: usize = 32;
/// A 32-byte Keccak-256 digest.
pub type Hash = [u8; OUT_LEN];
/// Sponge rate in bytes for both Keccak-256 and SHAKE256: `(1600 - 2 * 256) / 8`.
pub const RATE: usize = 136;

#[cfg(feature = "std")]
const RATE_LANES: usize = RATE / 8;

/// Domain separation byte for Ethereum's original Keccak-256 (not NIST SHA3-256's `0x06`).
#[cfg(feature = "std")]
const KECCAK_PAD: u8 = 0x01;
/// Domain separation byte for FIPS 202 SHAKE256.
#[cfg(feature = "std")]
const SHAKE_PAD: u8 = 0x1F;
/// Closing padding bit of both Keccak-256 and SHAKE256.
#[cfg(feature = "std")]
const PAD_LAST: u8 = 0x80;

/// Dispatches parallel Keccak-f\[1600\] operations to the runtime-selected RustCrypto backend
/// (`AVX-512`, `AVX2`, `AArch64 SHA3`, or scalar), monomorphized per backend.
#[cfg(feature = "std")]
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
}

#[cfg(feature = "std")]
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
        }
    }
}

/// Number of Keccak-f\[1600\] states processed in parallel by the active RustCrypto backend.
#[cfg(feature = "std")]
pub fn lanes() -> usize {
    let mut width = 1;
    Keccak::new().with_backend(ParOp::Width(&mut width));
    width
}

/// Zeroes `items`, best effort, using `zeroize`.
#[cfg(feature = "std")]
pub fn wipe<T: Zeroize>(items: &mut [T]) {
    for item in items {
        item.zeroize();
    }
}

/// Keccak-256 of `data`.
pub fn hash(data: &[u8]) -> Hash {
    #[cfg(feature = "std")]
    {
        Keccak256::digest(data).into()
    }
    #[cfg(not(feature = "std"))]
    {
        crate::keccak_scalar::hash(data)
    }
}

/// Keccak-256 of `parts` concatenated. With `std` (`sha3`'s `zeroize` feature), the internal
/// sponge state is wiped on drop.
pub fn hash_parts(parts: &[&[u8]]) -> Hash {
    #[cfg(feature = "std")]
    {
        let mut hasher = Keccak256::new();
        for part in parts {
            Sha3Digest::update(&mut hasher, part);
        }
        hasher.finalize().into()
    }
    #[cfg(not(feature = "std"))]
    {
        let mut hasher = crate::keccak_scalar::Hasher::new();
        for part in parts {
            hasher.update(part);
        }
        hasher.finalize()
    }
}

/// FIPS 202 SHAKE256 of `parts` concatenated, squeezed into `out`.
/// With `std` (`sha3`'s `zeroize` feature), the internal sponge state is wiped on drop.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    #[cfg(feature = "std")]
    {
        let mut hasher = Shake256::default();
        for part in parts {
            Update::update(&mut hasher, part);
        }
        hasher.finalize_xof().read(out);
    }
    #[cfg(not(feature = "std"))]
    {
        crate::keccak_scalar::shake256(parts, out);
    }
}

#[cfg(feature = "std")]
#[inline]
fn xor_full_block(state: &mut State1600, block: &[u8]) {
    for (lane, &chunk) in state[..RATE_LANES].iter_mut().zip(block.as_chunks::<8>().0) {
        *lane ^= u64::from_le_bytes(chunk);
    }
}

#[cfg(feature = "std")]
#[inline]
fn xor_padded_tail(state: &mut State1600, tail: &[u8], pad_first: u8) {
    let mut block = [0u8; RATE];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] ^= pad_first;
    block[RATE - 1] ^= PAD_LAST;
    xor_full_block(state, &block);
    block.zeroize();
}

#[cfg(feature = "std")]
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
#[cfg(feature = "std")]
pub fn hash_many(data: &[u8], len: usize, out: &mut [u8]) {
    assert!(len > 0, "hash_many requires non-zero input length");
    let count = data.len() / len;
    assert_eq!(data.len(), count * len);
    assert_eq!(out.len(), count * OUT_LEN);
    Keccak::new().with_backend(ParOp::Hash { data, len, out });
}

#[cfg(feature = "std")]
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
#[cfg(feature = "std")]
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

#[cfg(feature = "std")]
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
}
