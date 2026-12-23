//! Ethereum's Keccak-256 and FIPS 202 SHAKE256 backed by RustCrypto (`sha3` and `keccak`),
//! plus FIPS 205 compressed addresses and tweakable hashing for leanXMSS.
//!
//! Batched hashing ([`hash_many`] and [`shake256_many`]) uses RustCrypto's `keccak` crate
//! (`parallel` feature) to permute multiple independent Keccak-f\[1600\] states at once via
//! runtime-detected AVX-512, AVX2, or AArch64 SHA3 backends, falling back to scalar elsewhere.

#![allow(dead_code)]

use core::cell::Cell;

use keccak::{Backend, BackendClosure, Keccak, ParState1600, State1600};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Digest, Keccak256, Shake256};
use zeroize::Zeroize;

/// Digest length in bytes. Keccak-256 throughout.
pub const OUT_LEN: usize = 32;
/// A 32-byte Keccak-256 digest.
pub type Hash = [u8; OUT_LEN];
/// Keccak-256 / SHAKE256 sponge rate in bytes: `(1600 - 2 * 256) / 8`.
pub const RATE: usize = 136;
const RATE_LANES: usize = RATE / 8;

/// Keccak-256 domain separation / padding byte (original Keccak, not NIST SHA3's `0x06`).
const KECCAK_PAD: u8 = 0x01;
/// SHAKE256 domain separation / padding byte (FIPS 202).
const SHAKE_PAD: u8 = 0x1F;
/// Closing padding bit of both Keccak-256 and SHAKE256.
const PAD_LAST: u8 = 0x80;

/// Keccak-256 permutations a `len`-byte input takes.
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

/// Keccak-256 of `parts` concatenated. With `sha3`'s `zeroize` feature enabled, the internal
/// sponge state is wiped on drop.
pub fn hash_secret(parts: &[&[u8]]) -> Hash {
    let mut hasher = Keccak256::new();
    for part in parts {
        Digest::update(&mut hasher, part);
    }
    hasher.finalize().into()
}

/// FIPS 202 SHAKE256 of `parts` concatenated, squeezed into `out`.
/// With `sha3`'s `zeroize` feature enabled, the internal sponge state is wiped on drop.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut hasher = Shake256::default();
    for part in parts {
        Update::update(&mut hasher, part);
    }
    hasher.finalize_xof().read(out);
}

/// Absorbs `block` (`RATE` bytes) into `state` by little-endian XOR.
#[inline]
fn xor_full_block(state: &mut State1600, block: &[u8]) {
    for (lane, &chunk) in state[..RATE_LANES].iter_mut().zip(block.as_chunks::<8>().0) {
        *lane ^= u64::from_le_bytes(chunk);
    }
}

/// Absorbs the final partial block (`tail.len() < RATE`) with domain separator `pad_first` and
/// closing bit `0x80` into `state`.
#[inline]
fn xor_padded_tail(state: &mut State1600, tail: &[u8], pad_first: u8) {
    let mut block = [0u8; RATE];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] ^= pad_first;
    block[RATE - 1] ^= PAD_LAST;
    xor_full_block(state, &block);
    block.zeroize();
}

/// Extracts `dst.len() <= RATE` squeezed bytes from `state`.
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
/// `n * OUT_LEN` bytes to `out`, using RustCrypto's parallel SIMD `keccak` backend.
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
                for s in states.iter_mut() {
                    *s = [0u64; 25];
                }
                for block_idx in 0..full_blocks {
                    let off = block_idx * RATE;
                    for (lane, s) in states.iter_mut().enumerate() {
                        let base = lane * self.len + off;
                        xor_full_block(s, &in_group[base..base + RATE]);
                    }
                    par_f1600(&mut states);
                }
                for (lane, s) in states.iter_mut().enumerate() {
                    let base = lane * self.len + tail_offset;
                    xor_padded_tail(s, &in_group[base..lane * self.len + self.len], KECCAK_PAD);
                }
                par_f1600(&mut states);
                for (lane, s) in states.iter().enumerate() {
                    read_bytes(s, &mut out_group[lane * OUT_LEN..(lane + 1) * OUT_LEN]);
                }
            }

            // Remainder inputs (< width) go through `sha3::Keccak256`.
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

/// Batched FIPS 202 SHAKE256 of `n = data.len() / len` equal-length inputs (each `< RATE` bytes),
/// squeezing `out_len` bytes per input into `out`, wiping all intermediate sponge states.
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
                for (lane, s) in states.iter_mut().enumerate() {
                    *s = [0u64; 25];
                    xor_padded_tail(s, &in_group[lane * self.len..(lane + 1) * self.len], SHAKE_PAD);
                }
                let mut written = 0;
                while written < self.out_len {
                    par_f1600(&mut states);
                    let take = (self.out_len - written).min(RATE);
                    for (lane, s) in states.iter().enumerate() {
                        let base = lane * self.out_len + written;
                        read_bytes(s, &mut out_group[base..base + take]);
                    }
                    written += take;
                }
            }

            // Wipe secret sponge states before returning.
            for s in states.iter_mut() {
                s.zeroize();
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

/// Byte length of a FIPS 205 compressed address.
pub const ADRS_LEN: usize = 22;
/// A FIPS 205 compressed address `ADRS^c`.
pub type Adrs = [u8; ADRS_LEN];

/// WOTS+ chain hash address type.
pub const ADRS_CHAIN: u8 = 0;
/// WOTS+ public key compression address type.
pub const ADRS_WOTS_PK: u8 = 1;
/// Merkle tree node address type.
pub const ADRS_TREE: u8 = 2;
/// WOTS+ secret key generation address type.
pub const ADRS_WOTS_PRF: u8 = 5;
/// Root seed derivation address type.
pub const ADRS_KEYS: u8 = 9;

/// FIPS 205 compressed address: 1-byte layer, 8-byte big-endian tree, 1-byte type, three 4-byte
/// big-endian words.
pub fn adrs(layer: usize, tree: u64, typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    let mut a = [0u8; ADRS_LEN];
    a[0] = layer as u8;
    a[1..9].copy_from_slice(&tree.to_be_bytes());
    a[9] = typ;
    a[10..14].copy_from_slice(&keypair.to_be_bytes());
    a[14..18].copy_from_slice(&word2.to_be_bytes());
    a[18..22].copy_from_slice(&word3.to_be_bytes());
    a
}

/// Tweakable hash `Th(P, A, x) = Truncate_N(Keccak256(P || A || x))`.
pub fn th<const N: usize>(p: &[u8; N], a: &Adrs, x: &[u8]) -> [u8; N] {
    let mut hasher = Keccak256::new();
    Digest::update(&mut hasher, p);
    Digest::update(&mut hasher, a);
    Digest::update(&mut hasher, x);
    truncate(hasher.finalize().into())
}

/// Tweakable hash over `K` concatenated `N`-byte digests.
pub fn th_digests<const N: usize, const K: usize>(
    p: &[u8; N],
    a: &Adrs,
    values: &[[u8; N]; K],
) -> [u8; N] {
    th(p, a, values.as_flattened())
}

/// FIPS 205 pure-mode context framing: `0x00 || context.len() || context`.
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

/// First `N` bytes of a 32-byte digest.
pub fn truncate<const N: usize>(output: Hash) -> [u8; N] {
    output[..N].try_into().unwrap()
}

/// Folds a Merkle authentication path from `leaf` at `index` up to the root.
pub fn path_fold<const N: usize>(
    mut current: [u8; N],
    mut index: usize,
    path: &[[u8; N]],
    mut parent: impl FnMut(usize, usize, &[[u8; N]; 2]) -> [u8; N],
) -> [u8; N] {
    for (level, &sibling) in path.iter().enumerate() {
        let children = if index & 1 == 0 {
            [current, sibling]
        } else {
            [sibling, current]
        };
        index >>= 1;
        current = parent(level + 1, index, &children);
    }
    current
}

#[cfg(test)]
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
    fn path_fold_ends_at_node_zero() {
        let path = [0usize.to_le_bytes(); usize::BITS as usize];
        let top = path_fold(usize::MAX.to_le_bytes(), usize::MAX, &path, |_, j, _| {
            j.to_le_bytes()
        });
        assert_eq!(usize::from_le_bytes(top), 0);
    }
}
