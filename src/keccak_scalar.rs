//! Minimal `no_std`, zero-dependency scalar Keccak-256 (`0x01`) and FIPS 202 SHAKE256 (`0x1F`)
//! over a 136-byte sponge rate, used by `no_std` verification (`--no-default-features`) and
//! compiled directly to scalar assembly by `formal/scripts/gen-asm.sh`.
//!
//! `keccak_f`, `Hasher::update`, `Hasher::finalize`, and `hash` are marked `#[inline(never)]` so
//! emitted assembly keeps clean, modular function boundaries for Kraken verification.

#![forbid(unsafe_code)]

/// Sponge rate in bytes for Keccak-256 and SHAKE256: `(1600 - 2 * 256) / 8`.
const RATE: usize = 136;
/// Output digest length in bytes for Keccak-256.
const OUT_LEN: usize = 32;

const RC: [u64; 24] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808A, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808B, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008A, 0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000A,
    0x0000_0000_8000_808B, 0x8000_0000_0000_008B, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800A, 0x8000_0000_8000_000A,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

/// Keccak-f\[1600\] permutation over 25 little-endian 64-bit lanes.
#[inline(never)]
pub(crate) fn keccak_f(a: &mut [u64; 25]) {
    for &rc in &RC {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                a[x + 5 * y] ^= d;
            }
        }
        let mut last = a[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = a[j];
            a[j] = last.rotate_left(RHO[i]);
            last = tmp;
        }
        for y in 0..5 {
            let base = 5 * y;
            let t = [a[base], a[base + 1], a[base + 2], a[base + 3], a[base + 4]];
            for x in 0..5 {
                a[base + x] = t[x] ^ ((!t[(x + 1) % 5]) & t[(x + 2) % 5]);
            }
        }
        a[0] ^= rc;
    }
}

/// Incremental Keccak-256 / SHAKE256 sponge state.
pub(crate) struct Hasher {
    state: [u64; 25],
    buf: [u8; RATE],
    pos: usize,
}

impl Hasher {
    /// Creates a fresh zeroed sponge state.
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            state: [0u64; 25],
            buf: [0u8; RATE],
            pos: 0,
        }
    }

    #[inline]
    fn xor_block(&mut self) {
        for l in 0..17 {
            let off = l * 8;
            self.state[l] ^= u64::from_le_bytes([
                self.buf[off],
                self.buf[off + 1],
                self.buf[off + 2],
                self.buf[off + 3],
                self.buf[off + 4],
                self.buf[off + 5],
                self.buf[off + 6],
                self.buf[off + 7],
            ]);
        }
    }

    /// Absorbs `data` into the sponge, permuting whenever a 136-byte block fills.
    #[inline(never)]
    pub(crate) fn update(&mut self, data: &[u8]) {
        if self.pos >= RATE {
            return;
        }
        let mut i = 0;
        while i < data.len() {
            let avail = RATE - self.pos;
            let rem = data.len() - i;
            let take = if avail < rem { avail } else { rem };
            if let (Some(dst), Some(src)) = (
                self.buf.get_mut(self.pos..self.pos + take),
                data.get(i..i + take),
            ) {
                dst.copy_from_slice(src);
            }
            self.pos += take;
            i += take;
            if self.pos >= RATE {
                self.xor_block();
                keccak_f(&mut self.state);
                self.pos = 0;
            }
        }
    }

    /// Applies Ethereum Keccak-256 padding (`0x01 .. 0x80`), permutes, and squeezes 32 bytes.
    #[inline(never)]
    #[must_use]
    pub(crate) fn finalize(mut self) -> [u8; OUT_LEN] {
        let pos = if self.pos < RATE { self.pos } else { RATE - 1 };
        if let Some(tail) = self.buf.get_mut(pos..RATE) {
            for b in tail {
                *b = 0;
            }
        }
        self.buf[pos] ^= 0x01;
        self.buf[RATE - 1] ^= 0x80;
        self.xor_block();
        keccak_f(&mut self.state);
        let mut out = [0u8; OUT_LEN];
        for l in 0..4 {
            out[l * 8..(l + 1) * 8].copy_from_slice(&self.state[l].to_le_bytes());
        }
        out
    }

    /// Applies FIPS 202 SHAKE256 padding (`0x1F .. 0x80`) and squeezes into `out`.
    pub(crate) fn finalize_shake(mut self, out: &mut [u8]) {
        let pos = if self.pos < RATE { self.pos } else { RATE - 1 };
        if let Some(tail) = self.buf.get_mut(pos..RATE) {
            for b in tail {
                *b = 0;
            }
        }
        self.buf[pos] ^= 0x1F;
        self.buf[RATE - 1] ^= 0x80;
        self.xor_block();
        let mut offset = 0;
        while offset < out.len() {
            keccak_f(&mut self.state);
            let rem = out.len() - offset;
            let take = if rem < RATE { rem } else { RATE };
            let mut j = 0;
            while j < take {
                let lane = self.state[j / 8].to_le_bytes();
                let mut k = 0;
                while k < 8 && j + k < take {
                    out[offset + j + k] = lane[k];
                    k += 1;
                }
                j += 8;
            }
            offset += take;
        }
    }
}

/// Single-shot Keccak-256 hash of `data`.
#[inline(never)]
#[must_use]
pub(crate) fn hash(data: &[u8]) -> [u8; OUT_LEN] {
    let mut h = Hasher::new();
    h.update(data);
    h.finalize()
}

/// FIPS 202 SHAKE256 of `parts` concatenated, squeezed into `out`.
pub(crate) fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    let mut h = Hasher::new();
    for part in parts {
        h.update(part);
    }
    h.finalize_shake(out);
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::keccak_hash;

    #[test]
    fn scalar_keccak256_matches_std() {
        for len in [0, 1, 32, 124, 135, 136, 137, 272, 300] {
            let data: Vec<u8> = (0..len).map(|i| (i * 37 + 13) as u8).collect();
            assert_eq!(hash(&data), keccak_hash::hash(&data), "len={len}");
            let mid = len / 2;
            let mut h = Hasher::new();
            h.update(&data[..mid]);
            h.update(&data[mid..]);
            assert_eq!(
                h.finalize(),
                keccak_hash::hash_parts(&[&data[..mid], &data[mid..]]),
                "split len={len}"
            );
        }
    }

    #[test]
    fn scalar_shake256_matches_std() {
        for len in [0, 1, 56, 80, 135, 136, 200] {
            let data: Vec<u8> = (0..len).map(|i| (i * 19 + 5) as u8).collect();
            for out_len in [0, 20, 40, 136, 137, 300] {
                let mut got = vec![0u8; out_len];
                let mut want = vec![0u8; out_len];
                let mid = len / 2;
                shake256(&[&data[..mid], &data[mid..]], &mut got);
                keccak_hash::shake256(&[&data[..mid], &data[mid..]], &mut want);
                assert_eq!(got, want, "len={len} out_len={out_len}");
            }
        }
    }
}
