//! Safe L1-fused Keccak-256 / SHAKE256 SIMD kernels for leanXMSS key generation (requires `std`).
//!
//! All kernels execute through `crate::keccak::simd::with_backend` on RustCrypto's runtime-selected
//! `keccak::Backend` (4-wide `U4` on x86-64 AVX2/AVX-512, 2-wide `U2` on AArch64 SHA3, or 1-wide
//! `U1` scalar) with zero `unsafe` code and zero inner-loop heap allocations. All secret and
//! PRF-derived sponge states are wrapped in [`ZeroizingParState`] / [`Zeroizing`] for best-effort
//! wiping on drop (including panic unwinds).

use zeroize::Zeroizing;

use super::primitives::{ADRS_CHAIN, ADRS_WOTS_PRF};
use super::{
    ADRS_LEN, CHAIN_LEN, Digest, LeafIndex, N, PREFIX_LEN, PUBLIC_PARAM_LEN, PublicParam, SEED_LEN,
    Seed, V,
};
use crate::keccak::RATE;
use crate::keccak::simd::{
    Backend, BackendClosure, KECCAK_PAD, MAX_PAR_WIDTH, PAD_LAST_LANE, ParState1600, RATE_LANES,
    SHAKE_PAD, State1600, ZeroizingParState, with_backend,
};

// Compile-time layout invariants backing direct Keccak lane packing:
// - `P` occupies bytes 0..20 (lanes 0, 1, and low 4 bytes of lane 2).
// - `ADRS^c` (layer=0, tree=0) occupies bytes 20..42:
//     * bytes 20..29 are zero (high 4 bytes of lane 2, low 5 bytes of lane 3),
//     * byte 29 (`typ`) is byte 5 of lane 3 (shift 40),
//     * bytes 30..34 (`keypair`, BE32) split across lane 3 bytes 6..8 and lane 4 bytes 0..2,
//     * bytes 34..38 (`word2`, BE32) occupy lane 4 bytes 2..6 (shifts 16..40),
//     * bytes 38..42 (`word3`, BE32) split across lane 4 bytes 6..8 and lane 5 bytes 0..2.
// - Payload begins at byte 42 = 5*8 + 2 (shift 16 in lane 5).
const _: () = assert!(N == 20 && PUBLIC_PARAM_LEN == 20 && SEED_LEN == 32);
const _: () = assert!(ADRS_LEN == 22 && PREFIX_LEN == 42 && RATE == 136 && RATE_LANES == 17);
const _: () = assert!(V == 80 && CHAIN_LEN == 4);
const _: () = assert!(ADRS_CHAIN == 0 && ADRS_WOTS_PK == 1 && ADRS_TREE == 2 && ADRS_WOTS_PRF == 5);
const _: () = assert!(PREFIX_LEN + N == 62 && PREFIX_LEN + 2 * N == 82 && PREFIX_LEN + SEED_LEN == 74);
const _: () = assert!((PREFIX_LEN + V * N) % RATE == 10);

/// FIPS 205 address type for WOTS+ public key compression (matches `primitives::ADRS_WOTS_PK`).
const ADRS_WOTS_PK: u8 = 1;
/// FIPS 205 address type for Merkle tree internal nodes (matches `primitives::ADRS_TREE`).
const ADRS_TREE: u8 = 2;

const ADRS_WOTS_PK_LANE3: u64 = (ADRS_WOTS_PK as u64) << 40;
const ADRS_TREE_LANE3: u64 = (ADRS_TREE as u64) << 40;
const ADRS_WOTS_PRF_LANE3: u64 = (ADRS_WOTS_PRF as u64) << 40;

#[inline]
fn unpack_pp(pp: &PublicParam) -> (u64, u64, u64) {
    let p0 = u64::from_le_bytes(pp[0..8].try_into().unwrap());
    let p1 = u64::from_le_bytes(pp[8..16].try_into().unwrap());
    let p2 = u64::from_le_bytes([pp[16], pp[17], pp[18], pp[19], 0, 0, 0, 0]);
    (p0, p1, p2)
}

#[inline]
fn unpack_seed(seed: &Seed) -> Zeroizing<[u64; 4]> {
    Zeroizing::new([
        u64::from_le_bytes(seed[0..8].try_into().unwrap()),
        u64::from_le_bytes(seed[8..16].try_into().unwrap()),
        u64::from_le_bytes(seed[16..24].try_into().unwrap()),
        u64::from_le_bytes(seed[24..32].try_into().unwrap()),
    ])
}

#[inline]
fn write_digest20(state: &State1600, dst: &mut Digest) {
    dst[0..8].copy_from_slice(&state[0].to_le_bytes());
    dst[8..16].copy_from_slice(&state[1].to_le_bytes());
    dst[16..20].copy_from_slice(&(state[2] as u32).to_le_bytes());
}

#[inline]
fn read_digest20(src: &Digest) -> (u64, u64, u64) {
    let d0 = u64::from_le_bytes(src[0..8].try_into().unwrap());
    let d1 = u64::from_le_bytes(src[8..16].try_into().unwrap());
    let d2 = u64::from(u32::from_le_bytes(src[16..20].try_into().unwrap()));
    (d0, d1, d2)
}

enum XmssParOp<'a> {
    WotsLeaves {
        pp: &'a PublicParam,
        seed: &'a Seed,
        first: LeafIndex,
        out: &'a mut [Digest],
    },
    MerkleNodes {
        pp: &'a PublicParam,
        level: u32,
        first_j: u32,
        children: &'a [Digest],
        out: &'a mut [Digest],
    },
}

impl BackendClosure for XmssParOp<'_> {
    fn call_once<B: Backend>(self) {
        match self {
            Self::WotsLeaves {
                pp,
                seed,
                first,
                out,
            } => wots_leaves_with::<B>(pp, seed, first, out),
            Self::MerkleNodes {
                pp,
                level,
                first_j,
                children,
                out,
            } => xmss_merkle_nodes_with::<B>(pp, level, first_j, children, out),
        }
    }
}

/// Computes `out.len()` consecutive leanXMSS WOTS+C Merkle leaves starting at `first`, streaming
/// SHAKE256 secret derivation -> 3 WOTS chain steps -> `wots_pk` compression directly in Keccak
/// lanes without materializing intermediate WOTS chain arrays.
pub(super) fn wots_leaves_fused(
    pp: &PublicParam,
    seed: &Seed,
    first: LeafIndex,
    out: &mut [Digest],
) {
    if out.is_empty() {
        return;
    }
    with_backend(XmssParOp::WotsLeaves {
        pp,
        seed,
        first,
        out,
    });
}

pub(super) fn wots_leaves_with<B: Backend>(
    pp: &PublicParam,
    seed: &Seed,
    first: LeafIndex,
    out: &mut [Digest],
) {
    let par_f1600 = B::get_par_f1600();
    let mut shake = ZeroizingParState::<B>::new();
    let mut chain = ZeroizingParState::<B>::new();
    let mut pk = ZeroizingParState::<B>::new();
    let active_width = shake.len().min(MAX_PAR_WIDTH);

    let (p0, p1, p2) = unpack_pp(pp);
    let s = unpack_seed(seed);
    let prf_lanes = Zeroizing::new([
        s[0] << 16,
        (s[0] >> 48) | (s[1] << 16),
        (s[1] >> 48) | (s[2] << 16),
        (s[2] >> 48) | (s[3] << 16),
        (s[3] >> 48) | (u64::from(SHAKE_PAD) << 16),
    ]);
    drop(s);

    let mut lane3_chain = [0u64; MAX_PAR_WIDTH];
    let mut lane4_base = [0u64; MAX_PAR_WIDTH];
    let mut d0 = Zeroizing::new([0u64; MAX_PAR_WIDTH]);
    let mut d1 = Zeroizing::new([0u64; MAX_PAR_WIDTH]);
    let mut d2 = Zeroizing::new([0u64; MAX_PAR_WIDTH]);

    let mut base = 0;
    while base < out.len() {
        let batch = (out.len() - base).min(active_width);

        shake.fill([0u64; 25]);
        pk.fill([0u64; 25]);

        for lane in 0..batch {
            let e = first + (base + lane) as u32;
            let e_be = e.to_be_bytes();
            let l3 = (u64::from(e_be[0]) << 48) | (u64::from(e_be[1]) << 56);
            let l4 = u64::from(e_be[2]) | (u64::from(e_be[3]) << 8);
            lane3_chain[lane] = l3;
            lane4_base[lane] = l4;

            // SHAKE256("P | ADRS_WOTS_PRF(e) | seed")
            let st = &mut shake[lane];
            st[0] = p0;
            st[1] = p1;
            st[2] = p2;
            st[3] = ADRS_WOTS_PRF_LANE3 | l3;
            st[4] = l4;
            st[5] = prf_lanes[0];
            st[6] = prf_lanes[1];
            st[7] = prf_lanes[2];
            st[8] = prf_lanes[3];
            st[9] = prf_lanes[4];
            st[16] = PAD_LAST_LANE;

            // Keccak256("P | ADRS_WOTS_PK(e) | chain_ends[0..80]")
            let pst = &mut pk[lane];
            pst[0] = p0;
            pst[1] = p1;
            pst[2] = p2;
            pst[3] = ADRS_WOTS_PK_LANE3 | l3;
            pst[4] = l4;
        }

        // First SHAKE256 squeeze block (bytes 0..136).
        par_f1600(&mut shake);
        let mut s_w = 0usize;
        let mut p_w = 5usize;

        for i in 0..V {
            // Pull 20-byte chain start from `shake`.
            if i & 1 == 0 {
                for lane in 0..batch {
                    d0[lane] = shake[lane][s_w];
                }
                s_w += 1;
                if s_w == RATE_LANES {
                    par_f1600(&mut shake);
                    s_w = 0;
                }
                for lane in 0..batch {
                    d1[lane] = shake[lane][s_w];
                }
                s_w += 1;
                if s_w == RATE_LANES {
                    par_f1600(&mut shake);
                    s_w = 0;
                }
                for lane in 0..batch {
                    d2[lane] = shake[lane][s_w] & 0xffff_ffff;
                }
            } else {
                for lane in 0..batch {
                    d0[lane] = shake[lane][s_w] >> 32;
                }
                s_w += 1;
                if s_w == RATE_LANES {
                    par_f1600(&mut shake);
                    s_w = 0;
                }
                for lane in 0..batch {
                    let w1 = shake[lane][s_w];
                    d0[lane] |= w1 << 32;
                    d1[lane] = w1 >> 32;
                }
                s_w += 1;
                if s_w == RATE_LANES {
                    par_f1600(&mut shake);
                    s_w = 0;
                }
                for lane in 0..batch {
                    let w2 = shake[lane][s_w];
                    d1[lane] |= w2 << 32;
                    d2[lane] = w2 >> 32;
                }
                s_w += 1;
                if s_w == RATE_LANES && i + 1 < V {
                    par_f1600(&mut shake);
                    s_w = 0;
                }
            }

            // 3 WOTS chain steps directly in Keccak lanes (`CHAIN_LEN - 1 == 3`).
            let i_word = (i as u64) << 40;
            for step in 0..(CHAIN_LEN - 1) as u64 {
                let step_word = step << 8;
                for lane in 0..batch {
                    let st = &mut chain[lane];
                    *st = [0u64; 25];
                    st[0] = p0;
                    st[1] = p1;
                    st[2] = p2;
                    st[3] = lane3_chain[lane];
                    st[4] = lane4_base[lane] | i_word;
                    st[5] = step_word | (d0[lane] << 16);
                    st[6] = (d0[lane] >> 48) | (d1[lane] << 16);
                    st[7] = (d1[lane] >> 48) | (d2[lane] << 16) | (u64::from(KECCAK_PAD) << 48);
                    st[16] = PAD_LAST_LANE;
                }
                par_f1600(&mut chain);
                for lane in 0..batch {
                    d0[lane] = chain[lane][0];
                    d1[lane] = chain[lane][1];
                    d2[lane] = chain[lane][2] & 0xffff_ffff;
                }
            }

            // Stream 20-byte chain end directly into `pk` sponge.
            if i & 1 == 0 {
                for lane in 0..batch {
                    pk[lane][p_w] ^= d0[lane] << 16;
                }
                p_w += 1;
                if p_w == RATE_LANES {
                    par_f1600(&mut pk);
                    p_w = 0;
                }
                for lane in 0..batch {
                    pk[lane][p_w] ^= (d0[lane] >> 48) | (d1[lane] << 16);
                }
                p_w += 1;
                if p_w == RATE_LANES {
                    par_f1600(&mut pk);
                    p_w = 0;
                }
                for lane in 0..batch {
                    pk[lane][p_w] ^= (d1[lane] >> 48) | (d2[lane] << 16);
                }
            } else {
                for lane in 0..batch {
                    pk[lane][p_w] ^= d0[lane] << 48;
                }
                p_w += 1;
                if p_w == RATE_LANES {
                    par_f1600(&mut pk);
                    p_w = 0;
                }
                for lane in 0..batch {
                    pk[lane][p_w] ^= (d0[lane] >> 16) | (d1[lane] << 48);
                }
                p_w += 1;
                if p_w == RATE_LANES {
                    par_f1600(&mut pk);
                    p_w = 0;
                }
                for lane in 0..batch {
                    pk[lane][p_w] ^= (d1[lane] >> 16) | (d2[lane] << 48);
                }
                p_w += 1;
                if p_w == RATE_LANES {
                    par_f1600(&mut pk);
                    p_w = 0;
                }
                for lane in 0..batch {
                    pk[lane][p_w] ^= d2[lane] >> 16;
                }
            }
        }

        // `(42 + 80 * 20) % 136 == 10`, so `KECCAK_PAD` lands at byte 10 (byte 2 of lane 1).
        debug_assert_eq!(p_w, 1);
        for lane in 0..batch {
            pk[lane][1] ^= u64::from(KECCAK_PAD) << 16;
            pk[lane][16] ^= PAD_LAST_LANE;
        }
        par_f1600(&mut pk);
        for lane in 0..batch {
            write_digest20(&pk[lane], &mut out[base + lane]);
        }

        base += batch;
    }
}

/// Computes `out.len()` consecutive leanXMSS Merkle parent nodes at `(level, first_j + k)` from
/// `children` (`2 * out.len()` digests) with direct Keccak lane packing.
pub(super) fn xmss_merkle_nodes(
    pp: &PublicParam,
    level: u32,
    first_j: u32,
    children: &[Digest],
    out: &mut [Digest],
) {
    assert_eq!(children.len(), out.len() * 2);
    if out.is_empty() {
        return;
    }
    with_backend(XmssParOp::MerkleNodes {
        pp,
        level,
        first_j,
        children,
        out,
    });
}

pub(super) fn xmss_merkle_nodes_with<B: Backend>(
    pp: &PublicParam,
    level: u32,
    first_j: u32,
    children: &[Digest],
    out: &mut [Digest],
) {
    let par_f1600 = B::get_par_f1600();
    let mut states = ParState1600::<B>::default();
    let width = states.len();

    let (p0, p1, p2) = unpack_pp(pp);
    let level_be = level.to_be_bytes();
    let lane4_level = (u64::from(level_be[0]) << 16)
        | (u64::from(level_be[1]) << 24)
        | (u64::from(level_be[2]) << 32)
        | (u64::from(level_be[3]) << 40);

    let mut base = 0;
    while base < out.len() {
        let batch = (out.len() - base).min(width);
        states.fill([0u64; 25]);
        for lane in 0..batch {
            let idx = base + lane;
            let j_be = (first_j + idx as u32).to_be_bytes();
            let (l0, l1, l2) = read_digest20(&children[2 * idx]);
            let (r0, r1, r2) = read_digest20(&children[2 * idx + 1]);

            let st = &mut states[lane];
            st[0] = p0;
            st[1] = p1;
            st[2] = p2;
            st[3] = ADRS_TREE_LANE3;
            st[4] = lane4_level | (u64::from(j_be[0]) << 48) | (u64::from(j_be[1]) << 56);
            st[5] = u64::from(j_be[2]) | (u64::from(j_be[3]) << 8) | (l0 << 16);
            st[6] = (l0 >> 48) | (l1 << 16);
            st[7] = (l1 >> 48) | (l2 << 16) | (r0 << 48);
            st[8] = (r0 >> 16) | (r1 << 48);
            st[9] = (r1 >> 16) | (r2 << 48);
            st[10] = (r2 >> 16) | (u64::from(KECCAK_PAD) << 16);
            st[16] = PAD_LAST_LANE;
        }
        par_f1600(&mut states);
        for lane in 0..batch {
            write_digest20(&states[lane], &mut out[base + lane]);
        }
        base += batch;
    }
}

#[cfg(test)]
mod tests {
    use super::super::keygen::{key_values, wots_secrets};
    use super::super::primitives::{chain, node, node_adrs, wots_pk, wots_pk_adrs};
    use super::*;
    use crate::keccak::simd::ScalarBackend;

    #[test]
    fn wots_leaves_scalar_and_simd_parity() {
        assert_eq!(wots_pk_adrs(0)[9], ADRS_WOTS_PK);
        assert_eq!(node_adrs(0, 0)[9], ADRS_TREE);
        let seed = [0x37u8; SEED_LEN];
        let (pp, _) = key_values(&seed, &(0..=LeafIndex::MAX));
        for (first, n) in [(0u32, 0usize), (3, 1), (17, 2), (100, 3), (200, 4), (300, 5), (0x1_0005, 9), (u32::MAX - 4, 5)] {
            let mut got_simd = vec![[0u8; N]; n];
            let mut got_scalar = vec![[0u8; N]; n];
            wots_leaves_fused(&pp, &seed, first, &mut got_simd);
            wots_leaves_with::<ScalarBackend>(&pp, &seed, first, &mut got_scalar);
            assert_eq!(got_simd, got_scalar, "first={first} n={n}");
            for k in 0..n {
                let e = first + k as u32;
                let mut starts = [[0u8; N]; V];
                wots_secrets(&pp, &seed, e, &mut starts);
                let ends = core::array::from_fn(|i| chain(&pp, e, i, 0..CHAIN_LEN - 1, starts[i]));
                assert_eq!(got_simd[k], wots_pk(&pp, e, &ends), "first={first} k={k}");
            }
        }
    }

    #[test]
    fn xmss_merkle_nodes_scalar_and_simd_parity() {
        let pp: PublicParam = core::array::from_fn(|i| (i * 11 + 3) as u8);
        for (level, first_j, count) in [(1u32, 0u32, 0usize), (1, 5, 1), (4, 17, 3), (10, 0, 4), (15, 0x00ff_fff0, 9)] {
            let children: Vec<Digest> = (0..count * 2)
                .map(|k| core::array::from_fn(|b| ((k * 29 + b * 7) & 0xff) as u8))
                .collect();
            let mut got_simd = vec![[0u8; N]; count];
            let mut got_scalar = vec![[0u8; N]; count];
            xmss_merkle_nodes(&pp, level, first_j, &children, &mut got_simd);
            xmss_merkle_nodes_with::<ScalarBackend>(&pp, level, first_j, &children, &mut got_scalar);
            assert_eq!(got_simd, got_scalar, "level={level} first_j={first_j} count={count}");
            for k in 0..count {
                let want = node(
                    &pp,
                    level as usize,
                    first_j + k as u32,
                    &[children[2 * k], children[2 * k + 1]],
                );
                assert_eq!(got_simd[k], want, "k={k}");
            }
        }
    }
}
