//! Safe L1-fused SHAKE256 SIMD kernels for leanVRF key generation (requires `std`).
//!
//! All kernels execute through `crate::keccak::simd::with_backend` on RustCrypto's runtime-selected
//! `keccak::Backend` (4-wide `U4` on x86-64 AVX2/AVX-512, 2-wide `U2` on AArch64 SHA3, or 1-wide
//! `U1` scalar) with zero `unsafe` code and zero inner-loop heap allocations. All secret sponge
//! and scratch states are wrapped in [`ZeroizingParState`] / [`Zeroizing`] for best-effort wiping
//! on drop (including panic unwinds).

use zeroize::Zeroizing;

use super::super::{
    LEAF_INPUT_LEN, NODE_INPUT_LEN, SECRET_INPUT_LEN, SEED_LEN, Seed, VALUE_LEN, VRF_LEAF_DOMAIN,
    VRF_SECRET_DOMAIN, Value,
};
use super::{SECRET_BATCH_LOG, SECRET_BATCH_SIZE};
use crate::keccak::simd::{
    Backend, BackendClosure, MAX_PAR_WIDTH, PAD_LAST_LANE, ParState1600, RATE_LANES, SHAKE_PAD,
    ZeroizingParState, with_backend,
};
use crate::keccak::{RATE, shake256};

const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

// Compile-time layout invariants backing direct Keccak lane packing:
// - `VRF_SECRET` input (`50 B`): `b"VRF_SECRET"` (10 B) | `seed` (32 B) | `LE64(b)` (8 B).
// - `VRF_LEAF` input (`56 B`): `b"VRF_LEAF"` (8 B) | `secret` (40 B) | `LE64(slot)` (8 B).
// - Internal node input (`80 B`): `left` (40 B) | `right` (40 B).
const _: () = assert!(VALUE_LEN == 40 && SEED_LEN == 32 && RATE == 136 && RATE_LANES == 17);
const _: () = assert!(SECRET_BATCH_LOG == 10 && SECRET_BATCH_SIZE == 1024);
const _: () = assert!(SECRET_INPUT_LEN == 50 && LEAF_INPUT_LEN == 56 && NODE_INPUT_LEN == 80);
const _: () = assert!(bytes_eq(VRF_SECRET_DOMAIN, b"VRF_SECRET"));
const _: () = assert!(bytes_eq(VRF_LEAF_DOMAIN, b"VRF_LEAF"));

const VRF_SECRET_L0: u64 = u64::from_le_bytes(*b"VRF_SECR");
const VRF_SECRET_L1_LO: u64 = u64::from_le_bytes([b'E', b'T', 0, 0, 0, 0, 0, 0]);
const VRF_LEAF_L0: u64 = u64::from_le_bytes(*b"VRF_LEAF");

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
fn write_value40(words: &[u64; 5], dst: &mut Value) {
    for m in 0..5 {
        dst[m * 8..(m + 1) * 8].copy_from_slice(&words[m].to_le_bytes());
    }
}

#[inline]
fn read_value40(src: &Value) -> [u64; 5] {
    core::array::from_fn(|m| u64::from_le_bytes(src[m * 8..(m + 1) * 8].try_into().unwrap()))
}

enum VrfParOp<'a> {
    BatchSubtrees {
        seed: &'a Seed,
        first_batch: u64,
        num_batches: usize,
        target_level: usize,
        out: &'a mut [Value],
    },
    Nodes {
        children: &'a [Value],
        out: &'a mut [Value],
    },
}

impl BackendClosure for VrfParOp<'_> {
    fn call_once<B: Backend>(self) {
        match self {
            Self::BatchSubtrees {
                seed,
                first_batch,
                num_batches,
                target_level,
                out,
            } => vrf_batch_subtrees_with::<B>(seed, first_batch, num_batches, target_level, out),
            Self::Nodes { children, out } => vrf_hash_nodes_with::<B>(children, out),
        }
    }
}

/// Computes `num_batches` consecutive full 1,024-slot VRF secret batches starting at `first_batch`,
/// fusing SHAKE256 secret streaming -> leaf hashing -> streaming Merkle tree fold up to
/// `target_level` (`<= SECRET_BATCH_LOG`) in L1 cache. Writes
/// `num_batches * (1 << (SECRET_BATCH_LOG - target_level))` values.
pub(super) fn vrf_batch_subtrees(
    seed: &Seed,
    first_batch: u64,
    num_batches: usize,
    target_level: usize,
    out: &mut [Value],
) {
    assert!(target_level <= SECRET_BATCH_LOG);
    let nodes_per_batch = 1usize << (SECRET_BATCH_LOG - target_level);
    assert_eq!(out.len(), num_batches * nodes_per_batch);
    if num_batches == 0 {
        return;
    }
    with_backend(VrfParOp::BatchSubtrees {
        seed,
        first_batch,
        num_batches,
        target_level,
        out,
    });
}

/// Computes one full 1,024-slot VRF batch using intra-batch SIMD parallelism (filling all SIMD
/// lanes across the batch's leaves and internal nodes rather than running 1 active lane in the
/// multi-batch streaming kernel).
fn vrf_single_batch_intra_simd<B: Backend>(
    seed: &Seed,
    batch_idx: u64,
    target_level: usize,
    out: &mut [Value],
) {
    let mut secs = Zeroizing::new(vec![[0u8; VALUE_LEN]; SECRET_BATCH_SIZE]);
    shake256(
        &[VRF_SECRET_DOMAIN, seed, &batch_idx.to_le_bytes()],
        secs.as_flattened_mut(),
    );

    let first_slot = batch_idx << SECRET_BATCH_LOG;
    let par_f1600 = B::get_par_f1600();
    let mut states = ZeroizingParState::<B>::new();
    let width = states.len();

    let mut cur = if target_level == 0 {
        Vec::new()
    } else {
        vec![[0u8; VALUE_LEN]; SECRET_BATCH_SIZE]
    };
    let dst_leaves: &mut [Value] = if target_level == 0 { &mut *out } else { &mut cur };
    let mut base = 0;
    while base < SECRET_BATCH_SIZE {
        let batch = (SECRET_BATCH_SIZE - base).min(width);
        states.fill([0u64; 25]);
        for lane in 0..batch {
            let idx = base + lane;
            let st = &mut states[lane];
            st[0] = VRF_LEAF_L0;
            let secret = &secs[idx];
            for w in 0..5 {
                st[1 + w] = u64::from_le_bytes(secret[w * 8..(w + 1) * 8].try_into().unwrap());
            }
            st[6] = first_slot + idx as u64;
            st[7] = u64::from(SHAKE_PAD);
            st[16] = PAD_LAST_LANE;
        }
        par_f1600(&mut states);
        for lane in 0..batch {
            let words: [u64; 5] = states[lane][0..5].try_into().unwrap();
            write_value40(&words, &mut dst_leaves[base + lane]);
        }
        base += batch;
    }
    drop(states);
    drop(secs);
    if target_level == 0 {
        return;
    }

    let mut next = vec![[0u8; VALUE_LEN]; SECRET_BATCH_SIZE / 2];
    let mut count = SECRET_BATCH_SIZE;
    for _ in 0..target_level {
        let parent_count = count / 2;
        vrf_hash_nodes_with::<B>(&cur[..count], &mut next[..parent_count]);
        core::mem::swap(&mut cur, &mut next);
        count = parent_count;
    }
    out.copy_from_slice(&cur[..count]);
}

pub(super) fn vrf_batch_subtrees_with<B: Backend>(
    seed: &Seed,
    first_batch: u64,
    num_batches: usize,
    target_level: usize,
    out: &mut [Value],
) {
    let par_f1600 = B::get_par_f1600();
    let mut shake = ZeroizingParState::<B>::new();
    let mut work = ZeroizingParState::<B>::new();
    let active_width = shake.len().min(MAX_PAR_WIDTH);
    let nodes_per_batch = 1usize << (SECRET_BATCH_LOG - target_level);

    let s = unpack_seed(seed);
    let sec_lanes = Zeroizing::new([
        VRF_SECRET_L1_LO | (s[0] << 16),
        (s[0] >> 48) | (s[1] << 16),
        (s[1] >> 48) | (s[2] << 16),
        (s[2] >> 48) | (s[3] << 16),
        s[3] >> 48,
    ]);
    drop(s);

    let mut stack = Zeroizing::new([[[0u64; 5]; SECRET_BATCH_LOG]; MAX_PAR_WIDTH]);
    let mut cur = Zeroizing::new([[0u64; 5]; MAX_PAR_WIDTH]);

    let mut base = 0;
    while base < num_batches {
        let remaining = num_batches - base;
        if remaining == 1 && active_width > 1 {
            // A lone batch would leave `(width - 1) / width` SIMD lanes idle in the cross-batch
            // streaming loop; run intra-batch SIMD across its 1,024 leaves and internal nodes.
            let dst = &mut out[base * nodes_per_batch..(base + 1) * nodes_per_batch];
            vrf_single_batch_intra_simd::<B>(seed, first_batch + base as u64, target_level, dst);
            break;
        }

        let batch = remaining.min(active_width);
        shake.fill([0u64; 25]);
        for lane in 0..batch {
            let b = first_batch + (base + lane) as u64;
            let st = &mut shake[lane];
            st[0] = VRF_SECRET_L0;
            st[1] = sec_lanes[0];
            st[2] = sec_lanes[1];
            st[3] = sec_lanes[2];
            st[4] = sec_lanes[3];
            st[5] = sec_lanes[4] | (b << 16);
            st[6] = (b >> 48) | (u64::from(SHAKE_PAD) << 16);
            st[16] = PAD_LAST_LANE;
        }
        par_f1600(&mut shake);
        let mut s_w = 0usize;

        for k in 0..SECRET_BATCH_SIZE {
            // Pull 5 u64 words (40 bytes) of secret `k` per batch directly into `work` leaf state.
            work.fill([0u64; 25]);
            for m in 0..5 {
                if s_w == RATE_LANES {
                    par_f1600(&mut shake);
                    s_w = 0;
                }
                for lane in 0..batch {
                    work[lane][1 + m] = shake[lane][s_w];
                }
                s_w += 1;
            }
            for lane in 0..batch {
                let b = first_batch + (base + lane) as u64;
                let st = &mut work[lane];
                st[0] = VRF_LEAF_L0;
                st[6] = (b << SECRET_BATCH_LOG) | (k as u64);
                st[7] = u64::from(SHAKE_PAD);
                st[16] = PAD_LAST_LANE;
            }
            par_f1600(&mut work);
            for lane in 0..batch {
                cur[lane].copy_from_slice(&work[lane][0..5]);
            }

            // Streaming Merkle stack fold up to `target_level`.
            let mut h = 0usize;
            let mut idx = k;
            while h < target_level && (idx & 1) == 1 {
                work.fill([0u64; 25]);
                for lane in 0..batch {
                    let st = &mut work[lane];
                    st[0..5].copy_from_slice(&stack[lane][h]);
                    st[5..10].copy_from_slice(&cur[lane]);
                    st[10] = u64::from(SHAKE_PAD);
                    st[16] = PAD_LAST_LANE;
                }
                par_f1600(&mut work);
                for lane in 0..batch {
                    cur[lane].copy_from_slice(&work[lane][0..5]);
                }
                idx >>= 1;
                h += 1;
            }
            if h == target_level {
                let node_off = k >> target_level;
                for lane in 0..batch {
                    let dst_idx = (base + lane) * nodes_per_batch + node_off;
                    write_value40(&cur[lane], &mut out[dst_idx]);
                }
            } else {
                for lane in 0..batch {
                    stack[lane][h] = cur[lane];
                }
            }
        }

        base += batch;
    }
}

/// Batched VRF internal Merkle node hashing: `out[k] = SHAKE256_40(children[2k] | children[2k+1])`.
pub(super) fn vrf_hash_nodes(children: &[Value], out: &mut [Value]) {
    assert_eq!(children.len(), out.len() * 2);
    if out.is_empty() {
        return;
    }
    with_backend(VrfParOp::Nodes { children, out });
}

pub(super) fn vrf_hash_nodes_with<B: Backend>(children: &[Value], out: &mut [Value]) {
    let par_f1600 = B::get_par_f1600();
    let mut states = ParState1600::<B>::default();
    let width = states.len();

    let mut base = 0;
    while base < out.len() {
        let batch = (out.len() - base).min(width);
        states.fill([0u64; 25]);
        for lane in 0..batch {
            let idx = base + lane;
            let left = read_value40(&children[2 * idx]);
            let right = read_value40(&children[2 * idx + 1]);
            let st = &mut states[lane];
            st[0..5].copy_from_slice(&left);
            st[5..10].copy_from_slice(&right);
            st[10] = u64::from(SHAKE_PAD);
            st[16] = PAD_LAST_LANE;
        }
        par_f1600(&mut states);
        for lane in 0..batch {
            let words: [u64; 5] = states[lane][0..5].try_into().unwrap();
            write_value40(&words, &mut out[base + lane]);
        }
        base += batch;
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::shake40;
    use super::*;
    use crate::keccak::simd::ScalarBackend;

    #[test]
    fn vrf_batch_subtrees_scalar_and_simd_parity() {
        let seed: Seed = core::array::from_fn(|i| (i * 17 + 3) as u8);
        for target_level in [0usize, 1, 5, 9, 10] {
            let nodes_per_batch = 1usize << (SECRET_BATCH_LOG - target_level);
            // Exercise 0, 1 (intra-batch SIMD fast path), partial SIMD (<4), full SIMD (4), and
            // multi-SIMD + lone-batch tail (5, 9), plus high batch indices near `u32::MAX`.
            for (first_batch, num_batches) in [
                (0u64, 0usize),
                (7, 1),
                (13, 2),
                (29, 3),
                (41, 4),
                (53, 5),
                ((1u64 << 22) - 9, 9),
            ] {
                let mut got_simd = vec![[0u8; VALUE_LEN]; num_batches * nodes_per_batch];
                let mut got_scalar = vec![[0u8; VALUE_LEN]; num_batches * nodes_per_batch];
                vrf_batch_subtrees(&seed, first_batch, num_batches, target_level, &mut got_simd);
                vrf_batch_subtrees_with::<ScalarBackend>(
                    &seed,
                    first_batch,
                    num_batches,
                    target_level,
                    &mut got_scalar,
                );
                assert_eq!(
                    got_simd, got_scalar,
                    "target_level={target_level} first_batch={first_batch} num_batches={num_batches}"
                );
            }
        }
    }

    #[test]
    fn vrf_hash_nodes_scalar_and_simd_parity() {
        for count in [0usize, 1, 2, 3, 4, 5, 9] {
            let children: Vec<Value> = (0..count * 2)
                .map(|k| core::array::from_fn(|b| ((k * 23 + b * 5 + 1) & 0xff) as u8))
                .collect();
            let mut got_simd = vec![[0u8; VALUE_LEN]; count];
            let mut got_scalar = vec![[0u8; VALUE_LEN]; count];
            vrf_hash_nodes(&children, &mut got_simd);
            vrf_hash_nodes_with::<ScalarBackend>(&children, &mut got_scalar);
            assert_eq!(got_simd, got_scalar, "count={count}");
            for k in 0..count {
                let want = shake40(&[&children[2 * k], &children[2 * k + 1]]);
                assert_eq!(got_simd[k], want, "k={k}");
            }
        }
    }
}
