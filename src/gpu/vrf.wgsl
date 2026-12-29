// leanVRF GPU key generation shader (WGSL) — bit-interleaved, unified Keccak-f[1600].
//
// - Each thread in a 128-thread workgroup computes one level-10 subtree (1,024 slots) end-to-end
//   in bit-interleaved form, de-interleaving only when writing final 40-byte digests to
//   `out_nodes`.
// - A single inlined Keccak-f[1600] body handles both leaf and internal-node hashes with
//   specialized Round 0 and truncated Round 23, while `prf` and the streaming stack `st` stay
//   compact in thread-private storage.
// - Workgroup memory is only 5,120 B (128 x 40 B for phase-2 folding), well below the 16,352 B
//   WebGPU downlevel limit.
// - Every `workgroupBarrier()` is in strictly uniform control flow.

struct Params {
    seed0: u32,
    seed1: u32,
    seed2: u32,
    seed3: u32,
    seed4: u32,
    seed5: u32,
    seed6: u32,
    seed7: u32,
    base_batch: u32,
    out_count: u32,
    fold_steps: u32,
    _pad: u32,
}

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read_write> out_nodes: array<u32>;

// 128 x 5 x 8 B = 5,120 B (well below 16,352 B WebGPU downlevel limit).
var<workgroup> shared_nodes: array<array<vec2<u32>, 5>, 128>;

@compute @workgroup_size(128)
fn main(
    @builtin(workgroup_id) wg_id: vec3<u32>,
    @builtin(local_invocation_id) local_id: vec3<u32>,
) {
    let tid = local_id.x;
    let total_batches = params.out_count << params.fold_steps;
    let local_batch = wg_id.x * 128u + tid;
    let leaf_tag = vec2<u32>(0xa9bafaceu, 0x10023111u);
    let pad1f = vec2<u32>(0x00000007u, 0x00000003u);
    let pad80 = vec2<u32>(0u, 0x80000000u);
    let z = vec2<u32>(0u, 0u);

    if (local_batch < total_batches) {
        let batch_idx = params.base_batch + local_batch;
        var prf: array<vec2<u32>, 25>;
        prf[0] = vec2<u32>(0xc9bdfaceu, 0x11013111u);
        prf[1] = to_interleaved(0x00005445u | (params.seed0 << 16u), (params.seed0 >> 16u) | (params.seed1 << 16u));
        prf[2] = to_interleaved((params.seed1 >> 16u) | (params.seed2 << 16u), (params.seed2 >> 16u) | (params.seed3 << 16u));
        prf[3] = to_interleaved((params.seed3 >> 16u) | (params.seed4 << 16u), (params.seed4 >> 16u) | (params.seed5 << 16u));
        prf[4] = to_interleaved((params.seed5 >> 16u) | (params.seed6 << 16u), (params.seed6 >> 16u) | (params.seed7 << 16u));
        prf[5] = to_interleaved((params.seed7 >> 16u) | (batch_idx << 16u), batch_idx >> 16u);
        prf[6] = vec2<u32>(0x00000700u, 0x00000300u);
        prf[16] = pad80;
        keccak_f1600(&prf);

        var prf_lane: u32 = 0u;
        var st: array<array<vec2<u32>, 5>, 10>;
        var root: array<vec2<u32>, 5>;
        let batch_start = batch_idx << 10u;

        for (var local_i: u32 = 0u; local_i < 1024u; local_i = local_i + 1u) {
            var in0 = leaf_tag;
            var in1: vec2<u32>; var in2: vec2<u32>; var in3: vec2<u32>; var in4: vec2<u32>; var in5: vec2<u32>;
            if (prf_lane <= 12u) {
                in1 = prf[prf_lane];
                in2 = prf[prf_lane + 1u];
                in3 = prf[prf_lane + 2u];
                in4 = prf[prf_lane + 3u];
                in5 = prf[prf_lane + 4u];
                prf_lane = prf_lane + 5u;
            } else {
                var sec: array<vec2<u32>, 5>;
                for (var k: u32 = 0u; k < 5u; k = k + 1u) {
                    if (prf_lane == 17u) {
                        keccak_f1600(&prf);
                        prf_lane = 0u;
                    }
                    sec[k] = prf[prf_lane];
                    prf_lane = prf_lane + 1u;
                }
                in1 = sec[0]; in2 = sec[1]; in3 = sec[2]; in4 = sec[3]; in5 = sec[4];
            }
            var in6 = to_interleaved_lo(batch_start + local_i);
            var in7 = pad1f;
            var in8 = z;
            var in9 = z;
            var in10 = z;

            var h: u32 = 0u;
            var idx: u32 = local_i;
            loop {
                let c0_0 = in0 ^ in5 ^ in10;
                let c1_0 = in1 ^ in6 ^ pad80;
                let c2_0 = in2 ^ in7;
                let c3_0 = in3 ^ in8;
                let c4_0 = in4 ^ in9;

                let d0_0 = c4_0 ^ rol1(c1_0);
                let d1_0 = c0_0 ^ rol1(c2_0);
                let d2_0 = c1_0 ^ rol1(c3_0);
                let d3_0 = c2_0 ^ rol1(c4_0);
                let d4_0 = c3_0 ^ rol1(c0_0);

                var a0  = in0 ^ d0_0;
                var a10 = rol1(in1 ^ d1_0);
                var a20 = rol_even(in2 ^ d2_0, 31u);
                var a5  = rol_even(in3 ^ d3_0, 14u);
                var a15 = rol_odd(in4 ^ d4_0, 13u);

                var a16 = rol_even(in5 ^ d0_0, 18u);
                var a1  = rol_even(in6 ^ d1_0, 22u);
                var a11 = rol_even(in7 ^ d2_0, 3u);
                var a21 = rol_odd(in8 ^ d3_0, 27u);
                var a6  = rol_even(in9 ^ d4_0, 10u);

                var a7  = rol_odd(in10 ^ d0_0, 1u);
                var a17 = rol_even(d1_0, 5u);
                var a2  = rol_odd(d2_0, 21u);
                var a12 = rol_odd(d3_0, 12u);
                var a22 = rol_odd(d4_0, 19u);

                var a23 = rol_odd(d0_0, 20u);
                var a8  = rol_odd(pad80 ^ d1_0, 22u);
                var a18 = rol_odd(d2_0, 7u);
                var a3  = rol_odd(d3_0, 10u);
                var a13 = rol_even(d4_0, 4u);

                var a14 = rol_even(d0_0, 9u);
                var a24 = rol_even(d1_0, 1u);
                var a9  = rol_odd(d2_0, 30u);
                var a19 = rol_even(d3_0, 28u);
                var a4  = rol_even(d4_0, 7u);

                {
                    var r0 = a0; var r1 = a1;
                    a0 ^= ((~a1) & a2) ^ vec2<u32>(1u, 0u);
                    a1 ^= (~a2) & a3; a2 ^= (~a3) & a4; a3 ^= (~a4) & r0; a4 ^= (~r0) & r1;
                    r0 = a5; r1 = a6;
                    a5 ^= (~a6) & a7; a6 ^= (~a7) & a8; a7 ^= (~a8) & a9; a8 ^= (~a9) & r0; a9 ^= (~r0) & r1;
                    r0 = a10; r1 = a11;
                    a10 ^= (~a11) & a12; a11 ^= (~a12) & a13; a12 ^= (~a13) & a14; a13 ^= (~a14) & r0; a14 ^= (~r0) & r1;
                    r0 = a15; r1 = a16;
                    a15 ^= (~a16) & a17; a16 ^= (~a17) & a18; a17 ^= (~a18) & a19; a18 ^= (~a19) & r0; a19 ^= (~r0) & r1;
                    r0 = a20; r1 = a21;
                    a20 ^= (~a21) & a22; a21 ^= (~a22) & a23; a22 ^= (~a23) & a24; a23 ^= (~a24) & r0; a24 ^= (~r0) & r1;
                }

                for (var round: u32 = 1u; round < 23u; round = round + 1u) {
                    let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20; let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
                    let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22; let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23; let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
                    var d = c4 ^ rol1(c1); a0 ^= d; a5 ^= d; a10 ^= d; a15 ^= d; a20 ^= d;
                    d = c0 ^ rol1(c2);     a1 ^= d; a6 ^= d; a11 ^= d; a16 ^= d; a21 ^= d;
                    d = c1 ^ rol1(c3);     a2 ^= d; a7 ^= d; a12 ^= d; a17 ^= d; a22 ^= d;
                    d = c2 ^ rol1(c4);     a3 ^= d; a8 ^= d; a13 ^= d; a18 ^= d; a23 ^= d;
                    d = c3 ^ rol1(c0);     a4 ^= d; a9 ^= d; a14 ^= d; a19 ^= d; a24 ^= d;

                    let t_pi = rol1(a1);
                    a1  = rol_even(a6, 22u);  a6  = rol_even(a9, 10u);  a9  = rol_odd(a22, 30u); a22 = rol_odd(a14, 19u);
                    a14 = rol_even(a20, 9u);  a20 = rol_even(a2, 31u);  a2  = rol_odd(a12, 21u); a12 = rol_odd(a13, 12u);
                    a13 = rol_even(a19, 4u);  a19 = rol_even(a23, 28u); a23 = rol_odd(a15, 20u); a15 = rol_odd(a4, 13u);
                    a4  = rol_even(a24, 7u);  a24 = rol_even(a21, 1u);  a21 = rol_odd(a8, 27u);  a8  = rol_odd(a16, 22u);
                    a16 = rol_even(a5, 18u);  a5  = rol_even(a3, 14u);  a3  = rol_odd(a18, 10u); a18 = rol_odd(a17, 7u);
                    a17 = rol_even(a11, 5u);  a11 = rol_even(a7, 3u);   a7  = rol_odd(a10, 1u);  a10 = t_pi;

                    var r0 = a0; var r1 = a1;
                    a0 ^= ((~a1) & a2) ^ vec2<u32>(RC_EVEN[round], RC_ODD[round]);
                    a1 ^= (~a2) & a3; a2 ^= (~a3) & a4; a3 ^= (~a4) & r0; a4 ^= (~r0) & r1;
                    r0 = a5; r1 = a6;
                    a5 ^= (~a6) & a7; a6 ^= (~a7) & a8; a7 ^= (~a8) & a9; a8 ^= (~a9) & r0; a9 ^= (~r0) & r1;
                    r0 = a10; r1 = a11;
                    a10 ^= (~a11) & a12; a11 ^= (~a12) & a13; a12 ^= (~a13) & a14; a13 ^= (~a14) & r0; a14 ^= (~r0) & r1;
                    r0 = a15; r1 = a16;
                    a15 ^= (~a16) & a17; a16 ^= (~a17) & a18; a17 ^= (~a18) & a19; a18 ^= (~a19) & r0; a19 ^= (~r0) & r1;
                    r0 = a20; r1 = a21;
                    a20 ^= (~a21) & a22; a21 ^= (~a22) & a23; a22 ^= (~a23) & a24; a23 ^= (~a24) & r0; a24 ^= (~r0) & r1;
                }

                let c0_f = a0 ^ a5 ^ a10 ^ a15 ^ a20;
                let c1_f = a1 ^ a6 ^ a11 ^ a16 ^ a21;
                let c2_f = a2 ^ a7 ^ a12 ^ a17 ^ a22;
                let c3_f = a3 ^ a8 ^ a13 ^ a18 ^ a23;
                let c4_f = a4 ^ a9 ^ a14 ^ a19 ^ a24;

                let b0_f = a0 ^ (c4_f ^ rol1(c1_f));
                let b1_f = rol_even(a6 ^ (c0_f ^ rol1(c2_f)), 22u);
                let b2_f = rol_odd(a12 ^ (c1_f ^ rol1(c3_f)), 21u);
                let b3_f = rol_odd(a18 ^ (c2_f ^ rol1(c4_f)), 10u);
                let b4_f = rol_even(a24 ^ (c3_f ^ rol1(c0_f)), 7u);

                let o0 = b0_f ^ ((~b1_f) & b2_f) ^ vec2<u32>(0u, 0x80008082u);
                let o1 = b1_f ^ ((~b2_f) & b3_f);
                let o2 = b2_f ^ ((~b3_f) & b4_f);
                let o3 = b3_f ^ ((~b4_f) & b0_f);
                let o4 = b4_f ^ ((~b0_f) & b1_f);

                if (h == 10u) {
                    root = array<vec2<u32>, 5>(o0, o1, o2, o3, o4);
                    break;
                }
                if ((idx & 1u) == 0u) {
                    st[h] = array<vec2<u32>, 5>(o0, o1, o2, o3, o4);
                    break;
                }
                let left = st[h];
                in0 = left[0]; in1 = left[1]; in2 = left[2]; in3 = left[3]; in4 = left[4];
                in5 = o0; in6 = o1; in7 = o2; in8 = o3; in9 = o4;
                in10 = pad1f;
                idx = idx >> 1u;
                h = h + 1u;
            }
        }
        shared_nodes[tid] = root;
    }
    workgroupBarrier();

    var count_in_wg: u32 = 128u;
    for (var step: u32 = 0u; step < params.fold_steps; step = step + 1u) {
        count_in_wg = count_in_wg >> 1u;
        var parent: array<vec2<u32>, 5>;
        if (tid < count_in_wg) {
            let l = tid * 2u;
            let r = l + 1u;
            var s: array<vec2<u32>, 25>;
            let left = shared_nodes[l];
            let right = shared_nodes[r];
            s[0] = left[0];  s[1] = left[1];  s[2] = left[2];  s[3] = left[3];  s[4] = left[4];
            s[5] = right[0]; s[6] = right[1]; s[7] = right[2]; s[8] = right[3]; s[9] = right[4];
            s[10] = pad1f;
            s[16] = pad80;
            keccak_f1600(&s);
            parent = array<vec2<u32>, 5>(s[0], s[1], s[2], s[3], s[4]);
        }
        workgroupBarrier();
        if (tid < count_in_wg) {
            shared_nodes[tid] = parent;
        }
        workgroupBarrier();
    }

    let out_idx = wg_id.x * count_in_wg + tid;
    if (tid < count_in_wg && out_idx < params.out_count) {
        let out_base = out_idx * 10u;
        let root = shared_nodes[tid];
        let w0 = from_interleaved(root[0]);
        let w1 = from_interleaved(root[1]);
        let w2 = from_interleaved(root[2]);
        let w3 = from_interleaved(root[3]);
        let w4 = from_interleaved(root[4]);
        out_nodes[out_base]      = w0.x;
        out_nodes[out_base + 1u] = w0.y;
        out_nodes[out_base + 2u] = w1.x;
        out_nodes[out_base + 3u] = w1.y;
        out_nodes[out_base + 4u] = w2.x;
        out_nodes[out_base + 5u] = w2.y;
        out_nodes[out_base + 6u] = w3.x;
        out_nodes[out_base + 7u] = w3.y;
        out_nodes[out_base + 8u] = w4.x;
        out_nodes[out_base + 9u] = w4.y;
    }
}
