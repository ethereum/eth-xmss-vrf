// leanXMSS GPU key generation shader (WGSL) — bit-interleaved, 2-leaves-per-thread Keccak-f[1600].
//
// Two compute entry points execute in a single command encoder per batch:
// 1. `main` (`@workgroup_size(128)`): each workgroup computes one level-8 subtree (256 WOTS+C
//    leaves, 2 leaves per thread via out-of-line `wots_leaf`) and writes the bit-interleaved
//    level-8 digest (6 u32s) to `out_nodes`.
// 2. `fold_level8_to_13` (`@workgroup_size(64)` in `xmss_fold.wgsl`): each thread folds 32
//    bit-interleaved level-8 digests into one level-13 digest and de-interleaves the final
//    20-byte output to `out_nodes`.

// 128 x 24 B = 3,072 B (well below 16,352 B downlevel workgroup memory limit).
var<workgroup> shared_nodes: array<array<vec2<u32>, 3>, 128>;

var<private> seed_il5: vec2<u32>;
var<private> seed_il6: vec2<u32>;
var<private> seed_il7: vec2<u32>;
var<private> seed_il8: vec2<u32>;
var<private> seed_il9: vec2<u32>;

// Specialized single-block Keccak-256 -> 20-byte digest for WOTS chain steps (90.2% of XMSS work):
// Lanes 8..15 and 17..24 are 0; lane 16 is (0, 0x80000000); only lanes 0, 1, and low half of 2 are output.
fn keccak_chain_digest(
    in0: vec2<u32>, in1: vec2<u32>, in2: vec2<u32>, in3: vec2<u32>,
    in4: vec2<u32>, in5: vec2<u32>, in6: vec2<u32>, in7: vec2<u32>,
) -> array<vec2<u32>, 3> {
    let pad80 = vec2<u32>(0u, 0x80000000u);
    let c0_0 = in0 ^ in5;
    let c1_0 = in1 ^ in6 ^ pad80;
    let c2_0 = in2 ^ in7;
    let c3_0 = in3;
    let c4_0 = in4;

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
    var a21 = rol_odd(d3_0, 27u);
    var a6  = rol_even(d4_0, 10u);

    var a7  = rol_odd(d0_0, 1u);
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

    // Rounds 1..22 (2-round unrolled, in-place Rho+Pi, 2-temp Chi)
    for (var round: u32 = 1u; round < 23u; round = round + 2u) {
        {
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
        {
            let round1 = round + 1u;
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
            a0 ^= ((~a1) & a2) ^ vec2<u32>(RC_EVEN[round1], RC_ODD[round1]);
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

    return array<vec2<u32>, 3>(
        b0_f ^ ((~b1_f) & b2_f) ^ vec2<u32>(0u, 0x80008082u),
        b1_f ^ ((~b2_f) & b3_f),
        (b2_f ^ ((~b3_f) & b4_f)) & vec2<u32>(0x0000ffffu),
    );
}

fn xor_half(s: ptr<function, array<vec2<u32>, 25>>, h: u32, val: vec2<u32>) {
    let hi = val << vec2<u32>(16u);
    switch (h) {
        case 0u:  { (*s)[0]  ^= val; } case 1u:  { (*s)[0]  ^= hi; }
        case 2u:  { (*s)[1]  ^= val; } case 3u:  { (*s)[1]  ^= hi; }
        case 4u:  { (*s)[2]  ^= val; } case 5u:  { (*s)[2]  ^= hi; }
        case 6u:  { (*s)[3]  ^= val; } case 7u:  { (*s)[3]  ^= hi; }
        case 8u:  { (*s)[4]  ^= val; } case 9u:  { (*s)[4]  ^= hi; }
        case 10u: { (*s)[5]  ^= val; } case 11u: { (*s)[5]  ^= hi; }
        case 12u: { (*s)[6]  ^= val; } case 13u: { (*s)[6]  ^= hi; }
        case 14u: { (*s)[7]  ^= val; } case 15u: { (*s)[7]  ^= hi; }
        case 16u: { (*s)[8]  ^= val; } case 17u: { (*s)[8]  ^= hi; }
        case 18u: { (*s)[9]  ^= val; } case 19u: { (*s)[9]  ^= hi; }
        case 20u: { (*s)[10] ^= val; } case 21u: { (*s)[10] ^= hi; }
        case 22u: { (*s)[11] ^= val; } case 23u: { (*s)[11] ^= hi; }
        case 24u: { (*s)[12] ^= val; } case 25u: { (*s)[12] ^= hi; }
        case 26u: { (*s)[13] ^= val; } case 27u: { (*s)[13] ^= hi; }
        case 28u: { (*s)[14] ^= val; } case 29u: { (*s)[14] ^= hi; }
        case 30u: { (*s)[15] ^= val; } case 31u: { (*s)[15] ^= hi; }
        case 32u: { (*s)[16] ^= val; } default:  { (*s)[16] ^= hi; }
    }
}

fn read_half(s: ptr<function, array<vec2<u32>, 25>>, h: u32) -> vec2<u32> {
    let m = vec2<u32>(0x0000ffffu);
    let sh = vec2<u32>(16u);
    switch (h) {
        case 0u:  { return (*s)[0]  & m; } case 1u:  { return (*s)[0]  >> sh; }
        case 2u:  { return (*s)[1]  & m; } case 3u:  { return (*s)[1]  >> sh; }
        case 4u:  { return (*s)[2]  & m; } case 5u:  { return (*s)[2]  >> sh; }
        case 6u:  { return (*s)[3]  & m; } case 7u:  { return (*s)[3]  >> sh; }
        case 8u:  { return (*s)[4]  & m; } case 9u:  { return (*s)[4]  >> sh; }
        case 10u: { return (*s)[5]  & m; } case 11u: { return (*s)[5]  >> sh; }
        case 12u: { return (*s)[6]  & m; } case 13u: { return (*s)[6]  >> sh; }
        case 14u: { return (*s)[7]  & m; } case 15u: { return (*s)[7]  >> sh; }
        case 16u: { return (*s)[8]  & m; } case 17u: { return (*s)[8]  >> sh; }
        case 18u: { return (*s)[9]  & m; } case 19u: { return (*s)[9]  >> sh; }
        case 20u: { return (*s)[10] & m; } case 21u: { return (*s)[10] >> sh; }
        case 22u: { return (*s)[11] & m; } case 23u: { return (*s)[11] >> sh; }
        case 24u: { return (*s)[12] & m; } case 25u: { return (*s)[12] >> sh; }
        case 26u: { return (*s)[13] & m; } case 27u: { return (*s)[13] >> sh; }
        case 28u: { return (*s)[14] & m; } case 29u: { return (*s)[14] >> sh; }
        case 30u: { return (*s)[15] & m; } case 31u: { return (*s)[15] >> sh; }
        case 32u: { return (*s)[16] & m; } default:  { return (*s)[16] >> sh; }
    }
}

fn squeeze_half(prf: ptr<function, array<vec2<u32>, 25>>, prf_word: ptr<function, u32>) -> vec2<u32> {
    if (*prf_word == 34u) {
        keccak_f1600(prf);
        *prf_word = 0u;
    }
    let out = read_half(prf, *prf_word);
    *prf_word = *prf_word + 1u;
    return out;
}

fn absorb_half_shifted(
    pk: ptr<function, array<vec2<u32>, 25>>,
    pk_word: ptr<function, u32>,
    hw: vec2<u32>,
) {
    xor_half(pk, *pk_word, (hw & vec2<u32>(0x000000ffu)) << vec2<u32>(8u));
    *pk_word = *pk_word + 1u;
    if (*pk_word == 34u) {
        keccak_f1600(pk);
        *pk_word = 0u;
    }
    xor_half(pk, *pk_word, hw >> vec2<u32>(8u));
}

fn wots_leaf(e: u32) -> array<vec2<u32>, 3> {
    let kp = bswap32(e);
    let s3_chain = to_interleaved_hi(kp << 16u);
    let s4_kp = to_interleaved_lo(kp >> 16u);

    var prf: array<vec2<u32>, 25>;
    prf[0] = pp_il0;
    prf[1] = pp_il1;
    prf[2] = pp_il2;
    prf[3] = to_interleaved_hi((5u << 8u) | (kp << 16u));
    prf[4] = s4_kp;
    prf[5] = seed_il5;
    prf[6] = seed_il6;
    prf[7] = seed_il7;
    prf[8] = seed_il8;
    prf[9] = seed_il9;
    prf[16] = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&prf);
    var prf_word: u32 = 0u;

    var pk: array<vec2<u32>, 25>;
    pk[0] = pp_il0;
    pk[1] = pp_il1;
    pk[2] = pp_il2;
    pk[3] = to_interleaved_hi((1u << 8u) | (kp << 16u));
    pk[4] = s4_kp;
    var pk_word: u32 = 10u;

    for (var i: u32 = 0u; i < 80u; i = i + 1u) {
        let h0 = squeeze_half(&prf, &prf_word);
        let h1 = squeeze_half(&prf, &prf_word);
        let h2 = squeeze_half(&prf, &prf_word);
        let h3 = squeeze_half(&prf, &prf_word);
        let h4 = squeeze_half(&prf, &prf_word);

        let s4_chain = s4_kp | to_interleaved_hi(i << 8u);
        var val = array<vec2<u32>, 3>(h0 | (h1 << vec2<u32>(16u)), h2 | (h3 << vec2<u32>(16u)), h4);

        for (var step: u32 = 0u; step < 3u; step = step + 1u) {
            var s5_step = vec2<u32>(0u, 0u);
            if (step == 1u) {
                s5_step = vec2<u32>(0x00000010u, 0u);
            } else if (step == 2u) {
                s5_step = vec2<u32>(0u, 0x00000010u);
            }
            val = keccak_chain_digest(
                pp_il0, pp_il1, pp_il2, s3_chain, s4_chain,
                s5_step | (val[0] << vec2<u32>(8u)),
                (val[0] >> vec2<u32>(24u)) | (val[1] << vec2<u32>(8u)),
                (val[1] >> vec2<u32>(24u)) | (val[2] << vec2<u32>(8u)) | vec2<u32>(0x01000000u, 0u),
            );
        }

        let m = vec2<u32>(0x0000ffffu);
        let sh = vec2<u32>(16u);
        absorb_half_shifted(&pk, &pk_word, val[0] & m);
        absorb_half_shifted(&pk, &pk_word, val[0] >> sh);
        absorb_half_shifted(&pk, &pk_word, val[1] & m);
        absorb_half_shifted(&pk, &pk_word, val[1] >> sh);
        absorb_half_shifted(&pk, &pk_word, val[2]);
    }

    xor_half(&pk, pk_word, vec2<u32>(0x00000100u, 0u));
    pk[16].y ^= 0x80000000u;
    keccak_f1600(&pk);
    return digest_from_state(&pk);
}

// Pass 1: 1 workgroup of 128 threads = 1 level-8 subtree (256 leaves, 2 leaves per thread).
// Writes bit-interleaved level-8 digest (6 u32s) to `out_nodes[wg_id.x * 6 .. +6]`.
@compute @workgroup_size(128)
fn main(
    @builtin(workgroup_id) wg_id: vec3<u32>,
    @builtin(local_invocation_id) local_id: vec3<u32>,
) {
    let local_wg = wg_id.x;
    if (local_wg >= (params.node_count << 5u)) {
        return;
    }
    pp_il0 = to_interleaved(params.pp0, params.pp1);
    pp_il1 = to_interleaved(params.pp2, params.pp3);
    pp_il2 = to_interleaved_lo(params.pp4);
    seed_il5 = to_interleaved(params.seed0 << 16u, (params.seed0 >> 16u) | (params.seed1 << 16u));
    seed_il6 = to_interleaved((params.seed1 >> 16u) | (params.seed2 << 16u), (params.seed2 >> 16u) | (params.seed3 << 16u));
    seed_il7 = to_interleaved((params.seed3 >> 16u) | (params.seed4 << 16u), (params.seed4 >> 16u) | (params.seed5 << 16u));
    seed_il8 = to_interleaved((params.seed5 >> 16u) | (params.seed6 << 16u), (params.seed6 >> 16u) | (params.seed7 << 16u));
    seed_il9 = to_interleaved((params.seed7 >> 16u) | 0x001f0000u, 0u);

    let tid = local_id.x;
    let node8_idx = (params.base_node << 5u) + local_wg;
    let leaf_base = (node8_idx << 8u) + (tid << 1u);
    let lv1_idx = (node8_idx << 7u) + tid;

    let l0 = wots_leaf(leaf_base);
    let l1 = wots_leaf(leaf_base + 1u);
    shared_nodes[tid] = tree_node(1u, lv1_idx, l0, l1);
    workgroupBarrier();

    var stride: u32 = 64u;
    for (var level: u32 = 2u; level <= 8u; level = level + 1u) {
        var parent: array<vec2<u32>, 3>;
        if (tid < stride) {
            let left = shared_nodes[tid * 2u];
            let right = shared_nodes[tid * 2u + 1u];
            let idx = (node8_idx << (8u - level)) + tid;
            parent = tree_node(level, idx, left, right);
        }
        workgroupBarrier();
        if (tid < stride) {
            shared_nodes[tid] = parent;
        }
        workgroupBarrier();
        stride = stride >> 1u;
    }

    if (tid == 0u) {
        let root = shared_nodes[0];
        let out_base = local_wg * 6u;
        out_nodes[out_base]      = root[0].x;
        out_nodes[out_base + 1u] = root[0].y;
        out_nodes[out_base + 2u] = root[1].x;
        out_nodes[out_base + 3u] = root[1].y;
        out_nodes[out_base + 4u] = root[2].x;
        out_nodes[out_base + 5u] = root[2].y;
    }
}
