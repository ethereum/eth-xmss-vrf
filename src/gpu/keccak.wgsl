// Shared bit-interleaved Keccak-f[1600] primitives for leanXMSS and leanVRF WGSL shaders.
// Concatenated ahead of `xmss.wgsl`, `xmss_fold.wgsl`, and `vrf.wgsl` in `src/gpu/mod.rs`.
//
// Each 64-bit Keccak lane is stored in bit-interleaved form `vec2<u32>(even_bits, odd_bits)`,
// where `.x` holds bits 0, 2, 4, ..., 62 and `.y` holds bits 1, 3, 5, ..., 63. Every 64-bit
// lane rotation compiles to two 32-bit rotates (only one for `rol1`), with pre-interleaved
// round constants `RC_EVEN` and `RC_ODD`.

const RC_EVEN: array<u32, 24> = array<u32, 24>(
    0x00000001u, 0x00000000u, 0x00000000u, 0x00000000u,
    0x00000001u, 0x00000001u, 0x00000001u, 0x00000001u,
    0x00000000u, 0x00000000u, 0x00000001u, 0x00000000u,
    0x00000001u, 0x00000001u, 0x00000001u, 0x00000001u,
    0x00000000u, 0x00000000u, 0x00000000u, 0x00000000u,
    0x00000001u, 0x00000000u, 0x00000001u, 0x00000000u,
);

const RC_ODD: array<u32, 24> = array<u32, 24>(
    0x00000000u, 0x00000089u, 0x8000008bu, 0x80008080u,
    0x0000008bu, 0x00008000u, 0x80008088u, 0x80000082u,
    0x0000000bu, 0x0000000au, 0x00008082u, 0x00008003u,
    0x0000808bu, 0x8000000bu, 0x8000008au, 0x80000081u,
    0x80000081u, 0x80000008u, 0x00000083u, 0x80008003u,
    0x80008088u, 0x80000088u, 0x00008000u, 0x80008082u,
);

fn split_u32(x_in: u32) -> u32 {
    var x = x_in;
    var t = (x ^ (x >> 1u)) & 0x22222222u; x ^= t ^ (t << 1u);
    t = (x ^ (x >> 2u)) & 0x0c0c0c0cu; x ^= t ^ (t << 2u);
    t = (x ^ (x >> 4u)) & 0x00f000f0u; x ^= t ^ (t << 4u);
    t = (x ^ (x >> 8u)) & 0x0000ff00u; x ^= t ^ (t << 8u);
    return x;
}

fn unsplit_u32(x_in: u32) -> u32 {
    var x = x_in;
    var t = (x ^ (x >> 8u)) & 0x0000ff00u; x ^= t ^ (t << 8u);
    t = (x ^ (x >> 4u)) & 0x00f000f0u; x ^= t ^ (t << 4u);
    t = (x ^ (x >> 2u)) & 0x0c0c0c0cu; x ^= t ^ (t << 2u);
    t = (x ^ (x >> 1u)) & 0x22222222u; x ^= t ^ (t << 1u);
    return x;
}

fn to_interleaved(lo: u32, hi: u32) -> vec2<u32> {
    let a = split_u32(lo);
    let b = split_u32(hi);
    return vec2<u32>(
        (a & 0x0000ffffu) | (b << 16u),
        (a >> 16u) | (b & 0xffff0000u),
    );
}

fn to_interleaved_lo(lo: u32) -> vec2<u32> {
    let a = split_u32(lo);
    return vec2<u32>(a & 0x0000ffffu, a >> 16u);
}

fn to_interleaved_hi(hi: u32) -> vec2<u32> {
    let b = split_u32(hi);
    return vec2<u32>(b << 16u, b & 0xffff0000u);
}

fn from_interleaved(v: vec2<u32>) -> vec2<u32> {
    let a = (v.x & 0x0000ffffu) | (v.y << 16u);
    let b = (v.x >> 16u) | (v.y & 0xffff0000u);
    return vec2<u32>(unsplit_u32(a), unsplit_u32(b));
}

fn rol1(v: vec2<u32>) -> vec2<u32> {
    return vec2<u32>((v.y << 1u) | (v.y >> 31u), v.x);
}

fn rol_even(v: vec2<u32>, k: u32) -> vec2<u32> {
    let s = 32u - k;
    return vec2<u32>((v.x << k) | (v.x >> s), (v.y << k) | (v.y >> s));
}

fn rol_odd(v: vec2<u32>, k: u32) -> vec2<u32> {
    let k1 = k + 1u;
    let s1 = 31u - k;
    let s = 32u - k;
    return vec2<u32>((v.y << k1) | (v.y >> s1), (v.x << k) | (v.x >> s));
}

// Fully unrolled bit-interleaved Keccak-f[1600] with in-place 24-cycle Rho+Pi and 2-temp Chi.
fn keccak_f1600(s: ptr<function, array<vec2<u32>, 25>>) {
    var a0 = (*s)[0];   var a1 = (*s)[1];   var a2 = (*s)[2];   var a3 = (*s)[3];   var a4 = (*s)[4];
    var a5 = (*s)[5];   var a6 = (*s)[6];   var a7 = (*s)[7];   var a8 = (*s)[8];   var a9 = (*s)[9];
    var a10 = (*s)[10]; var a11 = (*s)[11]; var a12 = (*s)[12]; var a13 = (*s)[13]; var a14 = (*s)[14];
    var a15 = (*s)[15]; var a16 = (*s)[16]; var a17 = (*s)[17]; var a18 = (*s)[18]; var a19 = (*s)[19];
    var a20 = (*s)[20]; var a21 = (*s)[21]; var a22 = (*s)[22]; var a23 = (*s)[23]; var a24 = (*s)[24];

    for (var round: u32 = 0u; round < 24u; round = round + 1u) {
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        var d = c4 ^ rol1(c1);
        a0 ^= d; a5 ^= d; a10 ^= d; a15 ^= d; a20 ^= d;
        d = c0 ^ rol1(c2);
        a1 ^= d; a6 ^= d; a11 ^= d; a16 ^= d; a21 ^= d;
        d = c1 ^ rol1(c3);
        a2 ^= d; a7 ^= d; a12 ^= d; a17 ^= d; a22 ^= d;
        d = c2 ^ rol1(c4);
        a3 ^= d; a8 ^= d; a13 ^= d; a18 ^= d; a23 ^= d;
        d = c3 ^ rol1(c0);
        a4 ^= d; a9 ^= d; a14 ^= d; a19 ^= d; a24 ^= d;

        let t_pi = rol1(a1);
        a1  = rol_even(a6, 22u);
        a6  = rol_even(a9, 10u);
        a9  = rol_odd(a22, 30u);
        a22 = rol_odd(a14, 19u);
        a14 = rol_even(a20, 9u);
        a20 = rol_even(a2, 31u);
        a2  = rol_odd(a12, 21u);
        a12 = rol_odd(a13, 12u);
        a13 = rol_even(a19, 4u);
        a19 = rol_even(a23, 28u);
        a23 = rol_odd(a15, 20u);
        a15 = rol_odd(a4, 13u);
        a4  = rol_even(a24, 7u);
        a24 = rol_even(a21, 1u);
        a21 = rol_odd(a8, 27u);
        a8  = rol_odd(a16, 22u);
        a16 = rol_even(a5, 18u);
        a5  = rol_even(a3, 14u);
        a3  = rol_odd(a18, 10u);
        a18 = rol_odd(a17, 7u);
        a17 = rol_even(a11, 5u);
        a11 = rol_even(a7, 3u);
        a7  = rol_odd(a10, 1u);
        a10 = t_pi;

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

    (*s)[0] = a0;   (*s)[1] = a1;   (*s)[2] = a2;   (*s)[3] = a3;   (*s)[4] = a4;
    (*s)[5] = a5;   (*s)[6] = a6;   (*s)[7] = a7;   (*s)[8] = a8;   (*s)[9] = a9;
    (*s)[10] = a10; (*s)[11] = a11; (*s)[12] = a12; (*s)[13] = a13; (*s)[14] = a14;
    (*s)[15] = a15; (*s)[16] = a16; (*s)[17] = a17; (*s)[18] = a18; (*s)[19] = a19;
    (*s)[20] = a20; (*s)[21] = a21; (*s)[22] = a22; (*s)[23] = a23; (*s)[24] = a24;
}
