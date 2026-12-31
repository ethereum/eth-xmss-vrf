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
