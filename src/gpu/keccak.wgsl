// Shared register-resident Keccak-f[1600] permutation for leanXMSS and leanVRF WGSL shaders.
// Concatenated ahead of `xmss.wgsl` / `vrf.wgsl` in `src/gpu/mod.rs`.

const RC_LO: array<u32, 24> = array<u32, 24>(
    0x00000001u, 0x00008082u, 0x0000808au, 0x80008000u,
    0x0000808bu, 0x80000001u, 0x80008081u, 0x00008009u,
    0x0000008au, 0x00000088u, 0x80008009u, 0x8000000au,
    0x8000808bu, 0x0000008bu, 0x00008089u, 0x00008003u,
    0x00008002u, 0x00000080u, 0x0000800au, 0x8000000au,
    0x80008081u, 0x00008080u, 0x80000001u, 0x80008008u,
);

const RC_HI: array<u32, 24> = array<u32, 24>(
    0x00000000u, 0x00000000u, 0x80000000u, 0x80000000u,
    0x00000000u, 0x00000000u, 0x80000000u, 0x80000000u,
    0x00000000u, 0x00000000u, 0x00000000u, 0x00000000u,
    0x00000000u, 0x80000000u, 0x80000000u, 0x80000000u,
    0x80000000u, 0x80000000u, 0x00000000u, 0x80000000u,
    0x80000000u, 0x80000000u, 0x00000000u, 0x80000000u,
);

fn rol_lt32(v: vec2<u32>, r: u32) -> vec2<u32> {
    let s = 32u - r;
    return vec2<u32>((v.x << r) | (v.y >> s), (v.y << r) | (v.x >> s));
}

fn rol_gt32(v: vec2<u32>, r: u32) -> vec2<u32> {
    let r2 = r - 32u;
    let s2 = 32u - r2;
    return vec2<u32>((v.y << r2) | (v.x >> s2), (v.x << r2) | (v.y >> s2));
}

// Fully unrolled Keccak-f[1600] round body: zero dynamic indexing -> 100% register-resident.
fn keccak_f1600(s: ptr<function, array<vec2<u32>, 25>>) {
    var a0 = (*s)[0];   var a1 = (*s)[1];   var a2 = (*s)[2];   var a3 = (*s)[3];   var a4 = (*s)[4];
    var a5 = (*s)[5];   var a6 = (*s)[6];   var a7 = (*s)[7];   var a8 = (*s)[8];   var a9 = (*s)[9];
    var a10 = (*s)[10]; var a11 = (*s)[11]; var a12 = (*s)[12]; var a13 = (*s)[13]; var a14 = (*s)[14];
    var a15 = (*s)[15]; var a16 = (*s)[16]; var a17 = (*s)[17]; var a18 = (*s)[18]; var a19 = (*s)[19];
    var a20 = (*s)[20]; var a21 = (*s)[21]; var a22 = (*s)[22]; var a23 = (*s)[23]; var a24 = (*s)[24];

    for (var round: u32 = 0u; round < 24u; round = round + 1u) {
        // Theta
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        let d0 = c4 ^ rol_lt32(c1, 1u);
        let d1 = c0 ^ rol_lt32(c2, 1u);
        let d2 = c1 ^ rol_lt32(c3, 1u);
        let d3 = c2 ^ rol_lt32(c4, 1u);
        let d4 = c3 ^ rol_lt32(c0, 1u);

        a0 ^= d0;  a5 ^= d0;  a10 ^= d0; a15 ^= d0; a20 ^= d0;
        a1 ^= d1;  a6 ^= d1;  a11 ^= d1; a16 ^= d1; a21 ^= d1;
        a2 ^= d2;  a7 ^= d2;  a12 ^= d2; a17 ^= d2; a22 ^= d2;
        a3 ^= d3;  a8 ^= d3;  a13 ^= d3; a18 ^= d3; a23 ^= d3;
        a4 ^= d4;  a9 ^= d4;  a14 ^= d4; a19 ^= d4; a24 ^= d4;

        // Rho + Pi (combined directly into B0..B24)
        let b0  = a0;
        let b10 = rol_lt32(a1, 1u);
        let b20 = rol_gt32(a2, 62u);
        let b5  = rol_lt32(a3, 28u);
        let b15 = rol_lt32(a4, 27u);

        let b16 = rol_gt32(a5, 36u);
        let b1  = rol_gt32(a6, 44u);
        let b11 = rol_lt32(a7, 6u);
        let b21 = rol_gt32(a8, 55u);
        let b6  = rol_lt32(a9, 20u);

        let b7  = rol_lt32(a10, 3u);
        let b17 = rol_lt32(a11, 10u);
        let b2  = rol_gt32(a12, 43u);
        let b12 = rol_lt32(a13, 25u);
        let b22 = rol_gt32(a14, 39u);

        let b23 = rol_gt32(a15, 41u);
        let b8  = rol_gt32(a16, 45u);
        let b18 = rol_lt32(a17, 15u);
        let b3  = rol_lt32(a18, 21u);
        let b13 = rol_lt32(a19, 8u);

        let b14 = rol_lt32(a20, 18u);
        let b24 = rol_lt32(a21, 2u);
        let b9  = rol_gt32(a22, 61u);
        let b19 = rol_gt32(a23, 56u);
        let b4  = rol_lt32(a24, 14u);

        // Chi + Iota
        a0  = b0  ^ ((~b1)  & b2)  ^ vec2<u32>(RC_LO[round], RC_HI[round]);
        a1  = b1  ^ ((~b2)  & b3);
        a2  = b2  ^ ((~b3)  & b4);
        a3  = b3  ^ ((~b4)  & b0);
        a4  = b4  ^ ((~b0)  & b1);

        a5  = b5  ^ ((~b6)  & b7);
        a6  = b6  ^ ((~b7)  & b8);
        a7  = b7  ^ ((~b8)  & b9);
        a8  = b8  ^ ((~b9)  & b5);
        a9  = b9  ^ ((~b5)  & b6);

        a10 = b10 ^ ((~b11) & b12);
        a11 = b11 ^ ((~b12) & b13);
        a12 = b12 ^ ((~b13) & b14);
        a13 = b13 ^ ((~b14) & b10);
        a14 = b14 ^ ((~b10) & b11);

        a15 = b15 ^ ((~b16) & b17);
        a16 = b16 ^ ((~b17) & b18);
        a17 = b17 ^ ((~b18) & b19);
        a18 = b18 ^ ((~b19) & b15);
        a19 = b19 ^ ((~b15) & b16);

        a20 = b20 ^ ((~b21) & b22);
        a21 = b21 ^ ((~b22) & b23);
        a22 = b22 ^ ((~b23) & b24);
        a23 = b23 ^ ((~b24) & b20);
        a24 = b24 ^ ((~b20) & b21);
    }

    (*s)[0] = a0;   (*s)[1] = a1;   (*s)[2] = a2;   (*s)[3] = a3;   (*s)[4] = a4;
    (*s)[5] = a5;   (*s)[6] = a6;   (*s)[7] = a7;   (*s)[8] = a8;   (*s)[9] = a9;
    (*s)[10] = a10; (*s)[11] = a11; (*s)[12] = a12; (*s)[13] = a13; (*s)[14] = a14;
    (*s)[15] = a15; (*s)[16] = a16; (*s)[17] = a17; (*s)[18] = a18; (*s)[19] = a19;
    (*s)[20] = a20; (*s)[21] = a21; (*s)[22] = a22; (*s)[23] = a23; (*s)[24] = a24;
}
