// The WOTS+C chain step always hashes one Keccak block and takes 20 output bytes.
fn chain_step(
    in3: vec2<u32>, in4: vec2<u32>, s5_step: vec2<u32>, val: array<vec2<u32>, 3>,
) -> array<vec2<u32>, 3> {
    // In round 0 only lanes 0..7 and the padding bit in lane 16 are nonzero inputs.
    let in5 = s5_step | (val[0] << vec2<u32>(8u));
    let in6 = (val[0] >> vec2<u32>(24u)) | (val[1] << vec2<u32>(8u));
    let in7 = (val[1] >> vec2<u32>(24u)) | (val[2] << vec2<u32>(8u)) | vec2<u32>(0x01000000u, 0u);
    let pad80 = vec2<u32>(0u, 0x80000000u);
    let c0_0 = pp_il0 ^ in5;
    let c1_0 = pp_il1 ^ in6 ^ pad80;
    let c2_0 = pp_il2 ^ in7;
    let c3_0 = in3;
    let c4_0 = in4;

    let d0_0 = c4_0 ^ rol1(c1_0);
    let d1_0 = c0_0 ^ rol1(c2_0);
    let d2_0 = c1_0 ^ rol1(c3_0);
    let d3_0 = c2_0 ^ rol1(c4_0);
    let d4_0 = c3_0 ^ rol1(c0_0);

    var a0  = pp_il0 ^ d0_0;
    var a10 = rol1(pp_il1 ^ d1_0);
    var a20 = rol_even(pp_il2 ^ d2_0, 31u);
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

    // Carry Theta parities so their XORs can overlap Chi. One round per loop reduces register use.
    var c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
    var c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
    var c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
    var c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
    var c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
    for (var round: u32 = 1u; round < 23u; round++) {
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
        a0 = (a0 ^ vec2<u32>(RC_EVEN[round], RC_ODD[round])) ^ ((~a1) & a2);
        a1 ^= (~a2) & a3; a2 ^= (~a3) & a4; a3 ^= (~a4) & r0; a4 ^= (~r0) & r1;
        r0 = a5; r1 = a6;
        a5 ^= (~a6) & a7; a6 ^= (~a7) & a8; a7 ^= (~a8) & a9; a8 ^= (~a9) & r0; a9 ^= (~r0) & r1;
        r0 = a10; r1 = a11;
        a10 ^= (~a11) & a12; a11 ^= (~a12) & a13; a12 ^= (~a13) & a14; a13 ^= (~a14) & r0; a14 ^= (~r0) & r1;
        r0 = a15; r1 = a16;
        a15 ^= (~a16) & a17; a16 ^= (~a17) & a18; a17 ^= (~a18) & a19; a18 ^= (~a19) & r0; a19 ^= (~r0) & r1;
        r0 = a20; r1 = a21;
        a20 ^= (~a21) & a22; a21 ^= (~a22) & a23; a22 ^= (~a23) & a24; a23 ^= (~a24) & r0; a24 ^= (~r0) & r1;

        c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
    }

    // Only the first 20 bytes leave round 23.
    let b0_f = a0 ^ (c4 ^ rol1(c1));
    let b1_f = rol_even(a6 ^ (c0 ^ rol1(c2)), 22u);
    let b2_f = rol_odd(a12 ^ (c1 ^ rol1(c3)), 21u);
    let b3_f = rol_odd(a18 ^ (c2 ^ rol1(c4)), 10u);
    let b4_f = rol_even(a24 ^ (c3 ^ rol1(c0)), 7u);

    return array<vec2<u32>, 3>(
        b0_f ^ ((~b1_f) & b2_f) ^ vec2<u32>(0u, 0x80008082u),
        b1_f ^ ((~b2_f) & b3_f),
        (b2_f ^ ((~b3_f) & b4_f)) & vec2<u32>(0x0000ffffu),
    );
}
