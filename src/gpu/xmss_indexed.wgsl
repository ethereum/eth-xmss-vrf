// Give the Metal compiler one indexed load for both halves of Iota. Keep
// this table at module scope and derive it from the shared round constants.
const RC_PAIR = array(
    vec2u(RC_EVEN[0], RC_ODD[0]), vec2u(RC_EVEN[1], RC_ODD[1]),
    vec2u(RC_EVEN[2], RC_ODD[2]), vec2u(RC_EVEN[3], RC_ODD[3]),
    vec2u(RC_EVEN[4], RC_ODD[4]), vec2u(RC_EVEN[5], RC_ODD[5]),
    vec2u(RC_EVEN[6], RC_ODD[6]), vec2u(RC_EVEN[7], RC_ODD[7]),
    vec2u(RC_EVEN[8], RC_ODD[8]), vec2u(RC_EVEN[9], RC_ODD[9]),
    vec2u(RC_EVEN[10], RC_ODD[10]), vec2u(RC_EVEN[11], RC_ODD[11]),
    vec2u(RC_EVEN[12], RC_ODD[12]), vec2u(RC_EVEN[13], RC_ODD[13]),
    vec2u(RC_EVEN[14], RC_ODD[14]), vec2u(RC_EVEN[15], RC_ODD[15]),
    vec2u(RC_EVEN[16], RC_ODD[16]), vec2u(RC_EVEN[17], RC_ODD[17]),
    vec2u(RC_EVEN[18], RC_ODD[18]), vec2u(RC_EVEN[19], RC_ODD[19]),
    vec2u(RC_EVEN[20], RC_ODD[20]), vec2u(RC_EVEN[21], RC_ODD[21]),
    vec2u(RC_EVEN[22], RC_ODD[22]), vec2u(RC_EVEN[23], RC_ODD[23]),
);

fn round_constant(i: u32) -> vec2<u32> {
    return RC_PAIR[i];
}

// On Metal a single chain per iteration benefits from direct rate indexing.
// Squeeze the old lane, absorb its replacement and wrap after 136 bytes.
fn rate_lane(s: ptr<function, array<vec2<u32>, 25>>, pos: ptr<function, u32>, v: vec2<u32>) -> vec2<u32> {
    let lane = (*s)[*pos];
    (*s)[*pos] ^= v;
    *pos = (*pos + 1u) % 17u;
    if (*pos == 0u) {
        keccak_f1600(s);
    }
    return lane;
}

// Keep the Metal variant separate so existing shader sources and cache keys stay unchanged.
// Keccak team's lane complementing transform, Implementation Overview, section 2.2.
// https://keccak.team/files/Keccak-implementation-3.2.pdf#page=14
// Complement lanes 1, 2, 8, 12, 17 and 20 at round boundaries. The modified
// Chi uses fewer NOTs on drivers that emit a separate instruction for each.
// All callers use ordinary lanes. Only the chain caller needs a partial output.
fn permute(s: ptr<function, array<vec2<u32>, 25>>, chain: bool) {
    var a0 = (*s)[0];   var a1 = (*s)[1];   var a2 = (*s)[2];   var a3 = (*s)[3];   var a4 = (*s)[4];
    var a5 = (*s)[5];   var a6 = (*s)[6];   var a7 = (*s)[7];   var a8 = (*s)[8];   var a9 = (*s)[9];
    var a10 = (*s)[10]; var a11 = (*s)[11]; var a12 = (*s)[12]; var a13 = (*s)[13]; var a14 = (*s)[14];
    var a15 = (*s)[15]; var a16 = (*s)[16]; var a17 = (*s)[17]; var a18 = (*s)[18]; var a19 = (*s)[19];
    var a20 = (*s)[20]; var a21 = (*s)[21]; var a22 = (*s)[22]; var a23 = (*s)[23]; var a24 = (*s)[24];

    a1 = ~a1; a2 = ~a2; a8 = ~a8; a12 = ~a12; a17 = ~a17; a20 = ~a20;
    for (var round: u32 = 0u; round < select(24u, 23u, chain); round++) {
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        // Apply Theta during the Rho/Pi cycle. Keep the two column parities
        // and the input lane in one expression so a driver can use a three-way XOR.
        a0 = rol1(c1) ^ (c4 ^ a0);
        let t_pi = rol1(rol1(c2) ^ (c0 ^ a1));
        a1  = rol_even(rol1(c2) ^ (c0 ^ a6), 22u);
        a6  = rol_even(rol1(c0) ^ (c3 ^ a9), 10u);
        a9  = rol_odd(rol1(c3) ^ (c1 ^ a22), 30u);
        a22 = rol_odd(rol1(c0) ^ (c3 ^ a14), 19u);
        a14 = rol_even(rol1(c1) ^ (c4 ^ a20), 9u);
        a20 = rol_even(rol1(c3) ^ (c1 ^ a2), 31u);
        a2  = rol_odd(rol1(c3) ^ (c1 ^ a12), 21u);
        a12 = rol_odd(rol1(c4) ^ (c2 ^ a13), 12u);
        a13 = rol_even(rol1(c0) ^ (c3 ^ a19), 4u);
        a19 = rol_even(rol1(c4) ^ (c2 ^ a23), 28u);
        a23 = rol_odd(rol1(c1) ^ (c4 ^ a15), 20u);
        a15 = rol_odd(rol1(c0) ^ (c3 ^ a4), 13u);
        a4  = rol_even(rol1(c0) ^ (c3 ^ a24), 7u);
        a24 = rol_even(rol1(c2) ^ (c0 ^ a21), 1u);
        a21 = rol_odd(rol1(c4) ^ (c2 ^ a8), 27u);
        a8  = rol_odd(rol1(c2) ^ (c0 ^ a16), 22u);
        a16 = rol_even(rol1(c1) ^ (c4 ^ a5), 18u);
        a5  = rol_even(rol1(c4) ^ (c2 ^ a3), 14u);
        a3  = rol_odd(rol1(c4) ^ (c2 ^ a18), 10u);
        a18 = rol_odd(rol1(c3) ^ (c1 ^ a17), 7u);
        a17 = rol_even(rol1(c2) ^ (c0 ^ a11), 5u);
        a11 = rol_even(rol1(c3) ^ (c1 ^ a7), 3u);
        a7  = rol_odd(rol1(c1) ^ (c4 ^ a10), 1u);
        a10 = t_pi;

        // Chi restores the complemented lane pattern. Fold Iota into lane 0.
        var r0 = a0; var r1 = a1;
        a0 = (a0 ^ round_constant(round)) ^ (a1 | a2);
        a1 ^= (~a2) | a3; a2 ^= a3 & a4; a3 ^= a4 | r0; a4 ^= r0 & r1;

        r0 = a5; r1 = a6;
        a5 ^= a6 | a7; a6 ^= a7 & a8; a7 ^= a8 | (~a9); a8 ^= a9 | r0; a9 ^= r0 & r1;

        r0 = a10; r1 = a11;
        a10 ^= a11 | a12; a11 ^= a12 & a13; a12 ^= (~a13) & a14; a13 = (~a13) ^ (a14 | r0); a14 ^= r0 & r1;

        r0 = a15; r1 = a16;
        a15 ^= a16 & a17; a16 ^= a17 | a18; a17 ^= (~a18) | a19; a18 = (~a18) ^ (a19 & r0); a19 ^= r0 | r1;

        r0 = a20; r1 = a21;
        a20 ^= (~a21) & a22; a21 = (~a21) ^ (a22 | a23); a22 ^= a23 & a24; a23 ^= a24 | r0; a24 ^= r0 & r1;
    }

    a1 = ~a1; a2 = ~a2; a8 = ~a8; a12 = ~a12; a17 = ~a17; a20 = ~a20;
    if chain {
        // Compute just the first row of Rho/Pi and three Chi outputs in
        // round 23. digest_from_state takes the low 20 bytes from these lanes.
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        let b0 = a0 ^ (c4 ^ rol1(c1));
        let b1 = rol_even(a6 ^ (c0 ^ rol1(c2)), 22u);
        let b2 = rol_odd(a12 ^ (c1 ^ rol1(c3)), 21u);
        let b3 = rol_odd(a18 ^ (c2 ^ rol1(c4)), 10u);
        let b4 = rol_even(a24 ^ (c3 ^ rol1(c0)), 7u);

        (*s)[0] = b0 ^ ((~b1) & b2) ^ vec2<u32>(RC_EVEN[23], RC_ODD[23]);
        (*s)[1] = b1 ^ ((~b2) & b3);
        (*s)[2] = b2 ^ ((~b3) & b4);
        return;
    }

    (*s)[0] = a0;   (*s)[1] = a1;   (*s)[2] = a2;   (*s)[3] = a3;   (*s)[4] = a4;
    (*s)[5] = a5;   (*s)[6] = a6;   (*s)[7] = a7;   (*s)[8] = a8;   (*s)[9] = a9;
    (*s)[10] = a10; (*s)[11] = a11; (*s)[12] = a12; (*s)[13] = a13; (*s)[14] = a14;
    (*s)[15] = a15; (*s)[16] = a16; (*s)[17] = a17; (*s)[18] = a18; (*s)[19] = a19;
    (*s)[20] = a20; (*s)[21] = a21; (*s)[22] = a22; (*s)[23] = a23; (*s)[24] = a24;
}
