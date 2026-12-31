// Consume one of the 17 lanes of a Keccak rate block. A zero input squeezes
// the old lane. Constant indices avoid spilling the two states to local memory.
fn rate_lane(s: ptr<function, array<vec2<u32>, 25>>, pos: ptr<function, u32>, v: vec2<u32>) -> vec2<u32> {
    var out: vec2<u32>;
    switch *pos {
        case 0u: { out = (*s)[0]; (*s)[0] ^= v; }
        case 1u: { out = (*s)[1]; (*s)[1] ^= v; }
        case 2u: { out = (*s)[2]; (*s)[2] ^= v; }
        case 3u: { out = (*s)[3]; (*s)[3] ^= v; }
        case 4u: { out = (*s)[4]; (*s)[4] ^= v; }
        case 5u: { out = (*s)[5]; (*s)[5] ^= v; }
        case 6u: { out = (*s)[6]; (*s)[6] ^= v; }
        case 7u: { out = (*s)[7]; (*s)[7] ^= v; }
        case 8u: { out = (*s)[8]; (*s)[8] ^= v; }
        case 9u: { out = (*s)[9]; (*s)[9] ^= v; }
        case 10u: { out = (*s)[10]; (*s)[10] ^= v; }
        case 11u: { out = (*s)[11]; (*s)[11] ^= v; }
        case 12u: { out = (*s)[12]; (*s)[12] ^= v; }
        case 13u: { out = (*s)[13]; (*s)[13] ^= v; }
        case 14u: { out = (*s)[14]; (*s)[14] ^= v; }
        case 15u: { out = (*s)[15]; (*s)[15] ^= v; }
        default: { out = (*s)[16]; (*s)[16] ^= v; }
    }
    *pos += 1u;
    if (*pos == 17u) {
        keccak_f1600(s);
        *pos = 0u;
    }
    return out;
}

// Absorb all complete lanes and return the last two bytes for the final block.
fn absorb_chains(
    prf: ptr<function, array<vec2<u32>, 25>>, pk: ptr<function, array<vec2<u32>, 25>>,
    s3_chain: vec2<u32>, s4_kp: vec2<u32>,
) -> vec2<u32> {
    var prf_pos = 0u;

    // The 42-byte prefix fills five lanes and the first two bytes of the sixth.
    var pk_pos = 5u;
    var carry = vec2<u32>(0u);
    var next_half = vec2<u32>(0u);
    let half = vec2<u32>(16u);
    let two_bytes = vec2<u32>(8u);
    let six_bytes = vec2<u32>(24u);
    let mask = vec2<u32>(0xffffu);

    for (var i = 0u; i < 80u; i++) {
        let a = rate_lane(prf, &prf_pos, vec2<u32>(0u));
        let b = rate_lane(prf, &prf_pos, vec2<u32>(0u));

        // Save the upper half of the third lane for the odd chain.
        var input: array<vec2<u32>, 3>;
        if ((i & 1u) == 0u) {
            let c = rate_lane(prf, &prf_pos, vec2<u32>(0u));
            input = array<vec2<u32>, 3>(a, b, c & mask);
            next_half = c >> half;
        } else {
            input = array<vec2<u32>, 3>(next_half | (a << half), (a >> half) | (b << half), b >> half);
        }

        let v = advance_chain(s3_chain, s4_kp, i, input);

        // Two prefix bytes precede the chain values. Carry six bytes after
        // the even chain and two after the odd one (four bits per u32 per byte).
        if ((i & 1u) == 0u) {
            rate_lane(pk, &pk_pos, carry | (v[0] << two_bytes));
            rate_lane(pk, &pk_pos, (v[0] >> six_bytes) | (v[1] << two_bytes));
            carry = (v[1] >> six_bytes) | (v[2] << two_bytes);
        } else {
            rate_lane(pk, &pk_pos, carry | (v[0] << six_bytes));
            rate_lane(pk, &pk_pos, (v[0] >> two_bytes) | (v[1] << six_bytes));
            rate_lane(pk, &pk_pos, (v[1] >> two_bytes) | (v[2] << six_bytes));
            carry = v[2] >> two_bytes;
        }
    }
    return carry;
}
