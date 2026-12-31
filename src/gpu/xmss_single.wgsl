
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
