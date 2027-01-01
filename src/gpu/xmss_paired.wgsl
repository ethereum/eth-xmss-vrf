// Some DX12 compilers handle indexed access better than a 17-way switch.
// Both schedules consume the same rate lanes, wrapping after 136 bytes.
fn rate_lane(s: ptr<function, array<vec2<u32>, 25>>, pos: ptr<function, u32>, v: vec2<u32>) -> vec2<u32> {
    let out = (*s)[*pos];
    (*s)[*pos] ^= v;
    *pos += 1u;
    if (*pos == 17u) {
        keccak_f1600(s);
        *pos = 0u;
    }
    return out;
}

// Two consecutive 20-byte chain inputs use five lanes. The middle lane
// straddles the inputs. Advance both chains before absorbing either result.
fn absorb_chains(
    prf: ptr<function, array<vec2<u32>, 25>>, pk: ptr<function, array<vec2<u32>, 25>>,
    s3_chain: vec2<u32>, s4_kp: vec2<u32>,
) -> vec2<u32> {
    var prf_pos = 0u;

    // The 42-byte prefix fills five lanes and the first two bytes of the sixth.
    var pk_pos = 5u;
    var carry = vec2<u32>(0u);
    let half = vec2<u32>(16u);
    let two_bytes = vec2<u32>(8u);
    let six_bytes = vec2<u32>(24u);
    let mask = vec2<u32>(0xffffu);

    for (var i = 0u; i < 80u; i += 2u) {
        let a = rate_lane(prf, &prf_pos, vec2<u32>(0u));
        let b = rate_lane(prf, &prf_pos, vec2<u32>(0u));
        let c = rate_lane(prf, &prf_pos, vec2<u32>(0u));
        let even = advance_chain(s3_chain, s4_kp, i, array<vec2<u32>, 3>(a, b, c & mask));
        let d = rate_lane(prf, &prf_pos, vec2<u32>(0u));
        let last = rate_lane(prf, &prf_pos, vec2<u32>(0u));
        let odd = advance_chain(s3_chain, s4_kp, i + 1u, array<vec2<u32>, 3>(
            (c >> half) | (d << half), (d >> half) | (last << half), last >> half));

        // The 42-byte prefix offsets the even and odd outputs by two and six bytes.
        rate_lane(pk, &pk_pos, carry | (even[0] << two_bytes));
        rate_lane(pk, &pk_pos, (even[0] >> six_bytes) | (even[1] << two_bytes));
        carry = (even[1] >> six_bytes) | (even[2] << two_bytes);
        rate_lane(pk, &pk_pos, carry | (odd[0] << six_bytes));
        rate_lane(pk, &pk_pos, (odd[0] >> two_bytes) | (odd[1] << six_bytes));
        rate_lane(pk, &pk_pos, (odd[1] >> two_bytes) | (odd[2] << six_bytes));
        carry = odd[2] >> two_bytes;
    }
    return carry;
}
