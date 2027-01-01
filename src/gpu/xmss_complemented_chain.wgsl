fn keccak_f1600(s: ptr<function, array<vec2<u32>, 25>>) {
    permute(s, false);
}

// The WOTS+C chain step always hashes one Keccak block and takes 20 output bytes.
fn chain_step(
    in3: vec2<u32>, in4: vec2<u32>, s5_step: vec2<u32>, val: array<vec2<u32>, 3>,
) -> array<vec2<u32>, 3> {
    // In round 0 only lanes 0..7 and the padding bit in lane 16 are nonzero inputs.
    let in5 = s5_step | (val[0] << vec2<u32>(8u));
    let in6 = (val[0] >> vec2<u32>(24u)) | (val[1] << vec2<u32>(8u));
    let in7 = (val[1] >> vec2<u32>(24u)) | (val[2] << vec2<u32>(8u)) | vec2<u32>(0x01000000u, 0u);
    var s: array<vec2<u32>, 25>;
    s[0] = pp_il0; s[1] = pp_il1; s[2] = pp_il2; s[3] = in3; s[4] = in4;
    s[5] = in5; s[6] = in6; s[7] = in7;
    s[16] = vec2<u32>(0u, 0x80000000u);
    permute(&s, true);
    return digest_from_state(&s);
}
