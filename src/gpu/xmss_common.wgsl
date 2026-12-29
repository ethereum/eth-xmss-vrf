// Shared leanXMSS WGSL declarations and bit-interleaved Merkle tree helpers concatenated into
// both Pass 1 (`xmss.wgsl`) and Pass 2 (`xmss_fold.wgsl`).

struct Params {
    pp0: u32,
    pp1: u32,
    pp2: u32,
    pp3: u32,
    pp4: u32,
    base_node: u32,
    node_count: u32,
    _pad: u32,
    seed0: u32,
    seed1: u32,
    seed2: u32,
    seed3: u32,
    seed4: u32,
    seed5: u32,
    seed6: u32,
    seed7: u32,
}

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read_write> out_nodes: array<u32>;

var<private> pp_il0: vec2<u32>;
var<private> pp_il1: vec2<u32>;
var<private> pp_il2: vec2<u32>;

fn bswap32(x: u32) -> u32 {
    return ((x & 0x000000ffu) << 24u)
         | ((x & 0x0000ff00u) << 8u)
         | ((x & 0x00ff0000u) >> 8u)
         | ((x & 0xff000000u) >> 24u);
}

fn init_prefix(typ: u32, keypair: u32, word2: u32, word3: u32) -> array<vec2<u32>, 25> {
    var s: array<vec2<u32>, 25>;
    s[0] = pp_il0;
    s[1] = pp_il1;
    s[2] = pp_il2;
    let kp = bswap32(keypair);
    let w2 = bswap32(word2);
    let w3 = bswap32(word3);
    s[3] = to_interleaved_hi((typ << 8u) | (kp << 16u));
    s[4] = to_interleaved((kp >> 16u) | (w2 << 16u), (w2 >> 16u) | (w3 << 16u));
    s[5] = to_interleaved_lo(w3 >> 16u);
    return s;
}

fn digest_from_state(s: ptr<function, array<vec2<u32>, 25>>) -> array<vec2<u32>, 3> {
    return array<vec2<u32>, 3>((*s)[0], (*s)[1], (*s)[2] & vec2<u32>(0x0000ffffu));
}

fn tree_node(
    level: u32,
    j: u32,
    left: array<vec2<u32>, 3>,
    right: array<vec2<u32>, 3>,
) -> array<vec2<u32>, 3> {
    var s = init_prefix(2u, 0u, level, j);
    s[5]  |= left[0] << vec2<u32>(8u);
    s[6]   = (left[0] >> vec2<u32>(24u)) | (left[1] << vec2<u32>(8u));
    s[7]   = (left[1] >> vec2<u32>(24u)) | (left[2] << vec2<u32>(8u)) | (right[0] << vec2<u32>(24u));
    s[8]   = (right[0] >> vec2<u32>(8u)) | (right[1] << vec2<u32>(24u));
    s[9]   = (right[1] >> vec2<u32>(8u)) | (right[2] << vec2<u32>(24u));
    s[10]  = (right[2] >> vec2<u32>(8u)) | vec2<u32>(0x00000100u, 0u);
    s[16]  = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&s);
    return digest_from_state(&s);
}
