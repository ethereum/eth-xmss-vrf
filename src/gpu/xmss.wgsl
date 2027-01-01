// leanXMSS GPU key generation shader (WGSL) — bit-interleaved, 2-leaves-per-thread Keccak-f[1600].
//
// Two compute entry points execute in a single command encoder per batch:
// 1. `main` (`@workgroup_size(128)`): each workgroup computes one level-8 subtree (256 WOTS+C
//    leaves, 2 leaves per thread via out-of-line `wots_leaf`) and writes the bit-interleaved
//    level-8 digest (6 u32s) to `out_nodes`.
// 2. `fold_level8_to_13` (`@workgroup_size(64)` in `xmss_fold.wgsl`): each thread folds 32
//    bit-interleaved level-8 digests into one level-13 digest and de-interleaves the final
//    20-byte output to `out_nodes`.

// 128 x 24 B = 3,072 B (well below 16,352 B downlevel workgroup memory limit).
var<workgroup> shared_nodes: array<array<vec2<u32>, 3>, 128>;

var<private> seed_il5: vec2<u32>;
var<private> seed_il6: vec2<u32>;
var<private> seed_il7: vec2<u32>;
var<private> seed_il8: vec2<u32>;
var<private> seed_il9: vec2<u32>;

fn xor_half(s: ptr<function, array<vec2<u32>, 25>>, h: u32, val: vec2<u32>) {
    let hi = val << vec2<u32>(16u);
    switch (h) {
        case 0u:  { (*s)[0]  ^= val; } case 1u:  { (*s)[0]  ^= hi; }
        case 2u:  { (*s)[1]  ^= val; } case 3u:  { (*s)[1]  ^= hi; }
        case 4u:  { (*s)[2]  ^= val; } case 5u:  { (*s)[2]  ^= hi; }
        case 6u:  { (*s)[3]  ^= val; } case 7u:  { (*s)[3]  ^= hi; }
        case 8u:  { (*s)[4]  ^= val; } case 9u:  { (*s)[4]  ^= hi; }
        case 10u: { (*s)[5]  ^= val; } case 11u: { (*s)[5]  ^= hi; }
        case 12u: { (*s)[6]  ^= val; } case 13u: { (*s)[6]  ^= hi; }
        case 14u: { (*s)[7]  ^= val; } case 15u: { (*s)[7]  ^= hi; }
        case 16u: { (*s)[8]  ^= val; } case 17u: { (*s)[8]  ^= hi; }
        case 18u: { (*s)[9]  ^= val; } case 19u: { (*s)[9]  ^= hi; }
        case 20u: { (*s)[10] ^= val; } case 21u: { (*s)[10] ^= hi; }
        case 22u: { (*s)[11] ^= val; } case 23u: { (*s)[11] ^= hi; }
        case 24u: { (*s)[12] ^= val; } case 25u: { (*s)[12] ^= hi; }
        case 26u: { (*s)[13] ^= val; } case 27u: { (*s)[13] ^= hi; }
        case 28u: { (*s)[14] ^= val; } case 29u: { (*s)[14] ^= hi; }
        case 30u: { (*s)[15] ^= val; } case 31u: { (*s)[15] ^= hi; }
        case 32u: { (*s)[16] ^= val; } default:  { (*s)[16] ^= hi; }
    }
}

fn read_half(s: ptr<function, array<vec2<u32>, 25>>, h: u32) -> vec2<u32> {
    let m = vec2<u32>(0x0000ffffu);
    let sh = vec2<u32>(16u);
    switch (h) {
        case 0u:  { return (*s)[0]  & m; } case 1u:  { return (*s)[0]  >> sh; }
        case 2u:  { return (*s)[1]  & m; } case 3u:  { return (*s)[1]  >> sh; }
        case 4u:  { return (*s)[2]  & m; } case 5u:  { return (*s)[2]  >> sh; }
        case 6u:  { return (*s)[3]  & m; } case 7u:  { return (*s)[3]  >> sh; }
        case 8u:  { return (*s)[4]  & m; } case 9u:  { return (*s)[4]  >> sh; }
        case 10u: { return (*s)[5]  & m; } case 11u: { return (*s)[5]  >> sh; }
        case 12u: { return (*s)[6]  & m; } case 13u: { return (*s)[6]  >> sh; }
        case 14u: { return (*s)[7]  & m; } case 15u: { return (*s)[7]  >> sh; }
        case 16u: { return (*s)[8]  & m; } case 17u: { return (*s)[8]  >> sh; }
        case 18u: { return (*s)[9]  & m; } case 19u: { return (*s)[9]  >> sh; }
        case 20u: { return (*s)[10] & m; } case 21u: { return (*s)[10] >> sh; }
        case 22u: { return (*s)[11] & m; } case 23u: { return (*s)[11] >> sh; }
        case 24u: { return (*s)[12] & m; } case 25u: { return (*s)[12] >> sh; }
        case 26u: { return (*s)[13] & m; } case 27u: { return (*s)[13] >> sh; }
        case 28u: { return (*s)[14] & m; } case 29u: { return (*s)[14] >> sh; }
        case 30u: { return (*s)[15] & m; } case 31u: { return (*s)[15] >> sh; }
        case 32u: { return (*s)[16] & m; } default:  { return (*s)[16] >> sh; }
    }
}

fn squeeze_half(prf: ptr<function, array<vec2<u32>, 25>>, prf_word: ptr<function, u32>) -> vec2<u32> {
    if (*prf_word == 34u) {
        keccak_f1600(prf);
        *prf_word = 0u;
    }
    let out = read_half(prf, *prf_word);
    *prf_word = *prf_word + 1u;
    return out;
}

fn absorb_half_shifted(
    pk: ptr<function, array<vec2<u32>, 25>>,
    pk_word: ptr<function, u32>,
    hw: vec2<u32>,
    carry: ptr<function, vec2<u32>>,
) {
    xor_half(pk, *pk_word, *carry | ((hw & vec2<u32>(0x000000ffu)) << vec2<u32>(8u)));
    *pk_word = *pk_word + 1u;
    if (*pk_word == 34u) {
        keccak_f1600(pk);
        *pk_word = 0u;
    }
    *carry = hw >> vec2<u32>(8u);
}

fn wots_leaf(e: u32) -> array<vec2<u32>, 3> {
    let kp = bswap32(e);
    let s3_chain = to_interleaved_hi(kp << 16u);
    let s4_kp = to_interleaved_lo(kp >> 16u);

    var prf: array<vec2<u32>, 25>;
    prf[0] = pp_il0;
    prf[1] = pp_il1;
    prf[2] = pp_il2;
    prf[3] = to_interleaved_hi((5u << 8u) | (kp << 16u));
    prf[4] = s4_kp;
    prf[5] = seed_il5;
    prf[6] = seed_il6;
    prf[7] = seed_il7;
    prf[8] = seed_il8;
    prf[9] = seed_il9;
    prf[16] = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&prf);
    var prf_word: u32 = 0u;

    var pk: array<vec2<u32>, 25>;
    pk[0] = pp_il0;
    pk[1] = pp_il1;
    pk[2] = pp_il2;
    pk[3] = to_interleaved_hi((1u << 8u) | (kp << 16u));
    pk[4] = s4_kp;
    // Combine adjacent shifted halves before touching the sponge.
    var carry = vec2<u32>(0u);
    var pk_word: u32 = 10u;

    for (var i: u32 = 0u; i < 80u; i = i + 1u) {
        let h0 = squeeze_half(&prf, &prf_word);
        let h1 = squeeze_half(&prf, &prf_word);
        let h2 = squeeze_half(&prf, &prf_word);
        let h3 = squeeze_half(&prf, &prf_word);
        let h4 = squeeze_half(&prf, &prf_word);

        let s4_chain = s4_kp | to_interleaved_hi(i << 8u);
        var val = array<vec2<u32>, 3>(h0 | (h1 << vec2<u32>(16u)), h2 | (h3 << vec2<u32>(16u)), h4);

        for (var step: u32 = 0u; step < 3u; step = step + 1u) {
            var s5_step = vec2<u32>(0u, 0u);
            if (step == 1u) {
                s5_step = vec2<u32>(0x00000010u, 0u);
            } else if (step == 2u) {
                s5_step = vec2<u32>(0u, 0x00000010u);
            }
            val = chain_step(s3_chain, s4_chain, s5_step, val);
        }

        let m = vec2<u32>(0x0000ffffu);
        let sh = vec2<u32>(16u);
        absorb_half_shifted(&pk, &pk_word, val[0] & m, &carry);
        absorb_half_shifted(&pk, &pk_word, val[0] >> sh, &carry);
        absorb_half_shifted(&pk, &pk_word, val[1] & m, &carry);
        absorb_half_shifted(&pk, &pk_word, val[1] >> sh, &carry);
        absorb_half_shifted(&pk, &pk_word, val[2], &carry);
    }

    xor_half(&pk, pk_word, carry | vec2<u32>(0x00000100u, 0u));
    pk[16].y ^= 0x80000000u;
    keccak_f1600(&pk);
    return digest_from_state(&pk);
}

// Pass 1: 1 workgroup of 128 threads = 1 level-8 subtree (256 leaves, 2 leaves per thread).
// Writes bit-interleaved level-8 digest (6 u32s) to `out_nodes[wg_id.x * 6 .. +6]`.
@compute @workgroup_size(128)
fn main(
    @builtin(workgroup_id) wg_id: vec3<u32>,
    @builtin(local_invocation_id) local_id: vec3<u32>,
) {
    let local_wg = wg_id.x;
    if (local_wg >= (params.node_count << 5u)) {
        return;
    }
    pp_il0 = to_interleaved(params.pp0, params.pp1);
    pp_il1 = to_interleaved(params.pp2, params.pp3);
    pp_il2 = to_interleaved_lo(params.pp4);
    seed_il5 = to_interleaved(params.seed0 << 16u, (params.seed0 >> 16u) | (params.seed1 << 16u));
    seed_il6 = to_interleaved((params.seed1 >> 16u) | (params.seed2 << 16u), (params.seed2 >> 16u) | (params.seed3 << 16u));
    seed_il7 = to_interleaved((params.seed3 >> 16u) | (params.seed4 << 16u), (params.seed4 >> 16u) | (params.seed5 << 16u));
    seed_il8 = to_interleaved((params.seed5 >> 16u) | (params.seed6 << 16u), (params.seed6 >> 16u) | (params.seed7 << 16u));
    seed_il9 = to_interleaved((params.seed7 >> 16u) | 0x001f0000u, 0u);

    let tid = local_id.x;
    let node8_idx = (params.base_node << 5u) + local_wg;
    let leaf_base = (node8_idx << 8u) + (tid << 1u);
    let lv1_idx = (node8_idx << 7u) + tid;

    let l0 = wots_leaf(leaf_base);
    let l1 = wots_leaf(leaf_base + 1u);
    shared_nodes[tid] = tree_node(1u, lv1_idx, l0, l1);
    workgroupBarrier();

    var stride: u32 = 64u;
    for (var level: u32 = 2u; level <= 8u; level = level + 1u) {
        var parent: array<vec2<u32>, 3>;
        if (tid < stride) {
            let left = shared_nodes[tid * 2u];
            let right = shared_nodes[tid * 2u + 1u];
            let idx = (node8_idx << (8u - level)) + tid;
            parent = tree_node(level, idx, left, right);
        }
        workgroupBarrier();
        if (tid < stride) {
            shared_nodes[tid] = parent;
        }
        workgroupBarrier();
        stride = stride >> 1u;
    }

    if (tid == 0u) {
        let root = shared_nodes[0];
        let out_base = local_wg * 6u;
        out_nodes[out_base]      = root[0].x;
        out_nodes[out_base + 1u] = root[0].y;
        out_nodes[out_base + 2u] = root[1].x;
        out_nodes[out_base + 3u] = root[1].y;
        out_nodes[out_base + 4u] = root[2].x;
        out_nodes[out_base + 5u] = root[2].y;
    }
}
