// leanXMSS GPU key generation shader (WGSL) — fully register-resident (zero dynamic array indexing).
//
// Each workgroup of 256 threads computes one level-10 Merkle subtree (1,024 WOTS+C leaves):
// - Every Keccak state index is a compile-time constant so SPIR-V / Metal / DXIL keeps all
//   Keccak lanes in hardware registers with zero local-memory spilling.
// - Each thread computes 4 consecutive leaves, folds them locally to level 2, then 8 barriered
//   steps in 5 KB of workgroup shared memory fold 256 level-2 nodes to one level-10 digest.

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

var<workgroup> shared_nodes: array<array<u32, 5>, 256>;

fn bswap32(x: u32) -> u32 {
    return ((x & 0x000000ffu) << 24u)
         | ((x & 0x0000ff00u) << 8u)
         | ((x & 0x00ff0000u) >> 8u)
         | ((x & 0xff000000u) >> 24u);
}

// Constant-index switch helpers keep `prf` and `pk` states in registers (zero local-memory spill).
fn xor_word(s: ptr<function, array<vec2<u32>, 25>>, w: u32, val: u32) {
    switch (w) {
        case 0u:  { (*s)[0].x  ^= val; } case 1u:  { (*s)[0].y  ^= val; }
        case 2u:  { (*s)[1].x  ^= val; } case 3u:  { (*s)[1].y  ^= val; }
        case 4u:  { (*s)[2].x  ^= val; } case 5u:  { (*s)[2].y  ^= val; }
        case 6u:  { (*s)[3].x  ^= val; } case 7u:  { (*s)[3].y  ^= val; }
        case 8u:  { (*s)[4].x  ^= val; } case 9u:  { (*s)[4].y  ^= val; }
        case 10u: { (*s)[5].x  ^= val; } case 11u: { (*s)[5].y  ^= val; }
        case 12u: { (*s)[6].x  ^= val; } case 13u: { (*s)[6].y  ^= val; }
        case 14u: { (*s)[7].x  ^= val; } case 15u: { (*s)[7].y  ^= val; }
        case 16u: { (*s)[8].x  ^= val; } case 17u: { (*s)[8].y  ^= val; }
        case 18u: { (*s)[9].x  ^= val; } case 19u: { (*s)[9].y  ^= val; }
        case 20u: { (*s)[10].x ^= val; } case 21u: { (*s)[10].y ^= val; }
        case 22u: { (*s)[11].x ^= val; } case 23u: { (*s)[11].y ^= val; }
        case 24u: { (*s)[12].x ^= val; } case 25u: { (*s)[12].y ^= val; }
        case 26u: { (*s)[13].x ^= val; } case 27u: { (*s)[13].y ^= val; }
        case 28u: { (*s)[14].x ^= val; } case 29u: { (*s)[14].y ^= val; }
        case 30u: { (*s)[15].x ^= val; } case 31u: { (*s)[15].y ^= val; }
        case 32u: { (*s)[16].x ^= val; } default:  { (*s)[16].y ^= val; }
    }
}

fn read_word(s: ptr<function, array<vec2<u32>, 25>>, w: u32) -> u32 {
    switch (w) {
        case 0u:  { return (*s)[0].x;  } case 1u:  { return (*s)[0].y;  }
        case 2u:  { return (*s)[1].x;  } case 3u:  { return (*s)[1].y;  }
        case 4u:  { return (*s)[2].x;  } case 5u:  { return (*s)[2].y;  }
        case 6u:  { return (*s)[3].x;  } case 7u:  { return (*s)[3].y;  }
        case 8u:  { return (*s)[4].x;  } case 9u:  { return (*s)[4].y;  }
        case 10u: { return (*s)[5].x;  } case 11u: { return (*s)[5].y;  }
        case 12u: { return (*s)[6].x;  } case 13u: { return (*s)[6].y;  }
        case 14u: { return (*s)[7].x;  } case 15u: { return (*s)[7].y;  }
        case 16u: { return (*s)[8].x;  } case 17u: { return (*s)[8].y;  }
        case 18u: { return (*s)[9].x;  } case 19u: { return (*s)[9].y;  }
        case 20u: { return (*s)[10].x; } case 21u: { return (*s)[10].y; }
        case 22u: { return (*s)[11].x; } case 23u: { return (*s)[11].y; }
        case 24u: { return (*s)[12].x; } case 25u: { return (*s)[12].y; }
        case 26u: { return (*s)[13].x; } case 27u: { return (*s)[13].y; }
        case 28u: { return (*s)[14].x; } case 29u: { return (*s)[14].y; }
        case 30u: { return (*s)[15].x; } case 31u: { return (*s)[15].y; }
        case 32u: { return (*s)[16].x; } default:  { return (*s)[16].y; }
    }
}

fn init_prefix(typ: u32, keypair: u32, word2: u32, word3: u32) -> array<vec2<u32>, 25> {
    var s: array<vec2<u32>, 25>;
    s[0] = vec2<u32>(params.pp0, params.pp1);
    s[1] = vec2<u32>(params.pp2, params.pp3);
    s[2] = vec2<u32>(params.pp4, 0u);
    let kp = bswap32(keypair);
    let w2 = bswap32(word2);
    let w3 = bswap32(word3);
    s[3] = vec2<u32>(0u, (typ << 8u) | (kp << 16u));
    s[4] = vec2<u32>((kp >> 16u) | (w2 << 16u), (w2 >> 16u) | (w3 << 16u));
    s[5] = vec2<u32>(w3 >> 16u, 0u);
    return s;
}

fn digest_from_state(s: ptr<function, array<vec2<u32>, 25>>) -> array<u32, 5> {
    return array<u32, 5>((*s)[0].x, (*s)[0].y, (*s)[1].x, (*s)[1].y, (*s)[2].x);
}

fn chain_step(e: u32, chain_i: u32, step_j: u32, val: array<u32, 5>) -> array<u32, 5> {
    var s = init_prefix(0u, e, chain_i, step_j);
    s[5].x = s[5].x ^ (val[0] << 16u);
    s[5].y = (val[0] >> 16u) | (val[1] << 16u);
    s[6].x = (val[1] >> 16u) | (val[2] << 16u);
    s[6].y = (val[2] >> 16u) | (val[3] << 16u);
    s[7].x = (val[3] >> 16u) | (val[4] << 16u);
    s[7].y = (val[4] >> 16u) | 0x00010000u;
    s[16].y = 0x80000000u;
    keccak_f1600(&s);
    return digest_from_state(&s);
}

fn tree_node(level: u32, j: u32, left: array<u32, 5>, right: array<u32, 5>) -> array<u32, 5> {
    var s = init_prefix(2u, 0u, level, j);
    s[5].x  = s[5].x ^ (left[0] << 16u);
    s[5].y  = (left[0] >> 16u) | (left[1] << 16u);
    s[6].x  = (left[1] >> 16u) | (left[2] << 16u);
    s[6].y  = (left[2] >> 16u) | (left[3] << 16u);
    s[7].x  = (left[3] >> 16u) | (left[4] << 16u);
    s[7].y  = (left[4] >> 16u) | (right[0] << 16u);
    s[8].x  = (right[0] >> 16u) | (right[1] << 16u);
    s[8].y  = (right[1] >> 16u) | (right[2] << 16u);
    s[9].x  = (right[2] >> 16u) | (right[3] << 16u);
    s[9].y  = (right[3] >> 16u) | (right[4] << 16u);
    s[10].x = (right[4] >> 16u) | 0x00010000u;
    s[16].y = 0x80000000u;
    keccak_f1600(&s);
    return digest_from_state(&s);
}

fn squeeze_u32(prf: ptr<function, array<vec2<u32>, 25>>, prf_word: ptr<function, u32>) -> u32 {
    if (*prf_word == 34u) {
        keccak_f1600(prf);
        *prf_word = 0u;
    }
    let out = read_word(prf, *prf_word);
    *prf_word = *prf_word + 1u;
    return out;
}

fn absorb_u32_half(pk: ptr<function, array<vec2<u32>, 25>>, pk_word: ptr<function, u32>, w: u32) {
    xor_word(pk, *pk_word, w << 16u);
    *pk_word = *pk_word + 1u;
    if (*pk_word == 34u) {
        keccak_f1600(pk);
        *pk_word = 0u;
    }
    xor_word(pk, *pk_word, w >> 16u);
}

fn wots_leaf(e: u32) -> array<u32, 5> {
    var prf = init_prefix(5u, e, 0u, 0u);
    prf[5].x = prf[5].x ^ (params.seed0 << 16u);
    prf[5].y = (params.seed0 >> 16u) | (params.seed1 << 16u);
    prf[6].x = (params.seed1 >> 16u) | (params.seed2 << 16u);
    prf[6].y = (params.seed2 >> 16u) | (params.seed3 << 16u);
    prf[7].x = (params.seed3 >> 16u) | (params.seed4 << 16u);
    prf[7].y = (params.seed4 >> 16u) | (params.seed5 << 16u);
    prf[8].x = (params.seed5 >> 16u) | (params.seed6 << 16u);
    prf[8].y = (params.seed6 >> 16u) | (params.seed7 << 16u);
    prf[9].x = (params.seed7 >> 16u) | 0x001f0000u;
    prf[16].y = 0x80000000u;
    keccak_f1600(&prf);
    var prf_word: u32 = 0u;

    var pk = init_prefix(1u, e, 0u, 0u);
    var pk_word: u32 = 10u;

    for (var i: u32 = 0u; i < 80u; i = i + 1u) {
        let v0 = squeeze_u32(&prf, &prf_word);
        let v1 = squeeze_u32(&prf, &prf_word);
        let v2 = squeeze_u32(&prf, &prf_word);
        let v3 = squeeze_u32(&prf, &prf_word);
        let v4 = squeeze_u32(&prf, &prf_word);

        var val = array<u32, 5>(v0, v1, v2, v3, v4);
        val = chain_step(e, i, 0u, val);
        val = chain_step(e, i, 1u, val);
        val = chain_step(e, i, 2u, val);

        absorb_u32_half(&pk, &pk_word, val[0]);
        absorb_u32_half(&pk, &pk_word, val[1]);
        absorb_u32_half(&pk, &pk_word, val[2]);
        absorb_u32_half(&pk, &pk_word, val[3]);
        absorb_u32_half(&pk, &pk_word, val[4]);
    }

    xor_word(&pk, pk_word, 0x00010000u);
    pk[16].y = pk[16].y ^ 0x80000000u;
    keccak_f1600(&pk);
    return digest_from_state(&pk);
}

@compute @workgroup_size(256)
fn main(
    @builtin(workgroup_id) wg_id: vec3<u32>,
    @builtin(local_invocation_id) local_id: vec3<u32>,
) {
    let local_wg = wg_id.x;
    if (local_wg >= params.node_count) {
        return;
    }
    let tid = local_id.x;
    let node10_idx = params.base_node + local_wg;
    let leaf_base = (node10_idx << 10u) + (tid << 2u);

    let l0 = wots_leaf(leaf_base);
    let l1 = wots_leaf(leaf_base + 1u);
    let l2 = wots_leaf(leaf_base + 2u);
    let l3 = wots_leaf(leaf_base + 3u);

    let lv1_idx = (node10_idx << 9u) + (tid << 1u);
    let n1_0 = tree_node(1u, lv1_idx, l0, l1);
    let n1_1 = tree_node(1u, lv1_idx + 1u, l2, l3);

    let lv2_idx = (node10_idx << 8u) + tid;
    shared_nodes[tid] = tree_node(2u, lv2_idx, n1_0, n1_1);
    workgroupBarrier();

    var stride: u32 = 128u;
    for (var level: u32 = 3u; level <= 10u; level = level + 1u) {
        var parent: array<u32, 5>;
        if (tid < stride) {
            let left = shared_nodes[tid * 2u];
            let right = shared_nodes[tid * 2u + 1u];
            let idx = (node10_idx << (10u - level)) + tid;
            parent = tree_node(level, idx, left, right);
        }
        // Separate all reads from `shared_nodes[2*tid..2*tid+1]` from writes to `shared_nodes[tid]`.
        workgroupBarrier();
        if (tid < stride) {
            shared_nodes[tid] = parent;
        }
        workgroupBarrier();
        stride = stride >> 1u;
    }

    if (tid == 0u) {
        let root = shared_nodes[0];
        let out_base = local_wg * 5u;
        out_nodes[out_base]      = root[0];
        out_nodes[out_base + 1u] = root[1];
        out_nodes[out_base + 2u] = root[2];
        out_nodes[out_base + 3u] = root[3];
        out_nodes[out_base + 4u] = root[4];
    }
}
