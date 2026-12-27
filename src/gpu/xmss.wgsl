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

fn bswap32(x: u32) -> u32 {
    return ((x & 0x000000ffu) << 24u)
         | ((x & 0x0000ff00u) << 8u)
         | ((x & 0x00ff0000u) >> 8u)
         | ((x & 0xff000000u) >> 24u);
}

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
