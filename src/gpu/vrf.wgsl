// leanVRF GPU key generation shader (WGSL) — fully register-resident Keccak-f[1600].
//
// Each thread in a 64-thread workgroup computes one complete level-10 VRF subtree (one
// 1,024-slot SHAKE256 secret batch, 1,024 leaf hashes, and 1,023 internal node hashes):
// - Every Keccak state index is a compile-time constant so SPIR-V / Metal / DXIL keeps the
//   sponge state in hardware registers without local-memory spilling.
// - Each thread streams all 1,024 leaves through 4 register-resident stack levels (0..3) and
//   6 private slots in workgroup shared memory (`64 * 6 * 40 B = 15 KB`, safely below WebGPU's
//   16 KB downlevel workgroup storage limit) for levels 4..9 to obtain its level-10 root.
// - After all 64 threads finish their level-10 subtrees, `params.fold_steps` (`0..=6`)
//   barriered reduction steps fold the 64 level-10 roots up to `target_level = 10 + fold_steps`
//   (e.g. `fold_steps = 6` outputs one level-16 cached node per workgroup for full `2^32` trees).

struct Params {
    seed0: u32,
    seed1: u32,
    seed2: u32,
    seed3: u32,
    seed4: u32,
    seed5: u32,
    seed6: u32,
    seed7: u32,
    base_batch: u32,
    out_count: u32,
    fold_steps: u32,
    _pad: u32,
}

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read_write> out_nodes: array<u32>;

// Phase 1: 64 threads x 6 streaming Merkle stack slots (levels 4..9) = 384 x 40 B = 15,360 B.
// Phase 2: entries 0..64 hold the 64 level-10 roots and are reduced in place to `target_level`.
var<workgroup> wg_buf: array<array<u32, 10>, 384>;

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

// Constant-index switch keeps the secret-stream sponge state register-resident.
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

fn value_from_state(s: ptr<function, array<vec2<u32>, 25>>) -> array<u32, 10> {
    return array<u32, 10>(
        (*s)[0].x, (*s)[0].y,
        (*s)[1].x, (*s)[1].y,
        (*s)[2].x, (*s)[2].y,
        (*s)[3].x, (*s)[3].y,
        (*s)[4].x, (*s)[4].y,
    );
}

// SHAKE256_40("VRF_LEAF" | secret_i | LE64(slot))
fn vrf_leaf(
    prf: ptr<function, array<vec2<u32>, 25>>,
    prf_word: ptr<function, u32>,
    slot: u32,
) -> array<u32, 10> {
    var s: array<vec2<u32>, 25>;
    // "VRF_LEAF" = [0x56, 0x52, 0x46, 0x5f, 0x4c, 0x45, 0x41, 0x46]
    s[0] = vec2<u32>(0x5f465256u, 0x4641454cu);
    for (var w: u32 = 0u; w < 10u; w = w + 1u) {
        if (*prf_word == 34u) {
            keccak_f1600(prf);
            *prf_word = 0u;
        }
        let val = read_word(prf, *prf_word);
        *prf_word = *prf_word + 1u;
        switch (w) {
            case 0u: { s[1].x = val; } case 1u: { s[1].y = val; }
            case 2u: { s[2].x = val; } case 3u: { s[2].y = val; }
            case 4u: { s[3].x = val; } case 5u: { s[3].y = val; }
            case 6u: { s[4].x = val; } case 7u: { s[4].y = val; }
            case 8u: { s[5].x = val; } default: { s[5].y = val; }
        }
    }
    s[6] = vec2<u32>(slot, 0u);
    s[7] = vec2<u32>(0x0000001fu, 0u);
    s[16] = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&s);
    return value_from_state(&s);
}

// SHAKE256_40(left | right)
fn vrf_node(left: array<u32, 10>, right: array<u32, 10>) -> array<u32, 10> {
    var s: array<vec2<u32>, 25>;
    s[0] = vec2<u32>(left[0], left[1]);
    s[1] = vec2<u32>(left[2], left[3]);
    s[2] = vec2<u32>(left[4], left[5]);
    s[3] = vec2<u32>(left[6], left[7]);
    s[4] = vec2<u32>(left[8], left[9]);
    s[5] = vec2<u32>(right[0], right[1]);
    s[6] = vec2<u32>(right[2], right[3]);
    s[7] = vec2<u32>(right[4], right[5]);
    s[8] = vec2<u32>(right[6], right[7]);
    s[9] = vec2<u32>(right[8], right[9]);
    s[10] = vec2<u32>(0x0000001fu, 0u);
    s[16] = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&s);
    return value_from_state(&s);
}

// Computes the level-10 root for secret batch `batch_idx` (slots `batch_idx * 1024 .. +1024`).
fn level10_subtree(batch_idx: u32, tid: u32) -> array<u32, 10> {
    // Absorb "VRF_SECRET" (10 B) | seed (32 B) | LE64(batch_idx) (8 B) = 50 B, pad 0x1f at byte 50.
    // "VRF_SECRET" = [0x56, 0x52, 0x46, 0x5f, 0x53, 0x45, 0x43, 0x52, 0x45, 0x54]
    var prf: array<vec2<u32>, 25>;
    prf[0] = vec2<u32>(0x5f465256u, 0x52434553u);
    prf[1] = vec2<u32>(0x00005445u | (params.seed0 << 16u), (params.seed0 >> 16u) | (params.seed1 << 16u));
    prf[2] = vec2<u32>((params.seed1 >> 16u) | (params.seed2 << 16u), (params.seed2 >> 16u) | (params.seed3 << 16u));
    prf[3] = vec2<u32>((params.seed3 >> 16u) | (params.seed4 << 16u), (params.seed4 >> 16u) | (params.seed5 << 16u));
    prf[4] = vec2<u32>((params.seed5 >> 16u) | (params.seed6 << 16u), (params.seed6 >> 16u) | (params.seed7 << 16u));
    prf[5] = vec2<u32>((params.seed7 >> 16u) | (batch_idx << 16u), batch_idx >> 16u);
    prf[6] = vec2<u32>(0x001f0000u, 0u);
    prf[16] = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&prf);
    var prf_word: u32 = 0u;

    let stack_base = tid * 6u;
    var st0: array<u32, 10>;
    var st1: array<u32, 10>;
    var st2: array<u32, 10>;
    var st3: array<u32, 10>;
    var root: array<u32, 10>;

    let batch_start = batch_idx << 10u;
    for (var k: u32 = 0u; k < 1024u; k = k + 1u) {
        var node = vrf_leaf(&prf, &prf_word, batch_start + k);

        var h: u32 = 0u;
        var idx: u32 = k;
        loop {
            if ((idx & 1u) == 0u) {
                switch (h) {
                    case 0u: { st0 = node; }
                    case 1u: { st1 = node; }
                    case 2u: { st2 = node; }
                    case 3u: { st3 = node; }
                    default: { wg_buf[stack_base + (h - 4u)] = node; }
                }
                break;
            }
            var left: array<u32, 10>;
            switch (h) {
                case 0u: { left = st0; }
                case 1u: { left = st1; }
                case 2u: { left = st2; }
                case 3u: { left = st3; }
                default: { left = wg_buf[stack_base + (h - 4u)]; }
            }
            node = vrf_node(left, node);
            idx = idx >> 1u;
            h = h + 1u;
            if (h == 10u) {
                root = node;
                break;
            }
        }
    }
    return root;
}

@compute @workgroup_size(64)
fn main(
    @builtin(workgroup_id) wg_id: vec3<u32>,
    @builtin(local_invocation_id) local_id: vec3<u32>,
) {
    let tid = local_id.x;
    let total_batches = params.out_count << params.fold_steps;
    let local_batch = wg_id.x * 64u + tid;

    var cur: array<u32, 10>;
    if (local_batch < total_batches) {
        let batch_idx = params.base_batch + local_batch;
        cur = level10_subtree(batch_idx, tid);
    }

    // Separate Phase 1 private stack writes (`wg_buf[tid * 6 .. +6]`) from Phase 2 writes (`wg_buf[tid]`).
    workgroupBarrier();
    wg_buf[tid] = cur;
    workgroupBarrier();

    var count_in_wg: u32 = 64u;
    for (var step: u32 = 0u; step < params.fold_steps; step = step + 1u) {
        count_in_wg = count_in_wg >> 1u;
        var parent: array<u32, 10>;
        if (tid < count_in_wg) {
            parent = vrf_node(wg_buf[tid * 2u], wg_buf[tid * 2u + 1u]);
        }
        workgroupBarrier();
        if (tid < count_in_wg) {
            wg_buf[tid] = parent;
        }
        workgroupBarrier();
    }

    let out_idx = wg_id.x * count_in_wg + tid;
    if (tid < count_in_wg && out_idx < params.out_count) {
        let root = wg_buf[tid];
        let out_base = out_idx * 10u;
        out_nodes[out_base]      = root[0];
        out_nodes[out_base + 1u] = root[1];
        out_nodes[out_base + 2u] = root[2];
        out_nodes[out_base + 3u] = root[3];
        out_nodes[out_base + 4u] = root[4];
        out_nodes[out_base + 5u] = root[5];
        out_nodes[out_base + 6u] = root[6];
        out_nodes[out_base + 7u] = root[7];
        out_nodes[out_base + 8u] = root[8];
        out_nodes[out_base + 9u] = root[9];
    }
}
