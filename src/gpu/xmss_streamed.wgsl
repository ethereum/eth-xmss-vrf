// Stream one WOTS+C leaf per thread, then fold 2,048 level-2 roots per cached node.
// The host specializes only the first pass. All widths divide 8,192 leaves exactly.
override LEAVES: u32 = 256u;

var<workgroup> shared_nodes: array<array<vec2<u32>, 3>, 256>;

fn advance_chain(
    s3_chain: vec2<u32>, s4_kp: vec2<u32>, i: u32, start: array<vec2<u32>, 3>,
) -> array<vec2<u32>, 3> {
    let s4_chain = s4_kp | to_interleaved_hi(i << 8u);
    var val = start;
    for (var step = 0u; step < 3u; step++) {
        // Split the two step bits across the even and odd halves of the address.
        let s5_step = vec2<u32>((step & 1u) << 4u, (step & 2u) << 3u);
        val = chain_step(s3_chain, s4_chain, s5_step, val);
    }
    return val;
}

fn wots_leaf(e: u32) -> array<vec2<u32>, 3> {
    let s3_chain = to_interleaved_hi(bswap32(e) << 16u);
    var prf = init_prefix(5u, e, 0u, 0u);
    prf[5] = to_interleaved(params.seed0 << 16u, (params.seed0 >> 16u) | (params.seed1 << 16u));
    prf[6] = to_interleaved((params.seed1 >> 16u) | (params.seed2 << 16u), (params.seed2 >> 16u) | (params.seed3 << 16u));
    prf[7] = to_interleaved((params.seed3 >> 16u) | (params.seed4 << 16u), (params.seed4 >> 16u) | (params.seed5 << 16u));
    prf[8] = to_interleaved((params.seed5 >> 16u) | (params.seed6 << 16u), (params.seed6 >> 16u) | (params.seed7 << 16u));
    prf[9] = to_interleaved((params.seed7 >> 16u) | 0x001f0000u, 0u);
    prf[16] = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&prf);

    var pk = init_prefix(1u, e, 0u, 0u);
    let s4_kp = pk[4];
    let carry = absorb_chains(&prf, &pk, s3_chain, s4_kp);

    // (42 + 80 * 20) mod 136 = 10. The final two bytes and delimiter go in lane 1.
    pk[1] ^= carry | vec2<u32>(0x00000100u, 0u);
    pk[16].y ^= 0x80000000u;
    keccak_f1600(&pk);
    return digest_from_state(&pk);
}

fn init_pp() {
    pp_il0 = to_interleaved(params.pp0, params.pp1);
    pp_il1 = to_interleaved(params.pp2, params.pp3);
    pp_il2 = to_interleaved_lo(params.pp4);
}

// Each parent overwrites its left child. The final writer also exports that root.
fn reduce(tid: u32, first: u32, width: u32, low: u32, high: u32) {
    for (var step = 1u; step <= high - low; step++) {
        workgroupBarrier();
        let level = low + step;
        if (tid < (width >> step)) {
            let left = tid << step;
            let right = left + (1u << (step - 1u));
            let idx = (first >> level) + tid;
            shared_nodes[left] = tree_node(level, idx, shared_nodes[left], shared_nodes[right]);
        }
    }
}

@compute @workgroup_size(LEAVES)
fn main(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {
    if (wg.x >= (params.node_count * (8192u / LEAVES))) { return; }
    init_pp();
    let first = (params.base_node << 13u) + (wg.x * LEAVES);
    shared_nodes[tid] = wots_leaf(first + tid);
    reduce(tid, first, LEAVES, 0u, 2u);

    let roots = LEAVES / 4u;
    if (tid < roots) {
        let root = shared_nodes[tid << 2u];
        let base = (wg.x * roots + tid) * 6u;
        for (var i = 0u; i < 3u; i++) {
            out_nodes[base + 2u * i] = root[i].x;
            out_nodes[base + 2u * i + 1u] = root[i].y;
        }
    }
}

// The first pass always supplies 2,048 roots for one level-13 node.
@group(1) @binding(0) var<storage, read> level2_nodes: array<array<vec2<u32>, 3>>;

@compute @workgroup_size(256)
fn fold(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {
    if (wg.x >= params.node_count) { return; }
    init_pp();
    let first = (params.base_node + wg.x) << 13u;
    // Each thread folds eight adjacent level-2 roots into one level-5 root.
    // The final eight levels fit in the original 256-entry workgroup array.
    let base = (wg.x * 256u + tid) * 8u;
    let global_base = (first >> 2u) + tid * 8u;
    var stack: array<array<vec2<u32>, 3>, 3>;
    var cur: array<vec2<u32>, 3>;
    for (var i = 0u; i < 8u; i++) {
        cur = level2_nodes[base + i];
        var height = 0u;
        var idx = global_base + i;
        while ((idx & 1u) != 0u && height < 3u) {
            idx >>= 1u;
            cur = tree_node(3u + height, idx, stack[height], cur);
            height++;
        }
        if (height < 3u) {
            stack[height] = cur;
        }
    }
    shared_nodes[tid] = cur;
    reduce(tid, first, 256u, 5u, 13u);

    if (tid == 0u) {
        let root = shared_nodes[0];
        let w0 = from_interleaved(root[0]);
        let w1 = from_interleaved(root[1]);
        let w2 = from_interleaved(root[2]);
        let out_base = wg.x * 5u;
        out_nodes[out_base]      = w0.x;
        out_nodes[out_base + 1u] = w0.y;
        out_nodes[out_base + 2u] = w1.x;
        out_nodes[out_base + 3u] = w1.y;
        out_nodes[out_base + 4u] = w2.x;
    }
}
