// leanXMSS Pass-2 fold shader (WGSL) — folds 4 bit-interleaved level-8 digests into one
// level-10 digest per thread and de-interleaves the final 20-byte output to `out_nodes`.
// Zero workgroup shared memory; executes in the same command encoder as `xmss.wgsl`.

@group(1) @binding(0) var<storage, read> level8_nodes: array<u32>;

fn read_level8(idx: u32) -> array<vec2<u32>, 3> {
    let base = idx * 6u;
    return array<vec2<u32>, 3>(
        vec2<u32>(level8_nodes[base], level8_nodes[base + 1u]),
        vec2<u32>(level8_nodes[base + 2u], level8_nodes[base + 3u]),
        vec2<u32>(level8_nodes[base + 4u], level8_nodes[base + 5u]),
    );
}

// Pass 2: each thread folds 4 bit-interleaved level-8 digests into 1 level-10 digest
// and de-interleaves the final 20-byte result to `out_nodes`.
@compute @workgroup_size(64)
fn fold_level8_to_10(@builtin(global_invocation_id) gid: vec3<u32>) {
    let local_node = gid.x;
    if (local_node >= params.node_count) {
        return;
    }
    pp_il0 = to_interleaved(params.pp0, params.pp1);
    pp_il1 = to_interleaved(params.pp2, params.pp3);
    pp_il2 = to_interleaved_lo(params.pp4);

    let node10_idx = params.base_node + local_node;
    let base8 = local_node << 2u;
    let lv9_base = node10_idx << 1u;

    let n9_0 = tree_node(9u, lv9_base,      read_level8(base8),      read_level8(base8 + 1u));
    let n9_1 = tree_node(9u, lv9_base + 1u, read_level8(base8 + 2u), read_level8(base8 + 3u));

    let root = tree_node(10u, node10_idx, n9_0, n9_1);
    let w0 = from_interleaved(root[0]);
    let w1 = from_interleaved(root[1]);
    let w2 = from_interleaved(root[2]);
    let out_base = local_node * 5u;
    out_nodes[out_base]      = w0.x;
    out_nodes[out_base + 1u] = w0.y;
    out_nodes[out_base + 2u] = w1.x;
    out_nodes[out_base + 3u] = w1.y;
    out_nodes[out_base + 4u] = w2.x;
}
