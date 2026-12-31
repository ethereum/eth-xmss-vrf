// leanXMSS Pass-2 fold shader (WGSL) — folds 32 bit-interleaved level-8 digests into one
// level-13 digest per thread and de-interleaves the final 20-byte output to `out_nodes`.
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

// Pass 2: each thread folds 32 bit-interleaved level-8 digests into 1 level-13 digest
// and de-interleaves the final 20-byte result to `out_nodes`.
@compute @workgroup_size(64)
fn fold_level8_to_13(@builtin(global_invocation_id) gid: vec3<u32>) {
    let local_node = gid.x;
    if (local_node >= params.node_count) {
        return;
    }
    pp_il0 = to_interleaved(params.pp0, params.pp1);
    pp_il1 = to_interleaved(params.pp2, params.pp3);
    pp_il2 = to_interleaved_lo(params.pp4);

    let node13_idx = params.base_node + local_node;
    let base8 = local_node << 5u;
    let global_base8 = node13_idx << 5u;

    var stack: array<array<vec2<u32>, 3>, 5>;
    var cur: array<vec2<u32>, 3>;
    for (var i: u32 = 0u; i < 32u; i = i + 1u) {
        cur = read_level8(base8 + i);
        var h: u32 = 0u;
        var idx: u32 = i;
        var global_idx: u32 = global_base8 + i;
        loop {
            if ((idx & 1u) == 0u || h == 5u) {
                if (h < 5u) {
                    stack[h] = cur;
                }
                break;
            }
            global_idx = global_idx >> 1u;
            cur = tree_node(9u + h, global_idx, stack[h], cur);
            idx = idx >> 1u;
            h = h + 1u;
        }
    }

    let w0 = from_interleaved(cur[0]);
    let w1 = from_interleaved(cur[1]);
    let w2 = from_interleaved(cur[2]);
    let out_base = local_node * 5u;
    out_nodes[out_base]      = w0.x;
    out_nodes[out_base + 1u] = w0.y;
    out_nodes[out_base + 2u] = w1.x;
    out_nodes[out_base + 3u] = w1.y;
    out_nodes[out_base + 4u] = w2.x;
}
