const std = @import("std");
const exv = @import("eth_xmss_vrf");

test "XMSS signs, verifies, and reloads from cache" {
    const allocator = std.testing.allocator;
    const seed: exv.Seed = [_]u8{7} ** exv.seed_len;
    const message: exv.XmssMessage = [_]u8{0x42} ** exv.xmss_message_len;
    const other: exv.XmssMessage = [_]u8{0x43} ** exv.xmss_message_len;

    try std.testing.expectError(error.NativeFailure, exv.XmssSecretKey.fromSeedPruned(seed, 33));
    try std.testing.expectError(error.NativeFailure, exv.XmssSecretKey.fromBytes(seed[0 .. seed.len - 1]));

    var key = try exv.XmssSecretKey.fromSeedPruned(seed, 3);
    defer key.deinit();

    const range = try key.leafIndices();
    try std.testing.expectEqual(@as(u32, 0), range.first);
    try std.testing.expectEqual(@as(u32, 7), range.last);
    try std.testing.expectEqualSlices(u8, &seed, &(try key.toBytes()));

    const pk = try key.publicKey();
    try std.testing.expectError(error.NativeFailure, key.sign(message, 8));

    const sig = try key.sign(message, 5);
    try std.testing.expectEqual(@as(u32, 5), std.mem.readInt(u32, sig[0..4], .big));

    try exv.xmssVerify(pk, message, &sig);
    try std.testing.expectError(error.InvalidSignature, exv.xmssVerify(pk, other, &sig));

    var moved = sig;
    std.mem.writeInt(u32, moved[0..4], 6, .big);
    try std.testing.expectError(error.InvalidSignature, exv.xmssVerify(pk, message, &moved));

    const cache = try key.cacheToBytes(allocator);
    defer allocator.free(cache);

    var loaded = try exv.XmssSecretKey.fromCacheBytes(seed, pk, cache);
    defer loaded.deinit();
    try std.testing.expectEqualSlices(u8, &pk, &(try loaded.publicKey()));
    try std.testing.expectEqualSlices(u8, &sig, &(try loaded.sign(message, 5)));
    try std.testing.expectError(error.NativeFailure, exv.XmssSecretKey.fromCacheBytes(seed, pk, cache[1..]));
    try std.testing.expect(exv.protocolVersion() >= 1);
}

test "VRF proves, verifies, and reloads from cache" {
    const allocator = std.testing.allocator;
    const seed: exv.Seed = [_]u8{9} ** exv.seed_len;
    var expected_root: exv.VrfPublicKey = undefined;
    _ = try std.fmt.hexToBytes(&expected_root, "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca");

    try std.testing.expectError(error.NativeFailure, exv.VrfSecretKey.fromSeedPruned(seed, 5, 4));

    var key = try exv.VrfSecretKey.fromSeedPruned(seed, 100, 199);
    defer key.deinit();

    const range = try key.slots();
    try std.testing.expectEqual(@as(u32, 100), range.first);
    try std.testing.expectEqual(@as(u32, 199), range.last);
    try std.testing.expectEqualSlices(u8, &seed, &(try key.toBytes()));

    const pk = try key.publicKey();
    try std.testing.expectEqualSlices(u8, &expected_root, &pk);

    try std.testing.expectError(error.NativeFailure, key.prove(99));
    try std.testing.expectError(error.NativeFailure, key.prove(200));

    const proof = try key.prove(150);
    try exv.vrfVerify(pk, 150, &proof);
    try std.testing.expectError(error.InvalidVrfProof, exv.vrfVerify(pk, 151, &proof));
    try std.testing.expectError(error.InvalidVrfProof, exv.vrfVerify(pk, 150 + (@as(u64, 1) << 32), &proof));

    const cache = try key.cacheToBytes(allocator);
    defer allocator.free(cache);

    var loaded = try exv.VrfSecretKey.fromCacheBytes(seed, pk, cache);
    defer loaded.deinit();
    try std.testing.expectEqualSlices(u8, &proof, &(try loaded.prove(150)));
    try std.testing.expectError(error.NativeFailure, exv.VrfSecretKey.fromCacheBytes(seed, pk, cache[1..]));
}

test "XMSS known answer verifies and all reject vectors fail" {
    const allocator = std.testing.allocator;
    const ka_text = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "../../tests/lean_xmss/known_answer.hex",
        allocator,
        .limited(64 * 1024),
    );
    defer allocator.free(ka_text);
    var ka_it = std.mem.tokenizeAny(u8, ka_text, " \t\r\n");
    var pk: exv.XmssPublicKey = undefined;
    var sig: exv.XmssSignature = undefined;
    _ = try std.fmt.hexToBytes(&pk, ka_it.next().?);
    _ = try std.fmt.hexToBytes(&sig, ka_it.next().?);
    var msg: exv.XmssMessage = undefined;
    for (&msg, 0..) |*b, i| b.* = @intCast((7 * i + 3) % 256);
    try exv.xmssVerify(pk, msg, &sig);

    const rej_text = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "../../tests/lean_xmss/known_answer_rejects.hex",
        allocator,
        .limited(256 * 1024),
    );
    defer allocator.free(rej_text);
    var lines = std.mem.tokenizeScalar(u8, rej_text, '\n');
    var count: usize = 0;
    while (lines.next()) |line| {
        var tokens = std.mem.tokenizeAny(u8, line, " \t\r");
        _ = tokens.next().?;
        var rpk: exv.XmssPublicKey = undefined;
        var rmsg: exv.XmssMessage = undefined;
        var rsig: exv.XmssSignature = undefined;
        _ = try std.fmt.hexToBytes(&rpk, tokens.next().?);
        _ = try std.fmt.hexToBytes(&rmsg, tokens.next().?);
        _ = try std.fmt.hexToBytes(&rsig, tokens.next().?);
        try std.testing.expectError(error.InvalidSignature, exv.xmssVerify(rpk, rmsg, &rsig));
        count += 1;
    }
    try std.testing.expectEqual(@as(usize, 11), count);
}

test "VRF known answers verify, reload cache, and all reject vectors fail" {
    const allocator = std.testing.allocator;
    const valid_text = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "../../tests/lean_vrf/known_answer.hex",
        allocator,
        .limited(256 * 1024),
    );
    defer allocator.free(valid_text);
    var valid_lines = std.mem.tokenizeScalar(u8, valid_text, '\n');
    var valid_count: usize = 0;
    while (valid_lines.next()) |line| {
        var tokens = std.mem.tokenizeAny(u8, line, " \t\r");
        _ = tokens.next().?; // name
        var seed: exv.Seed = undefined;
        _ = try std.fmt.hexToBytes(&seed, tokens.next().?);
        const first = try std.fmt.parseInt(u32, tokens.next().?, 10);
        const last = try std.fmt.parseInt(u32, tokens.next().?, 10);
        const slot = try std.fmt.parseInt(u32, tokens.next().?, 10);
        var expected_pk: exv.VrfPublicKey = undefined;
        var expected_proof: exv.VrfProof = undefined;
        _ = try std.fmt.hexToBytes(&expected_pk, tokens.next().?);
        _ = try std.fmt.hexToBytes(&expected_proof, tokens.next().?);

        var key = try exv.VrfSecretKey.fromSeedPruned(seed, first, last);
        defer key.deinit();
        try std.testing.expectEqualSlices(u8, &expected_pk, &(try key.publicKey()));
        const proof = try key.prove(slot);
        try std.testing.expectEqualSlices(u8, &expected_proof, &proof);
        try exv.vrfVerify(expected_pk, slot, &proof);

        const cache = try key.cacheToBytes(allocator);
        defer allocator.free(cache);
        var loaded = try exv.VrfSecretKey.fromCacheBytes(seed, expected_pk, cache);
        defer loaded.deinit();
        try std.testing.expectEqualSlices(u8, &expected_proof, &(try loaded.prove(slot)));
        valid_count += 1;
    }
    try std.testing.expectEqual(@as(usize, 4), valid_count);

    const rej_text = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "../../tests/lean_vrf/known_answer_rejects.hex",
        allocator,
        .limited(256 * 1024),
    );
    defer allocator.free(rej_text);
    var rej_lines = std.mem.tokenizeScalar(u8, rej_text, '\n');
    var rej_count: usize = 0;
    while (rej_lines.next()) |line| {
        var tokens = std.mem.tokenizeAny(u8, line, " \t\r");
        _ = tokens.next().?; // name
        var pk: exv.VrfPublicKey = undefined;
        _ = try std.fmt.hexToBytes(&pk, tokens.next().?);
        const slot = try std.fmt.parseInt(u64, tokens.next().?, 10);
        var proof: exv.VrfProof = undefined;
        _ = try std.fmt.hexToBytes(&proof, tokens.next().?);
        try std.testing.expectError(error.InvalidVrfProof, exv.vrfVerify(pk, slot, &proof));
        rej_count += 1;
    }
    try std.testing.expectEqual(@as(usize, 11), rej_count);
}
