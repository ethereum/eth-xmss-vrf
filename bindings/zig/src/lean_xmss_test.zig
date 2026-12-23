const std = @import("std");
const xmss = @import("lean_xmss");

test "signs, verifies, and reloads from cache" {
    const allocator = std.testing.allocator;
    const seed: xmss.Seed = [_]u8{7} ** xmss.seed_len;
    const message: xmss.Message = [_]u8{0x42} ** xmss.message_len;
    const other: xmss.Message = [_]u8{0x43} ** xmss.message_len;

    try std.testing.expectError(error.NativeFailure, xmss.SecretKey.fromSeedPruned(seed, 33));
    try std.testing.expectError(error.NativeFailure, xmss.SecretKey.fromBytes(seed[0 .. seed.len - 1]));

    var key = try xmss.SecretKey.fromSeedPruned(seed, 3);
    defer key.deinit();

    const range = try key.leafIndices();
    try std.testing.expectEqual(@as(u32, 0), range.first);
    try std.testing.expectEqual(@as(u32, 7), range.last);
    try std.testing.expectEqualSlices(u8, &seed, &(try key.toBytes()));

    const pk = try key.publicKey();
    try std.testing.expectError(error.NativeFailure, key.sign(message, 8));

    const sig = try key.sign(message, 5);
    try std.testing.expectEqual(@as(u32, 5), std.mem.readInt(u32, sig[0..4], .big));

    try xmss.verify(pk, message, &sig);
    try std.testing.expectError(error.InvalidSignature, xmss.verify(pk, other, &sig));

    var moved = sig;
    std.mem.writeInt(u32, moved[0..4], 6, .big);
    try std.testing.expectError(error.InvalidSignature, xmss.verify(pk, message, &moved));

    const cache = try key.cacheToBytes(allocator);
    defer allocator.free(cache);

    var loaded = try xmss.SecretKey.fromCacheBytes(seed, pk, cache);
    defer loaded.deinit();
    try std.testing.expectEqualSlices(u8, &pk, &(try loaded.publicKey()));
    try std.testing.expectEqualSlices(u8, &sig, &(try loaded.sign(message, 5)));
    try std.testing.expectError(error.NativeFailure, xmss.SecretKey.fromCacheBytes(seed, pk, cache[1..]));
    try std.testing.expect(xmss.protocolVersion() >= 1);
}

test "known answer verifies and all reject vectors fail" {
    const allocator = std.testing.allocator;
    const ka_text = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "../../tests/lean_xmss/known_answer.hex",
        allocator,
        .limited(64 * 1024),
    );
    defer allocator.free(ka_text);
    var ka_it = std.mem.tokenizeAny(u8, ka_text, " \t\r\n");
    var pk: xmss.PublicKey = undefined;
    var sig: xmss.Signature = undefined;
    _ = try std.fmt.hexToBytes(&pk, ka_it.next().?);
    _ = try std.fmt.hexToBytes(&sig, ka_it.next().?);
    var msg: xmss.Message = undefined;
    for (&msg, 0..) |*b, i| b.* = @intCast((7 * i + 3) % 256);
    try xmss.verify(pk, msg, &sig);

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
        _ = tokens.next().?; // case name
        var rpk: xmss.PublicKey = undefined;
        var rmsg: xmss.Message = undefined;
        var rsig: xmss.Signature = undefined;
        _ = try std.fmt.hexToBytes(&rpk, tokens.next().?);
        _ = try std.fmt.hexToBytes(&rmsg, tokens.next().?);
        _ = try std.fmt.hexToBytes(&rsig, tokens.next().?);
        try std.testing.expectError(error.InvalidSignature, xmss.verify(rpk, rmsg, &rsig));
        count += 1;
    }
    try std.testing.expectEqual(@as(usize, 11), count);
}
