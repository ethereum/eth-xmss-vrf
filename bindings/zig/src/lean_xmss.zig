//! Safe Zig bindings for leanXMSS post-quantum signatures.
//!
//! leanXMSS is stateful: a key signs at `2^32` leaf indices, and must never sign two different
//! messages at the same leaf index. Public keys and messages are 40 bytes; signatures are 2264
//! bytes, starting with a 4-byte big-endian leaf index.
//!
//! `SecretKey` owns a native handle shared by every copy of the struct: call `deinit` on one copy
//! exactly once, then use none.
const std = @import("std");

const c = @cImport({
    @cInclude("lean_xmss_native.h");
});

pub const message_len = 40;
pub const public_key_len = 40;
pub const seed_len = 32;
pub const signature_len = 2264;

pub const PublicKey = [public_key_len]u8;
pub const Message = [message_len]u8;
pub const Seed = [seed_len]u8;
pub const Signature = [signature_len]u8;

pub const Error = error{
    /// The native library reported a checked error; `lastError` has its message.
    NativeFailure,
    /// The native library caught a panic; `lastError` has its message.
    NativePanic,
    InvalidNativeStatus,
    InvalidNativeEncoding,
    /// The signature does not verify; `lastError` has the reason.
    InvalidSignature,
};

pub fn protocolVersion() u32 {
    checkAbi();
    return c.lxmss_protocol_version();
}

pub fn lastError(allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
    var output: c.lxmss_buffer = .{ .data = null, .len = 0 };
    try checkStatus(c.lxmss_last_error(&output));
    return takeBuffer(allocator, output);
}

pub const LeafIndices = struct { first: u32, last: u32 };

pub const SecretKey = struct {
    handle: *c.lxmss_secret_key,

    pub fn generate() Error!SecretKey {
        var output: ?*c.lxmss_secret_key = null;
        try checkStatus(c.lxmss_secret_key_generate(&output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromSeed(seed: Seed) Error!SecretKey {
        return fromBytes(&seed);
    }

    pub fn fromSeedPruned(seed: Seed, b: u32) Error!SecretKey {
        var output: ?*c.lxmss_secret_key = null;
        try checkStatus(c.lxmss_secret_key_from_seed_pruned(&seed, seed.len, b, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromBytes(data: []const u8) Error!SecretKey {
        var output: ?*c.lxmss_secret_key = null;
        try checkStatus(c.lxmss_secret_key_from_bytes(bytesPtr(data), data.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromCacheBytes(seed: Seed, public_key: PublicKey, cache: []const u8) Error!SecretKey {
        var output: ?*c.lxmss_secret_key = null;
        try checkStatus(c.lxmss_secret_key_from_cache_bytes(&seed, seed.len, &public_key, public_key.len, bytesPtr(cache), cache.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// Destroys the owned native handle. Copies of `SecretKey` alias the same handle: call
    /// `deinit` on one copy exactly once, then use none.
    pub fn deinit(self: *SecretKey) void {
        c.lxmss_secret_key_destroy(self.handle);
        self.* = undefined;
    }

    pub fn toBytes(self: *const SecretKey) Error!Seed {
        var output: c.lxmss_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lxmss_secret_key_to_bytes(self.handle, &output));
        return takeFixed(seed_len, output);
    }

    pub fn cacheToBytes(self: *const SecretKey, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
        var output: c.lxmss_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lxmss_secret_key_cache_to_bytes(self.handle, &output));
        return takeBuffer(allocator, output);
    }

    pub fn publicKey(self: *const SecretKey) Error!PublicKey {
        var output: c.lxmss_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lxmss_secret_key_public_key(self.handle, &output));
        return takeFixed(public_key_len, output);
    }

    pub fn leafIndices(self: *const SecretKey) Error!LeafIndices {
        var first: u32 = 0;
        var last: u32 = 0;
        try checkStatus(c.lxmss_secret_key_leaf_indices(self.handle, &first, &last));
        return .{ .first = first, .last = last };
    }

    pub fn sign(self: *const SecretKey, message: Message, leaf_index: u32) Error!Signature {
        var output: c.lxmss_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lxmss_secret_key_sign(self.handle, &message, message.len, leaf_index, &output));
        return takeFixed(signature_len, output);
    }
};

pub fn verify(public_key: PublicKey, message: Message, signature: *const Signature) Error!void {
    try checkVerification(c.lxmss_verify(&public_key, public_key.len, &message, message.len, signature, signature.len));
}

/// Keeps a link-time reference to the ABI marker without making an FFI call on every operation.
inline fn checkAbi() void {
    std.mem.doNotOptimizeAway(&c.lxmss_abi_1);
}

fn checkStatus(status: i32) Error!void {
    checkAbi();
    return switch (status) {
        0 => {},
        1 => error.NativeFailure,
        2 => error.NativePanic,
        else => error.InvalidNativeStatus,
    };
}

fn checkVerification(status: i32) Error!void {
    checkAbi();
    return switch (status) {
        0 => {},
        1 => error.NativeFailure,
        2 => error.NativePanic,
        3 => error.InvalidSignature,
        else => error.InvalidNativeStatus,
    };
}

fn nativeBytes(buffer: c.lxmss_buffer) Error![]const u8 {
    const data = buffer.data orelse {
        if (buffer.len == 0) return &.{};
        return error.InvalidNativeEncoding;
    };
    return data[0..buffer.len];
}

fn takeBuffer(allocator: std.mem.Allocator, buffer: c.lxmss_buffer) (Error || std.mem.Allocator.Error)![]u8 {
    defer freeBuffer(buffer);
    const data = try nativeBytes(buffer);
    return allocator.dupe(u8, data);
}

fn takeFixed(comptime len: usize, buffer: c.lxmss_buffer) Error![len]u8 {
    defer freeBuffer(buffer);
    const data = try nativeBytes(buffer);
    if (data.len != len) return error.InvalidNativeEncoding;
    return data[0..len].*;
}

fn freeBuffer(buffer: c.lxmss_buffer) void {
    if (buffer.data) |data| c.lxmss_buffer_free(data, buffer.len);
}

fn bytesPtr(slice: []const u8) ?[*]const u8 {
    return if (slice.len == 0) null else slice.ptr;
}
