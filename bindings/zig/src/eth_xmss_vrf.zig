//! Safe Zig bindings for Ethereum post-quantum leanXMSS signatures and leanVRF.
//!
//! `XmssSecretKey` and `VrfSecretKey` own native handles shared by every copy of the struct:
//! call `deinit` on one copy exactly once, then use none.
const std = @import("std");

const c = @cImport({
    @cInclude("eth_xmss_vrf_native.h");
});

pub const seed_len = 32;
pub const xmss_message_len = 40;
pub const xmss_public_key_len = 40;
pub const xmss_signature_len = 2264;
pub const vrf_public_key_len = 40;
pub const vrf_output_len = 40;
pub const vrf_proof_len = 1320;

pub const Seed = [seed_len]u8;
pub const XmssPublicKey = [xmss_public_key_len]u8;
pub const XmssMessage = [xmss_message_len]u8;
pub const XmssSignature = [xmss_signature_len]u8;
pub const VrfPublicKey = [vrf_public_key_len]u8;
pub const VrfOutput = [vrf_output_len]u8;
pub const VrfProof = [vrf_proof_len]u8;

pub const Error = error{
    /// The native library reported a checked error; `lastError` has its message.
    NativeFailure,
    /// The native library caught a panic; `lastError` has its message.
    NativePanic,
    InvalidNativeStatus,
    InvalidNativeEncoding,
    /// The XMSS signature does not verify; `lastError` has the reason.
    InvalidSignature,
    /// The VRF proof does not verify; `lastError` has the reason.
    InvalidVrfProof,
};

pub fn protocolVersion() u32 {
    checkAbi();
    return c.exv_protocol_version();
}

pub fn lastError(allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
    var output: c.exv_buffer = .{ .data = null, .len = 0 };
    try checkStatus(c.exv_last_error(&output));
    return takeBuffer(allocator, output);
}

pub const LeafIndices = struct { first: u32, last: u32 };
pub const SlotRange = struct { first: u32, last: u32 };

pub const XmssSecretKey = struct {
    handle: *c.exv_xmss_secret_key,

    pub fn generate() Error!XmssSecretKey {
        var output: ?*c.exv_xmss_secret_key = null;
        try checkStatus(c.exv_xmss_secret_key_generate(&output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromSeed(seed: Seed) Error!XmssSecretKey {
        return fromBytes(&seed);
    }

    pub fn fromSeedPruned(seed: Seed, b: u32) Error!XmssSecretKey {
        var output: ?*c.exv_xmss_secret_key = null;
        try checkStatus(c.exv_xmss_secret_key_from_seed_pruned(&seed, seed.len, b, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromBytes(data: []const u8) Error!XmssSecretKey {
        var output: ?*c.exv_xmss_secret_key = null;
        try checkStatus(c.exv_xmss_secret_key_from_bytes(bytesPtr(data), data.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromCacheBytes(seed: Seed, public_key: XmssPublicKey, cache: []const u8) Error!XmssSecretKey {
        var output: ?*c.exv_xmss_secret_key = null;
        try checkStatus(c.exv_xmss_secret_key_from_cache_bytes(&seed, seed.len, &public_key, public_key.len, bytesPtr(cache), cache.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *XmssSecretKey) void {
        c.exv_xmss_secret_key_destroy(self.handle);
        self.* = undefined;
    }

    pub fn toBytes(self: *const XmssSecretKey) Error!Seed {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_xmss_secret_key_to_bytes(self.handle, &output));
        return takeFixed(seed_len, output);
    }

    pub fn cacheToBytes(self: *const XmssSecretKey, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_xmss_secret_key_cache_to_bytes(self.handle, &output));
        return takeBuffer(allocator, output);
    }

    pub fn publicKey(self: *const XmssSecretKey) Error!XmssPublicKey {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_xmss_secret_key_public_key(self.handle, &output));
        return takeFixed(xmss_public_key_len, output);
    }

    pub fn leafIndices(self: *const XmssSecretKey) Error!LeafIndices {
        var first: u32 = 0;
        var last: u32 = 0;
        try checkStatus(c.exv_xmss_secret_key_leaf_indices(self.handle, &first, &last));
        return .{ .first = first, .last = last };
    }

    pub fn sign(self: *const XmssSecretKey, message: XmssMessage, leaf_index: u32) Error!XmssSignature {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_xmss_secret_key_sign(self.handle, &message, message.len, leaf_index, &output));
        return takeFixed(xmss_signature_len, output);
    }
};

pub fn xmssVerify(public_key: XmssPublicKey, message: XmssMessage, signature: *const XmssSignature) Error!void {
    try checkXmssVerification(c.exv_xmss_verify(&public_key, public_key.len, &message, message.len, signature, signature.len));
}

pub const VrfSecretKey = struct {
    handle: *c.exv_vrf_secret_key,

    pub fn generate() Error!VrfSecretKey {
        var output: ?*c.exv_vrf_secret_key = null;
        try checkStatus(c.exv_vrf_secret_key_generate(&output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromSeed(seed: Seed) Error!VrfSecretKey {
        return fromBytes(&seed);
    }

    pub fn fromSeedPruned(seed: Seed, first: u32, last: u32) Error!VrfSecretKey {
        var output: ?*c.exv_vrf_secret_key = null;
        try checkStatus(c.exv_vrf_secret_key_from_seed_pruned(&seed, seed.len, first, last, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromBytes(data: []const u8) Error!VrfSecretKey {
        var output: ?*c.exv_vrf_secret_key = null;
        try checkStatus(c.exv_vrf_secret_key_from_bytes(bytesPtr(data), data.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromCacheBytes(seed: Seed, public_key: VrfPublicKey, cache: []const u8) Error!VrfSecretKey {
        var output: ?*c.exv_vrf_secret_key = null;
        try checkStatus(c.exv_vrf_secret_key_from_cache_bytes(&seed, seed.len, &public_key, public_key.len, bytesPtr(cache), cache.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *VrfSecretKey) void {
        c.exv_vrf_secret_key_destroy(self.handle);
        self.* = undefined;
    }

    pub fn toBytes(self: *const VrfSecretKey) Error!Seed {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_vrf_secret_key_to_bytes(self.handle, &output));
        return takeFixed(seed_len, output);
    }

    pub fn cacheToBytes(self: *const VrfSecretKey, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_vrf_secret_key_cache_to_bytes(self.handle, &output));
        return takeBuffer(allocator, output);
    }

    pub fn publicKey(self: *const VrfSecretKey) Error!VrfPublicKey {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_vrf_secret_key_public_key(self.handle, &output));
        return takeFixed(vrf_public_key_len, output);
    }

    pub fn slots(self: *const VrfSecretKey) Error!SlotRange {
        var first: u32 = 0;
        var last: u32 = 0;
        try checkStatus(c.exv_vrf_secret_key_slots(self.handle, &first, &last));
        return .{ .first = first, .last = last };
    }

    pub fn prove(self: *const VrfSecretKey, slot: u32) Error!VrfProof {
        var output: c.exv_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.exv_vrf_secret_key_prove(self.handle, slot, &output));
        return takeFixed(vrf_proof_len, output);
    }
};

pub fn vrfVerify(public_key: VrfPublicKey, slot: u64, proof: *const VrfProof) Error!void {
    try checkVrfVerification(c.exv_vrf_verify(&public_key, public_key.len, slot, proof, proof.len));
}

inline fn checkAbi() void {
    std.mem.doNotOptimizeAway(&c.exv_abi_1);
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

fn checkXmssVerification(status: i32) Error!void {
    checkAbi();
    return switch (status) {
        0 => {},
        1 => error.NativeFailure,
        2 => error.NativePanic,
        3 => error.InvalidSignature,
        else => error.InvalidNativeStatus,
    };
}

fn checkVrfVerification(status: i32) Error!void {
    checkAbi();
    return switch (status) {
        0 => {},
        1 => error.NativeFailure,
        2 => error.NativePanic,
        3 => error.InvalidVrfProof,
        else => error.InvalidNativeStatus,
    };
}

fn nativeBytes(buffer: c.exv_buffer) Error![]const u8 {
    const data = buffer.data orelse {
        if (buffer.len == 0) return &.{};
        return error.InvalidNativeEncoding;
    };
    return data[0..buffer.len];
}

fn takeBuffer(allocator: std.mem.Allocator, buffer: c.exv_buffer) (Error || std.mem.Allocator.Error)![]u8 {
    defer freeBuffer(buffer);
    const data = try nativeBytes(buffer);
    return allocator.dupe(u8, data);
}

fn takeFixed(comptime len: usize, buffer: c.exv_buffer) Error![len]u8 {
    defer freeBuffer(buffer);
    const data = try nativeBytes(buffer);
    if (data.len != len) return error.InvalidNativeEncoding;
    return data[0..len].*;
}

fn freeBuffer(buffer: c.exv_buffer) void {
    if (buffer.data) |data| c.exv_buffer_free(data, buffer.len);
}

fn bytesPtr(slice: []const u8) ?[*]const u8 {
    return if (slice.len == 0) null else slice.ptr;
}
