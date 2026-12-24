const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const native_dir = b.option(
        []const u8,
        "native-dir",
        "Directory containing libeth_xmss_vrf_native.a (default: the archive bundled for the target)",
    );

    const eth_xmss_vrf = b.addModule("eth_xmss_vrf", .{
        .root_source_file = b.path("src/eth_xmss_vrf.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    eth_xmss_vrf.addIncludePath(b.path("include"));
    eth_xmss_vrf.addLibraryPath(nativePath(b, target.result, native_dir));
    eth_xmss_vrf.linkSystemLibrary("eth_xmss_vrf_native", .{ .preferred_link_mode = .static });
    eth_xmss_vrf.linkSystemLibrary("m", .{});
    if (target.result.os.tag == .linux) {
        eth_xmss_vrf.linkSystemLibrary("dl", .{});
        eth_xmss_vrf.linkSystemLibrary("pthread", .{});
        eth_xmss_vrf.linkSystemLibrary("unwind", .{});
    } else if (target.result.os.tag == .windows) {
        for ([_][]const u8{ "kernel32", "ntdll", "userenv", "ws2_32", "dbghelp", "api-ms-win-core-synch-l1-2-0", "unwind" }) |name| {
            eth_xmss_vrf.linkSystemLibrary(name, .{});
        }
    }

    const tests = b.addTest(.{
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/eth_xmss_vrf_test.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "eth_xmss_vrf", .module = eth_xmss_vrf }},
        }),
    });
    if (target.result.os.tag == .linux and target.result.cpu.arch == .aarch64) tests.use_lld = false;
    const run_tests = b.addRunArtifact(tests);
    const test_step = b.step("test", "Run Zig binding tests");
    test_step.dependOn(&run_tests.step);
}

fn nativePath(b: *std.Build, target: std.Target, native_dir: ?[]const u8) std.Build.LazyPath {
    if (native_dir) |dir| {
        return if (std.fs.path.isAbsolute(dir)) .{ .cwd_relative = dir } else b.path(dir);
    }
    const bundled = bundledNativeDir(target) orelse std.debug.panic(
        "eth_xmss_vrf bundles no native archive for {s}-{s}-{s}; pass -Dnative-dir",
        .{ @tagName(target.cpu.arch), @tagName(target.os.tag), @tagName(target.abi) },
    );
    return b.path(bundled);
}

fn bundledNativeDir(target: std.Target) ?[]const u8 {
    return switch (target.os.tag) {
        .linux => if (!target.abi.isGnu()) null else switch (target.cpu.arch) {
            .x86_64 => "native/x86_64-linux-gnu",
            .aarch64 => "native/aarch64-linux-gnu",
            else => null,
        },
        .macos => switch (target.cpu.arch) {
            .x86_64, .aarch64 => "native/universal-macos",
            else => null,
        },
        .windows => if (target.abi.isGnu() and target.cpu.arch == .x86_64) "native/x86_64-windows-gnu" else null,
        else => null,
    };
}
