const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const native_dir = b.option(
        []const u8,
        "native-dir",
        "Directory containing liblean_xmss_native.a (default: the archive bundled for the target)",
    );

    const lean_xmss = b.addModule("lean_xmss", .{
        .root_source_file = b.path("src/lean_xmss.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    lean_xmss.addIncludePath(b.path("include"));
    lean_xmss.addLibraryPath(nativePath(b, target.result, native_dir));
    lean_xmss.linkSystemLibrary("lean_xmss_native", .{ .preferred_link_mode = .static });
    lean_xmss.linkSystemLibrary("m", .{});
    if (target.result.os.tag == .linux) {
        lean_xmss.linkSystemLibrary("dl", .{});
        lean_xmss.linkSystemLibrary("pthread", .{});
        lean_xmss.linkSystemLibrary("unwind", .{});
    } else if (target.result.os.tag == .macos) {
        lean_xmss.linkFramework("Foundation", .{});
    } else if (target.result.os.tag == .windows) {
        for ([_][]const u8{ "kernel32", "ntdll", "userenv", "ws2_32", "dbghelp", "api-ms-win-core-synch-l1-2-0", "unwind" }) |name| {
            lean_xmss.linkSystemLibrary(name, .{});
        }
    }

    const tests = b.addTest(.{
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/lean_xmss_test.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "lean_xmss", .module = lean_xmss }},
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
        "lean_xmss bundles no native archive for {s}-{s}-{s}; pass -Dnative-dir",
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
