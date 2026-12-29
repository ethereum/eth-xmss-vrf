#!/bin/sh
# Smoke-test a packaged Zig tarball as a real external dependency: a fresh project fetches it with
# `zig fetch --save=eth_xmss_vrf`, imports the module, and signs/verifies XMSS + proves/verifies VRF.
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: $0 PACKAGE_TARBALL" >&2
    exit 64
fi

# Optionally preserve the executable that passed the smoke test (Linux only).
out=${ETH_XMSS_VRF_CONSUMER_OUT:-}
if [ -n "$out" ]; then
    case "$(uname -s):$out" in
        Linux:/*) ;;
        *) echo "ETH_XMSS_VRF_CONSUMER_OUT requires an absolute path on Linux" >&2; exit 64 ;;
    esac
fi

tarball=$(CDPATH= cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")
project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT

cd "$project"
zig init >/dev/null
rm -f src/root.zig
zig fetch --save=eth_xmss_vrf "$tarball"

cat > build.zig <<'EOF'
const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const dep = b.dependency("eth_xmss_vrf", .{ .target = target, .optimize = optimize });
    const exe = b.addExecutable(.{
        .name = "consumer",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "eth_xmss_vrf", .module = dep.module("eth_xmss_vrf") }},
        }),
    });
    if (target.result.os.tag == .linux and target.result.cpu.arch == .aarch64) {
        exe.use_lld = false;
    }
    b.installArtifact(exe);
}
EOF

cat > src/main.zig <<'EOF'
const std = @import("std");
const exv = @import("eth_xmss_vrf");

pub fn main() !void {
    const seed: exv.Seed = [_]u8{7} ** exv.seed_len;
    const msg: exv.XmssMessage = [_]u8{0x42} ** exv.xmss_message_len;

    var xmss = try exv.XmssSecretKey.fromSeed(seed, 2);
    defer xmss.deinit();
    const xmss_pk = try xmss.publicKey();
    const sig = try xmss.sign(msg, 0);
    try exv.xmssVerify(xmss_pk, msg, &sig);

    var vrf = try exv.VrfSecretKey.fromSeed(seed, 10, 20);
    defer vrf.deinit();
    const vrf_pk = try vrf.publicKey();
    const proof = try vrf.prove(15);
    try exv.vrfVerify(vrf_pk, 15, &proof);
}
EOF

zig build -Doptimize=ReleaseSafe
./zig-out/bin/consumer
if [ -n "$out" ]; then
    install -T -m 0755 zig-out/bin/consumer "$out"
fi
echo "consumer built and ran against $(basename -- "$tarball")"
