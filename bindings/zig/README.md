# Zig bindings (`eth_xmss_vrf`)

Zig 0.16.0+ bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64`
and `aarch64`), `xmssVerify` and `vrfVerify` link prebuilt static archives
(`libeth_xmss_vrf_native.a`) containing the Lean 4–verified `xmss_verify` and `vrf_verify` assembly
([formal verification scope](https://github.com/ethereum/eth-xmss-vrf/blob/master/formal/README.md));
final consumer binaries are linked downstream by your Zig toolchain. Key generation,
signing/proving, cache reconstruction, and non-Linux verifiers are implemented in Rust and covered
by unit, KAT, and differential tests rather than Lean 4 proofs.

## Installation

Requires Zig 0.16.0+. Fetch the GitHub Release tarball, which bundles prebuilt static archives for
Linux (`x86_64`, `aarch64`, glibc), macOS (universal `arm64`/`x86_64`), and Windows (`x86_64`,
GNU) — no Rust toolchain is required:

<!-- x-release-please-start-version -->
```sh
VERSION=0.4.1
zig fetch --save=eth_xmss_vrf "https://github.com/ethereum/eth-xmss-vrf/releases/download/v${VERSION}/eth-xmss-vrf-zig-${VERSION}.tar.gz"
```
<!-- x-release-please-end -->

Wire the module into your `build.zig`:

```zig
const dep = b.dependency("eth_xmss_vrf", .{ .target = target, .optimize = optimize });
const exe = b.addExecutable(.{
    .name = "my-app",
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
```

Pass `.@"native-dir" = "/path/to/dir"` in `b.dependency(...)` (or `-Dnative-dir=...` when building
this package directly) to link a custom or locally built `libeth_xmss_vrf_native.a`.

## Verified Linux linking requirements

On Linux `x86_64` and `aarch64`, leanXMSS and leanVRF verification run formally verified machine code, and the
final link must preserve those instructions verbatim:

- **Linux `x86_64`**: build in a release mode (`-Doptimize=ReleaseSafe`, `ReleaseFast`, or
  `ReleaseSmall`) so Zig links with `lld` (a Debug build uses Zig's self-hosted linker, whose GOT
  is not read-only).
- **Linux `aarch64`**: `lld` relaxes `adrp`+`add` pairs into `nop`+`adr` and Zig rejects
  `-Wl,--no-relax`. Set `exe.use_lld = false` on any Linux `aarch64` executable that imports
  `eth_xmss_vrf` (as `build.zig` does for its tests).
- **Linux `-musl`**: Zig links `-linux-musl` targets statically by default, leaving a writable GOT;
  set `.linkage = .dynamic` on executables importing `eth_xmss_vrf`.

## Stateful XMSS signing

> **Warning:** **leanXMSS is stateful and this library does not persist used leaf indices.**
> Callers must durably and atomically reserve each `leaf_index` before calling `sign` (including
> across crashes, restarts, backups, and concurrent signer instances). Signing two different
> messages with the same `(seed, leaf_index)` breaks security.

## Example

```zig
const exv = @import("eth_xmss_vrf");

pub fn main() !void {
    const seed: exv.Seed = [_]u8{7} ** exv.seed_len;
    const msg: exv.XmssMessage = [_]u8{0x42} ** exv.xmss_message_len;

    var xmss = try exv.XmssSecretKey.fromSeed(seed, 4);
    defer xmss.deinit();
    const xmss_pk = try xmss.publicKey();
    const sig = try xmss.sign(msg, 0);
    try exv.xmssVerify(xmss_pk, msg, &sig);

    var vrf = try exv.VrfSecretKey.fromSeed(seed, 100, 199);
    defer vrf.deinit();
    const vrf_pk = try vrf.publicKey();
    const proof = try vrf.prove(150);
    try exv.vrfVerify(vrf_pk, 150, &proof);
}
```

## Building from source

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/zig/native/x86_64-linux-gnu
cd bindings/zig
zig build test -Doptimize=ReleaseSafe -Dnative-dir="$(pwd)/native/x86_64-linux-gnu"
```
