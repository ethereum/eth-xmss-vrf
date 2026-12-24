# Zig bindings (`eth_xmss_vrf`)

Zig 0.16+ bindings for Ethereum post-quantum leanXMSS signatures and leanVRF.

## Verified Linux linking requirements

On Linux `x86_64` and `aarch64`, leanXMSS verification runs formally verified machine code, and the
final link must preserve those instructions verbatim:

- **Linux `x86_64`**: build in a release mode (`-Doptimize=ReleaseSafe`, `ReleaseFast`, or
  `ReleaseSmall`) so Zig links with `lld` (a Debug build uses Zig's self-hosted linker, whose GOT
  is not read-only).
- **Linux `aarch64`**: `lld` relaxes `adrp`+`add` pairs into `nop`+`adr` and Zig rejects
  `-Wl,--no-relax`. Set `exe.use_lld = false` on any Linux `aarch64` executable that imports
  `eth_xmss_vrf` (as `build.zig` does for its tests).
- **Linux `-musl`**: Zig links `-linux-musl` targets statically by default, leaving a writable GOT;
  set `.linkage = .dynamic` on executables importing `eth_xmss_vrf`.

## Build and test

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/zig/native/x86_64-linux-gnu
cd bindings/zig
zig build test -Doptimize=ReleaseSafe -Dnative-dir="$(pwd)/native/x86_64-linux-gnu"
```
