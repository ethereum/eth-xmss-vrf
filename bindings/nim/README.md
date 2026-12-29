# Nim bindings (`eth_xmss_vrf`)

Nim bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64` /
`amd64` and `aarch64` / `arm64`), `xmssVerify` and `vrfVerify` link prebuilt static archives
(`libeth_xmss_vrf_native.a`) containing the Lean 4–verified `xmss_verify` and `vrf_verify` assembly
([formal verification scope](https://github.com/ethereum/eth-xmss-vrf/blob/master/formal/README.md));
final consumer binaries are linked downstream by your Nim/C toolchain. Key generation,
signing/proving, cache reconstruction, and non-Linux verifiers are implemented in Rust and covered
by unit, KAT, and differential tests rather than Lean 4 proofs.

## Installation

Requires Nim 2.4.4+ (and `curl` on `PATH` for the initial archive download). Add the dependency to
your `.nimble` file:

<!-- x-release-please-start-version -->
```nim
requires "https://github.com/ethereum/eth-xmss-vrf?subdir=bindings/nim#v0.4.1"
```
<!-- x-release-please-end -->

Or install directly with Nimble:

<!-- x-release-please-start-version -->
```sh
nimble install "https://github.com/ethereum/eth-xmss-vrf?subdir=bindings/nim#v0.4.1"
```
<!-- x-release-please-end -->

On first compile, `eth_xmss_vrf/abi.nim` automatically downloads and caches the matching prebuilt
static archive (`eth-xmss-vrf-native-<target>.a`) from the release's GitHub Release for Linux
(`x86_64-linux-gnu`, `aarch64-linux-gnu`), macOS (`universal-macos`), and Windows MinGW
(`x86_64-windows-gnu`) — no Rust toolchain is required. On Linux, `abi.nim` automatically passes
`-Wl,--no-relax` to the linker so the formally verified assembly bytes are preserved.

### Offline builds and custom native archives

- Pass `-d:ethXmssVrfNativeDir=/path/to/dir` (a directory containing `libeth_xmss_vrf_native.a`)
  for offline/read-only environments, custom targets, or locally built archives.
- Pass `-d:ethXmssVrfNativeUrl=https://...` to override the download base URL.

## Stateful XMSS signing

> **Warning:** **leanXMSS is stateful and this library does not persist used leaf indices.**
> Callers must durably and atomically reserve each `leafIndex` before calling `sign` (including
> across crashes, restarts, backups, and concurrent signer instances). Signing two different
> messages with the same `(seed, leafIndex)` breaks security.

## Example

```nim
import eth_xmss_vrf

var seed: array[SeedLen, byte]
var msg: array[XmssMessageLen, byte]

let xmss = XmssSecretKey.fromSeed(seed, 4'u32).expect("xmss key")
let xmssPk = xmss.publicKey().expect("xmss pk")
let sig = xmss.sign(msg, 0'u32).expect("xmss sign")
doAssert xmssVerify(xmssPk, msg, sig)
xmss.close()

let vrf = VrfSecretKey.fromSeed(seed, 100'u32, 199'u32).expect("vrf key")
let vrfPk = vrf.publicKey().expect("vrf pk")
let proof = vrf.prove(150'u32).expect("vrf prove")
doAssert vrfVerify(vrfPk, 150'u64, proof)
vrf.close()
```

## Building from source

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/nim/native/x86_64-linux-gnu
cd bindings/nim
nimble test -d:ethXmssVrfNativeDir="$(pwd)/native/x86_64-linux-gnu"
```
