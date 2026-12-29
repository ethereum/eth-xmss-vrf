# Go bindings (`ethxmssvrf`)

Go cgo bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64` /
`amd64` and `aarch64` / `arm64`), `XmssVerify` and `VrfVerify` link prebuilt static archives
(`libeth_xmss_vrf_native.a`) containing the Lean 4–verified `xmss_verify` and `vrf_verify` assembly
([formal verification scope](https://github.com/ethereum/eth-xmss-vrf/blob/master/formal/README.md));
final consumer binaries are linked downstream by your Go/C toolchain. Key generation,
signing/proving, cache reconstruction, and non-Linux verifiers are implemented in Rust and covered
by unit, KAT, and differential tests rather than Lean 4 proofs.

## Installation

Requires Go 1.24+ with cgo enabled (`CGO_ENABLED=1`) and a C compiler. Released versions are served
from a static GOPROXY on GitHub Pages with prebuilt static archives bundled inside the module zip
for Linux (`amd64`, `arm64`, glibc), macOS (universal `arm64`/`amd64`), and Windows (`amd64`) — no
Rust toolchain is required:

<!-- x-release-please-start-version -->
```sh
go get ethereum.github.io/eth-xmss-vrf/go@v0.4.1
```
<!-- x-release-please-end -->

On Linux, pass `CGO_LDFLAGS=-Wl,--no-relax` when building or testing so GNU `ld` preserves the
formally verified assembly bytes verbatim:

```sh
CGO_LDFLAGS=-Wl,--no-relax go build ./...
```

## Stateful XMSS signing

> **Warning:** **leanXMSS is stateful and this library does not persist used leaf indices.**
> Callers must durably and atomically reserve each `leafIndex` before calling `Sign` (including
> across crashes, restarts, backups, and concurrent signer instances). Signing two different
> messages with the same `(seed, leafIndex)` breaks security.

## Example

```go
package main

import (
	exv "ethereum.github.io/eth-xmss-vrf/go"
)

func main() {
	var seed exv.Seed
	var msg exv.XmssMessage

	xmss, err := exv.XmssSecretKeyFromSeed(seed, 4)
	if err != nil {
		panic(err)
	}
	defer xmss.Close()
	xmssPK, _ := xmss.PublicKey()
	sig, _ := xmss.Sign(msg, 0)
	if err := exv.XmssVerify(xmssPK, msg, sig); err != nil {
		panic(err)
	}

	vrf, err := exv.VrfSecretKeyFromSeed(seed, 100, 199)
	if err != nil {
		panic(err)
	}
	defer vrf.Close()
	vrfPK, _ := vrf.PublicKey()
	proof, _ := vrf.Prove(150)
	if err := exv.VrfVerify(vrfPK, 150, proof); err != nil {
		panic(err)
	}
}
```

## Building from source

Stage the static native archive for your target first, then run with `-Wl,--no-relax` on Linux:

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/go/internal/native/linux_amd64
cd bindings/go
CGO_LDFLAGS=-Wl,--no-relax go test -v ./...
```
