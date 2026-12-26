# Go bindings (`ethxmssvrf`)

Go cgo bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64` /
`amd64` and `aarch64` / `arm64`), both leanXMSS and leanVRF verification run the formally verified
`xmss_verify` and `vrf_verify` assembly.

## Build and test

Stage the static native archive for your target first, then run with `-Wl,--no-relax` on Linux:

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/go/internal/native/linux_amd64
cd bindings/go
CGO_LDFLAGS=-Wl,--no-relax go test -v ./...
```
