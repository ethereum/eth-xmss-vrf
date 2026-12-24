# Go bindings (`ethxmssvrf`)

Go cgo bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`amd64` and
`arm64`), XMSS verification runs the formally verified `xmss_verify` assembly.

## Build and test

Stage the static native archive for your target first, then run with `-Wl,--no-relax` on Linux:

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/go/internal/native/linux_amd64
cd bindings/go
CGO_LDFLAGS=-Wl,--no-relax go test -v ./...
```
