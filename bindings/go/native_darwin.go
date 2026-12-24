//go:build cgo && darwin && (amd64 || arm64)

package ethxmssvrf

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/darwin_universal -leth_xmss_vrf_native -lm
import "C"
