//go:build cgo && linux && amd64

package ethxmssvrf

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/linux_amd64 -leth_xmss_vrf_native -ldl -lpthread -lm
import "C"
