//go:build cgo && linux && arm64

package ethxmssvrf

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/linux_arm64 -leth_xmss_vrf_native -ldl -lpthread -lm -lgcc_s
import "C"
