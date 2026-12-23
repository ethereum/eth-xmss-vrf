//go:build cgo && linux && arm64

package leanxmss

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/linux_arm64 -llean_xmss_native -ldl -lpthread -lm -lgcc_s
import "C"
