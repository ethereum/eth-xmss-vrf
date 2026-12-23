//go:build cgo && linux && amd64

package leanxmss

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/linux_amd64 -llean_xmss_native -ldl -lpthread -lm
import "C"
