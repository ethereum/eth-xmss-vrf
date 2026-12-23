//go:build cgo && darwin && (amd64 || arm64)

package leanxmss

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/darwin_universal -llean_xmss_native -lm
import "C"
