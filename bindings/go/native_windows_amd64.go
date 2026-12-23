//go:build cgo && windows && amd64

package leanxmss

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/windows_amd64 -llean_xmss_native -lkernel32 -lntdll -luserenv -lws2_32 -ldbghelp -lsynchronization
import "C"
