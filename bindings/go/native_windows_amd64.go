//go:build cgo && windows && amd64

package ethxmssvrf

// #cgo LDFLAGS: -L${SRCDIR}/internal/native/windows_amd64 -leth_xmss_vrf_native -lkernel32 -lntdll -luserenv -lws2_32 -ldbghelp -lsynchronization
import "C"
