//go:build cgo

// Package ethxmssvrf provides Go bindings for Ethereum post-quantum leanXMSS signatures and leanVRF.
//
// On Linux amd64 and arm64, XMSS verification runs machine code whose instructions are proved in Lean,
// and the final link must keep them as they are. cgo does not allow -Wl,--no-relax in #cgo
// LDFLAGS, so set it for every go build, go test and go install that links this package:
//
//	CGO_LDFLAGS=-Wl,--no-relax go build ./...
package ethxmssvrf

// #cgo CFLAGS: -I${SRCDIR}/internal/native/include
// #include "eth_xmss_vrf_native.h"
import "C"

import (
	"encoding/binary"
	"errors"
	"fmt"
	"runtime"
	"sync"
	"unsafe"
)

const (
	// SeedLen is the byte length of an XMSS or VRF secret seed.
	SeedLen = 32
	// XmssPublicKeyLen is the byte length of an encoded leanXMSS public key.
	XmssPublicKeyLen = 40
	// XmssMessageLen is the byte length of a message signed by leanXMSS.
	XmssMessageLen = 40
	// XmssSignatureLen is the byte length of an encoded leanXMSS signature.
	XmssSignatureLen = 2264
	// VrfPublicKeyLen is the byte length of an encoded leanVRF public key (root).
	VrfPublicKeyLen = 40
	// VrfOutputLen is the byte length of a leanVRF output (revealed slot secret).
	VrfOutputLen = 40
	// VrfProofLen is the byte length of an encoded leanVRF proof.
	VrfProofLen = 1320

	statusOK      = C.int32_t(0)
	statusInvalid = C.int32_t(3)
	maxBufferLen  = uint64(1<<31 - 1)
)

var (
	// ErrClosed is returned when a method is called on a nil or closed secret key.
	ErrClosed = errors.New("ethxmssvrf: secret key is closed")
	// ErrInvalidSignature is returned by XmssVerify when a signature does not verify.
	ErrInvalidSignature = errors.New("ethxmssvrf: invalid XMSS signature")
	// ErrInvalidVrfProof is returned by VrfVerify when a VRF proof does not verify.
	ErrInvalidVrfProof = errors.New("ethxmssvrf: invalid VRF proof")
)

func init() {
	// The ABI revision marker: a library of another revision fails to link here.
	C.exv_abi_1()
}

// Seed is a 32-byte XMSS or VRF secret seed.
type Seed [SeedLen]byte

// ProtocolVersion returns the wire-format protocol version.
func ProtocolVersion() uint32 {
	return uint32(C.exv_protocol_version())
}

// ---------------------------------------------------------------------------
// leanXMSS
// ---------------------------------------------------------------------------

// XmssPublicKey is an encoded 40-byte leanXMSS public key (public parameter || Merkle root).
type XmssPublicKey [XmssPublicKeyLen]byte

// XmssMessage is a 40-byte message signed by leanXMSS.
type XmssMessage [XmssMessageLen]byte

// XmssSignature is an encoded 2264-byte leanXMSS signature. Its first four bytes are the leaf index
// it was made at, big-endian.
type XmssSignature [XmssSignatureLen]byte

// LeafIndex returns the leaf index carried in the first four bytes of the signature.
func (s XmssSignature) LeafIndex() uint32 {
	return binary.BigEndian.Uint32(s[:4])
}

// XmssSecretKey owns a stateful leanXMSS secret key in the native bridge. Never sign two different
// messages at the same leaf index. Call Close when finished.
type XmssSecretKey struct {
	mu  sync.RWMutex
	ptr *C.exv_xmss_secret_key
}

func (k *XmssSecretKey) acquire() (*C.exv_xmss_secret_key, func(), error) {
	if k == nil {
		return nil, nil, ErrClosed
	}
	k.mu.RLock()
	if k.ptr == nil {
		k.mu.RUnlock()
		return nil, nil, ErrClosed
	}
	return k.ptr, k.mu.RUnlock, nil
}

// GenerateXmssSecretKey generates a full leanXMSS secret key from fresh randomness.
// Slow: it hashes all 2^32 one-time keys, so keep its cache.
func GenerateXmssSecretKey() (*XmssSecretKey, error) {
	var handle *C.exv_xmss_secret_key
	if err := call(func() C.int32_t { return C.exv_xmss_secret_key_generate(&handle) }); err != nil {
		return nil, err
	}
	return wrapXmssKey(handle)
}

// XmssSecretKeyFromSeed derives a full leanXMSS secret key from its 32-byte seed.
func XmssSecretKeyFromSeed(seed Seed) (*XmssSecretKey, error) {
	return XmssSecretKeyFromBytes(seed[:])
}

// XmssSecretKeyFromSeedPruned derives a leanXMSS secret key with leaf indices [0, 2^b - 1].
func XmssSecretKeyFromSeedPruned(seed Seed, b uint32) (*XmssSecretKey, error) {
	var handle *C.exv_xmss_secret_key
	err := call(func() C.int32_t {
		return C.exv_xmss_secret_key_from_seed_pruned(bytesPtr(seed[:]), C.size_t(len(seed)), C.uint32_t(b), &handle)
	})
	if err != nil {
		return nil, err
	}
	return wrapXmssKey(handle)
}

// XmssSecretKeyFromBytes builds a full leanXMSS secret key from its 32-byte seed.
func XmssSecretKeyFromBytes(data []byte) (*XmssSecretKey, error) {
	var handle *C.exv_xmss_secret_key
	err := call(func() C.int32_t {
		return C.exv_xmss_secret_key_from_bytes(bytesPtr(data), C.size_t(len(data)), &handle)
	})
	if err != nil {
		return nil, err
	}
	return wrapXmssKey(handle)
}

// XmssSecretKeyFromCacheBytes loads a leanXMSS secret key from its seed, authentic public key, and cache.
func XmssSecretKeyFromCacheBytes(seed Seed, publicKey XmssPublicKey, cache []byte) (*XmssSecretKey, error) {
	var handle *C.exv_xmss_secret_key
	err := call(func() C.int32_t {
		return C.exv_xmss_secret_key_from_cache_bytes(
			bytesPtr(seed[:]), C.size_t(len(seed)),
			bytesPtr(publicKey[:]), C.size_t(len(publicKey)),
			bytesPtr(cache), C.size_t(len(cache)),
			&handle,
		)
	})
	if err != nil {
		return nil, err
	}
	return wrapXmssKey(handle)
}

func wrapXmssKey(handle *C.exv_xmss_secret_key) (*XmssSecretKey, error) {
	if handle == nil {
		return nil, errors.New("ethxmssvrf: native operation returned a null XMSS secret-key handle")
	}
	return &XmssSecretKey{ptr: handle}, nil
}

// ToBytes returns the 32-byte secret seed.
func (k *XmssSecretKey) ToBytes() (Seed, error) {
	var out Seed
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "secret key", func(buf *C.exv_buffer) C.int32_t {
		return C.exv_xmss_secret_key_to_bytes(ptr, buf)
	})
	return out, err
}

// CacheToBytes returns the key's cache (no secrets) for XmssSecretKeyFromCacheBytes.
func (k *XmssSecretKey) CacheToBytes() ([]byte, error) {
	ptr, release, err := k.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return callBuffer(func(buf *C.exv_buffer) C.int32_t {
		return C.exv_xmss_secret_key_cache_to_bytes(ptr, buf)
	})
}

// PublicKey returns the 40-byte public key.
func (k *XmssSecretKey) PublicKey() (XmssPublicKey, error) {
	var out XmssPublicKey
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "public key", func(buf *C.exv_buffer) C.int32_t {
		return C.exv_xmss_secret_key_public_key(ptr, buf)
	})
	return out, err
}

// LeafIndices returns the inclusive range [first, last] of leaf indices the key signs at.
func (k *XmssSecretKey) LeafIndices() (uint32, uint32, error) {
	ptr, release, err := k.acquire()
	if err != nil {
		return 0, 0, err
	}
	defer release()
	var first, last C.uint32_t
	if err := call(func() C.int32_t { return C.exv_xmss_secret_key_leaf_indices(ptr, &first, &last) }); err != nil {
		return 0, 0, err
	}
	return uint32(first), uint32(last), nil
}

// Sign signs a 40-byte message at leafIndex, returning a 2264-byte signature.
func (k *XmssSecretKey) Sign(message XmssMessage, leafIndex uint32) (XmssSignature, error) {
	var out XmssSignature
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "signature", func(buf *C.exv_buffer) C.int32_t {
		return C.exv_xmss_secret_key_sign(ptr, bytesPtr(message[:]), C.size_t(len(message)), C.uint32_t(leafIndex), buf)
	})
	return out, err
}

// Close frees the native secret key handle. Calling Close more than once is safe.
func (k *XmssSecretKey) Close() error {
	if k == nil {
		return nil
	}
	k.mu.Lock()
	ptr := k.ptr
	k.ptr = nil
	k.mu.Unlock()
	if ptr != nil {
		C.exv_xmss_secret_key_destroy(ptr)
	}
	return nil
}

// XmssVerify checks whether signature is a valid leanXMSS signature of message under publicKey.
// Returns an error wrapping ErrInvalidSignature when the signature does not verify.
func XmssVerify(publicKey XmssPublicKey, message XmssMessage, signature XmssSignature) error {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	status := C.exv_xmss_verify(
		bytesPtr(publicKey[:]), C.size_t(len(publicKey)),
		bytesPtr(message[:]), C.size_t(len(message)),
		bytesPtr(signature[:]), C.size_t(len(signature)),
	)
	if status == statusOK {
		return nil
	}
	if status == statusInvalid {
		if msg := readLastErrorMessage(); msg != "" {
			return fmt.Errorf("%w: %s", ErrInvalidSignature, msg)
		}
		return ErrInvalidSignature
	}
	return lastError(status)
}

// ---------------------------------------------------------------------------
// leanVRF
// ---------------------------------------------------------------------------

// VrfPublicKey is an encoded 40-byte leanVRF public key (Merkle root).
type VrfPublicKey [VrfPublicKeyLen]byte

// VrfOutput is a 40-byte VRF output (the revealed slot secret).
type VrfOutput [VrfOutputLen]byte

// VrfProof is an encoded 1320-byte leanVRF proof (40-byte output followed by 32 siblings).
type VrfProof [VrfProofLen]byte

// Output returns the 40-byte VRF output carried in the first 40 bytes of the proof.
func (p VrfProof) Output() VrfOutput {
	var out VrfOutput
	copy(out[:], p[:VrfOutputLen])
	return out
}

// VrfSecretKey owns a leanVRF secret key in the native bridge. Call Close when finished.
type VrfSecretKey struct {
	mu  sync.RWMutex
	ptr *C.exv_vrf_secret_key
}

func (k *VrfSecretKey) acquire() (*C.exv_vrf_secret_key, func(), error) {
	if k == nil {
		return nil, nil, ErrClosed
	}
	k.mu.RLock()
	if k.ptr == nil {
		k.mu.RUnlock()
		return nil, nil, ErrClosed
	}
	return k.ptr, k.mu.RUnlock, nil
}

// GenerateVrfSecretKey generates a full leanVRF secret key from fresh randomness.
func GenerateVrfSecretKey() (*VrfSecretKey, error) {
	var handle *C.exv_vrf_secret_key
	if err := call(func() C.int32_t { return C.exv_vrf_secret_key_generate(&handle) }); err != nil {
		return nil, err
	}
	return wrapVrfKey(handle)
}

// VrfSecretKeyFromSeed derives a full leanVRF secret key from its 32-byte seed.
func VrfSecretKeyFromSeed(seed Seed) (*VrfSecretKey, error) {
	return VrfSecretKeyFromBytes(seed[:])
}

// VrfSecretKeyFromSeedPruned derives a leanVRF secret key over inclusive slots [first, last].
func VrfSecretKeyFromSeedPruned(seed Seed, first, last uint32) (*VrfSecretKey, error) {
	var handle *C.exv_vrf_secret_key
	err := call(func() C.int32_t {
		return C.exv_vrf_secret_key_from_seed_pruned(
			bytesPtr(seed[:]), C.size_t(len(seed)),
			C.uint32_t(first), C.uint32_t(last),
			&handle,
		)
	})
	if err != nil {
		return nil, err
	}
	return wrapVrfKey(handle)
}

// VrfSecretKeyFromBytes builds a full leanVRF secret key from its 32-byte seed.
func VrfSecretKeyFromBytes(data []byte) (*VrfSecretKey, error) {
	var handle *C.exv_vrf_secret_key
	err := call(func() C.int32_t {
		return C.exv_vrf_secret_key_from_bytes(bytesPtr(data), C.size_t(len(data)), &handle)
	})
	if err != nil {
		return nil, err
	}
	return wrapVrfKey(handle)
}

// VrfSecretKeyFromCacheBytes loads a leanVRF secret key from its seed, authentic public key, and cache.
func VrfSecretKeyFromCacheBytes(seed Seed, publicKey VrfPublicKey, cache []byte) (*VrfSecretKey, error) {
	var handle *C.exv_vrf_secret_key
	err := call(func() C.int32_t {
		return C.exv_vrf_secret_key_from_cache_bytes(
			bytesPtr(seed[:]), C.size_t(len(seed)),
			bytesPtr(publicKey[:]), C.size_t(len(publicKey)),
			bytesPtr(cache), C.size_t(len(cache)),
			&handle,
		)
	})
	if err != nil {
		return nil, err
	}
	return wrapVrfKey(handle)
}

func wrapVrfKey(handle *C.exv_vrf_secret_key) (*VrfSecretKey, error) {
	if handle == nil {
		return nil, errors.New("ethxmssvrf: native operation returned a null VRF secret-key handle")
	}
	return &VrfSecretKey{ptr: handle}, nil
}

// ToBytes returns the 32-byte secret seed.
func (k *VrfSecretKey) ToBytes() (Seed, error) {
	var out Seed
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "VRF secret key", func(buf *C.exv_buffer) C.int32_t {
		return C.exv_vrf_secret_key_to_bytes(ptr, buf)
	})
	return out, err
}

// CacheToBytes returns the key's cache (no secrets) for VrfSecretKeyFromCacheBytes.
func (k *VrfSecretKey) CacheToBytes() ([]byte, error) {
	ptr, release, err := k.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return callBuffer(func(buf *C.exv_buffer) C.int32_t {
		return C.exv_vrf_secret_key_cache_to_bytes(ptr, buf)
	})
}

// PublicKey returns the 40-byte VRF public key (Merkle root).
func (k *VrfSecretKey) PublicKey() (VrfPublicKey, error) {
	var out VrfPublicKey
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "VRF public key", func(buf *C.exv_buffer) C.int32_t {
		return C.exv_vrf_secret_key_public_key(ptr, buf)
	})
	return out, err
}

// Slots returns the inclusive range [first, last] of slots covered by this key.
func (k *VrfSecretKey) Slots() (uint32, uint32, error) {
	ptr, release, err := k.acquire()
	if err != nil {
		return 0, 0, err
	}
	defer release()
	var first, last C.uint32_t
	if err := call(func() C.int32_t { return C.exv_vrf_secret_key_slots(ptr, &first, &last) }); err != nil {
		return 0, 0, err
	}
	return uint32(first), uint32(last), nil
}

// Prove produces a 1320-byte VRF proof for slot.
func (k *VrfSecretKey) Prove(slot uint32) (VrfProof, error) {
	var out VrfProof
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "VRF proof", func(buf *C.exv_buffer) C.int32_t {
		return C.exv_vrf_secret_key_prove(ptr, C.uint32_t(slot), buf)
	})
	return out, err
}

// Close frees the native VRF secret key handle. Calling Close more than once is safe.
func (k *VrfSecretKey) Close() error {
	if k == nil {
		return nil
	}
	k.mu.Lock()
	ptr := k.ptr
	k.ptr = nil
	k.mu.Unlock()
	if ptr != nil {
		C.exv_vrf_secret_key_destroy(ptr)
	}
	return nil
}

// VrfVerify checks whether proof opens slot under publicKey.
// Returns an error wrapping ErrInvalidVrfProof when the proof does not verify.
func VrfVerify(publicKey VrfPublicKey, slot uint64, proof VrfProof) error {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	status := C.exv_vrf_verify(
		bytesPtr(publicKey[:]), C.size_t(len(publicKey)),
		C.uint64_t(slot),
		bytesPtr(proof[:]), C.size_t(len(proof)),
	)
	if status == statusOK {
		return nil
	}
	if status == statusInvalid {
		if msg := readLastErrorMessage(); msg != "" {
			return fmt.Errorf("%w: %s", ErrInvalidVrfProof, msg)
		}
		return ErrInvalidVrfProof
	}
	return lastError(status)
}

// ---------------------------------------------------------------------------
// Internal FFI helpers
// ---------------------------------------------------------------------------

func bytesPtr(b []byte) *C.uint8_t {
	if len(b) == 0 {
		return nil
	}
	return (*C.uint8_t)(unsafe.Pointer(&b[0]))
}

func call(fn func() C.int32_t) error {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	status := fn()
	if status == statusOK {
		return nil
	}
	return lastError(status)
}

func callBuffer(fn func(*C.exv_buffer) C.int32_t) ([]byte, error) {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	var buf C.exv_buffer
	status := fn(&buf)
	if status != statusOK {
		return nil, lastError(status)
	}
	return takeBuffer(buf)
}

func callFixed(dst []byte, kind string, fn func(*C.exv_buffer) C.int32_t) error {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	var buf C.exv_buffer
	status := fn(&buf)
	if status != statusOK {
		return lastError(status)
	}
	if buf.data != nil && buf.len != 0 {
		defer C.exv_buffer_free(buf.data, buf.len)
	}
	if uint64(buf.len) != uint64(len(dst)) {
		return fmt.Errorf("ethxmssvrf: unexpected %s length %d (expected %d)", kind, uint64(buf.len), len(dst))
	}
	if buf.len > 0 && buf.data == nil {
		return fmt.Errorf("ethxmssvrf: native %s buffer is null with non-zero length %d", kind, uint64(buf.len))
	}
	if len(dst) > 0 {
		copy(dst, unsafe.Slice((*byte)(unsafe.Pointer(buf.data)), len(dst)))
	}
	return nil
}

func readLastErrorMessage() string {
	var buf C.exv_buffer
	if C.exv_last_error(&buf) != statusOK {
		return ""
	}
	raw, err := takeBuffer(buf)
	if err != nil || len(raw) == 0 {
		return ""
	}
	return string(raw)
}

func lastError(status C.int32_t) error {
	if msg := readLastErrorMessage(); msg != "" {
		return errors.New("ethxmssvrf: " + msg)
	}
	return fmt.Errorf("ethxmssvrf: native operation failed with status %d", int(status))
}

func takeBuffer(buf C.exv_buffer) ([]byte, error) {
	if buf.data != nil && buf.len != 0 {
		defer C.exv_buffer_free(buf.data, buf.len)
	}
	length := uint64(buf.len)
	if length == 0 {
		return nil, nil
	}
	if buf.data == nil {
		return nil, fmt.Errorf("ethxmssvrf: native buffer is null with non-zero length %d", length)
	}
	if length > maxBufferLen {
		return nil, fmt.Errorf("ethxmssvrf: native buffer length %d exceeds limit %d", length, maxBufferLen)
	}
	n := int(length)
	src := unsafe.Slice((*byte)(unsafe.Pointer(buf.data)), n)
	out := make([]byte, n)
	copy(out, src)
	return out, nil
}
