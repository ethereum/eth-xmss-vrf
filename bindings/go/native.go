//go:build cgo

// Package leanxmss provides Go bindings for leanXMSS post-quantum signatures.
//
// On Linux amd64 and arm64, verification runs machine code whose instructions are proved in Lean,
// and the final link must keep them as they are. cgo does not allow -Wl,--no-relax in #cgo
// LDFLAGS, so set it for every go build, go test and go install that links this package:
//
//	CGO_LDFLAGS=-Wl,--no-relax go build ./...
package leanxmss

// #cgo CFLAGS: -I${SRCDIR}/internal/native/include
// #include "lean_xmss_native.h"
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
	// PublicKeyLen is the byte length of an encoded leanXMSS public key.
	PublicKeyLen = 40
	// MessageLen is the byte length of a message signed by leanXMSS.
	MessageLen = 40
	// SeedLen is the byte length of a leanXMSS secret seed.
	SeedLen = 32
	// SignatureLen is the byte length of an encoded leanXMSS signature.
	SignatureLen = 2264

	statusOK               = C.int32_t(0)
	statusInvalidSignature = C.int32_t(3)
	maxBufferLen           = uint64(1<<31 - 1)
	nativeErrorFormat      = "leanxmss: native operation failed with status %d"
)

var (
	// ErrClosed is returned when a method is called on a nil or closed SecretKey.
	ErrClosed = errors.New("leanxmss: secret key is closed")
	// ErrInvalidSignature is returned by Verify when a signature does not verify.
	ErrInvalidSignature = errors.New("leanxmss: invalid signature")
)

func init() {
	// The ABI revision marker: a library of another revision fails to link here.
	C.lxmss_abi_1()
}

// PublicKey is an encoded 40-byte leanXMSS public key (public parameter || Merkle root).
type PublicKey [PublicKeyLen]byte

// Message is a 40-byte message signed by leanXMSS.
type Message [MessageLen]byte

// Seed is a 32-byte leanXMSS secret seed.
type Seed [SeedLen]byte

// Signature is an encoded 2264-byte leanXMSS signature. Its first four bytes are the leaf index
// it was made at, big-endian.
type Signature [SignatureLen]byte

// LeafIndex returns the leaf index carried in the first four bytes of the signature.
func (s Signature) LeafIndex() uint32 {
	return binary.BigEndian.Uint32(s[:4])
}

// SecretKey owns a stateful leanXMSS secret key in the native bridge. Never sign two different
// messages at the same leaf index. Call Close when finished.
type SecretKey struct {
	mu  sync.RWMutex
	ptr *C.lxmss_secret_key
}

func (k *SecretKey) acquire() (*C.lxmss_secret_key, func(), error) {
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

// ProtocolVersion returns the wire-format protocol version.
func ProtocolVersion() uint32 {
	return uint32(C.lxmss_protocol_version())
}

// GenerateSecretKey generates a full leanXMSS secret key from fresh randomness.
// Slow: it hashes all 2^32 one-time keys, so keep its cache.
func GenerateSecretKey() (*SecretKey, error) {
	var handle *C.lxmss_secret_key
	if err := call(func() C.int32_t { return C.lxmss_secret_key_generate(&handle) }); err != nil {
		return nil, err
	}
	return wrapKey(handle)
}

// SecretKeyFromSeed derives a full leanXMSS secret key from its 32-byte seed.
func SecretKeyFromSeed(seed Seed) (*SecretKey, error) {
	return SecretKeyFromBytes(seed[:])
}

// SecretKeyFromSeedPruned derives a leanXMSS secret key with leaf indices [0, 2^b - 1] only, for
// testnets. Never use one seed with two values of b. Fails if b > 32.
func SecretKeyFromSeedPruned(seed Seed, b uint32) (*SecretKey, error) {
	var handle *C.lxmss_secret_key
	err := call(func() C.int32_t {
		return C.lxmss_secret_key_from_seed_pruned(bytesPtr(seed[:]), C.size_t(len(seed)), C.uint32_t(b), &handle)
	})
	if err != nil {
		return nil, err
	}
	return wrapKey(handle)
}

// SecretKeyFromBytes builds a full leanXMSS secret key from its 32-byte seed.
func SecretKeyFromBytes(data []byte) (*SecretKey, error) {
	var handle *C.lxmss_secret_key
	err := call(func() C.int32_t {
		return C.lxmss_secret_key_from_bytes(bytesPtr(data), C.size_t(len(data)), &handle)
	})
	if err != nil {
		return nil, err
	}
	return wrapKey(handle)
}

// SecretKeyFromCacheBytes loads a leanXMSS secret key, pruned or not, from its 32-byte seed,
// authentic 40-byte public key, and tree cache from CacheToBytes.
func SecretKeyFromCacheBytes(seed Seed, publicKey PublicKey, cache []byte) (*SecretKey, error) {
	var handle *C.lxmss_secret_key
	err := call(func() C.int32_t {
		return C.lxmss_secret_key_from_cache_bytes(
			bytesPtr(seed[:]), C.size_t(len(seed)),
			bytesPtr(publicKey[:]), C.size_t(len(publicKey)),
			bytesPtr(cache), C.size_t(len(cache)),
			&handle,
		)
	})
	if err != nil {
		return nil, err
	}
	return wrapKey(handle)
}

func wrapKey(handle *C.lxmss_secret_key) (*SecretKey, error) {
	if handle == nil {
		return nil, errors.New("leanxmss: native operation returned a null secret-key handle")
	}
	return &SecretKey{ptr: handle}, nil
}

// ToBytes returns the 32-byte secret seed.
func (k *SecretKey) ToBytes() (Seed, error) {
	var out Seed
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "secret key", func(buf *C.lxmss_buffer) C.int32_t {
		return C.lxmss_secret_key_to_bytes(ptr, buf)
	})
	return out, err
}

// CacheToBytes returns the key's cache (no secrets) for SecretKeyFromCacheBytes.
func (k *SecretKey) CacheToBytes() ([]byte, error) {
	ptr, release, err := k.acquire()
	if err != nil {
		return nil, err
	}
	defer release()
	return callBuffer(func(buf *C.lxmss_buffer) C.int32_t {
		return C.lxmss_secret_key_cache_to_bytes(ptr, buf)
	})
}

// PublicKey returns the 40-byte public key.
func (k *SecretKey) PublicKey() (PublicKey, error) {
	var out PublicKey
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "public key", func(buf *C.lxmss_buffer) C.int32_t {
		return C.lxmss_secret_key_public_key(ptr, buf)
	})
	return out, err
}

// LeafIndices returns the inclusive range [first, last] of leaf indices the key signs at.
func (k *SecretKey) LeafIndices() (uint32, uint32, error) {
	ptr, release, err := k.acquire()
	if err != nil {
		return 0, 0, err
	}
	defer release()
	var first, last C.uint32_t
	if err := call(func() C.int32_t { return C.lxmss_secret_key_leaf_indices(ptr, &first, &last) }); err != nil {
		return 0, 0, err
	}
	return uint32(first), uint32(last), nil
}

// Sign signs a 40-byte message at leafIndex, returning a 2264-byte signature.
func (k *SecretKey) Sign(message Message, leafIndex uint32) (Signature, error) {
	var out Signature
	ptr, release, err := k.acquire()
	if err != nil {
		return out, err
	}
	defer release()
	err = callFixed(out[:], "signature", func(buf *C.lxmss_buffer) C.int32_t {
		return C.lxmss_secret_key_sign(ptr, bytesPtr(message[:]), C.size_t(len(message)), C.uint32_t(leafIndex), buf)
	})
	return out, err
}

// Close frees the native secret key handle. Calling Close more than once is safe.
// Implements io.Closer.
func (k *SecretKey) Close() error {
	if k == nil {
		return nil
	}
	k.mu.Lock()
	ptr := k.ptr
	k.ptr = nil
	k.mu.Unlock()
	if ptr != nil {
		C.lxmss_secret_key_destroy(ptr)
	}
	return nil
}

// Verify checks whether signature is a valid leanXMSS signature of message under publicKey.
// Returns an error wrapping ErrInvalidSignature when the signature does not verify.
func Verify(publicKey PublicKey, message Message, signature Signature) error {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	status := C.lxmss_verify(
		bytesPtr(publicKey[:]), C.size_t(len(publicKey)),
		bytesPtr(message[:]), C.size_t(len(message)),
		bytesPtr(signature[:]), C.size_t(len(signature)),
	)
	if status == statusOK {
		return nil
	}
	if status == statusInvalidSignature {
		if msg := readLastErrorMessage(); msg != "" {
			return fmt.Errorf("%w: %s", ErrInvalidSignature, msg)
		}
		return ErrInvalidSignature
	}
	return lastError(status)
}

func bytesPtr(b []byte) *C.uint8_t {
	if len(b) == 0 {
		return nil
	}
	return (*C.uint8_t)(unsafe.Pointer(&b[0]))
}

func call(fn func() C.int32_t) error {
	// Lock OS thread so lxmss_last_error reads this thread's thread-local error.
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	status := fn()
	if status == statusOK {
		return nil
	}
	return lastError(status)
}

func callBuffer(fn func(*C.lxmss_buffer) C.int32_t) ([]byte, error) {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	var buf C.lxmss_buffer
	status := fn(&buf)
	if status != statusOK {
		return nil, lastError(status)
	}
	return takeBuffer(buf)
}

// callFixed copies directly from the native buffer into dst without allocating an intermediate
// Go heap slice (important for secret key seeds) and always frees/wipes the native buffer.
func callFixed(dst []byte, kind string, fn func(*C.lxmss_buffer) C.int32_t) error {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	var buf C.lxmss_buffer
	status := fn(&buf)
	if status != statusOK {
		return lastError(status)
	}
	if buf.data != nil && buf.len != 0 {
		defer C.lxmss_buffer_free(buf.data, buf.len)
	}
	if uint64(buf.len) != uint64(len(dst)) {
		return fmt.Errorf("leanxmss: unexpected %s length %d (expected %d)", kind, uint64(buf.len), len(dst))
	}
	if buf.len > 0 && buf.data == nil {
		return fmt.Errorf("leanxmss: native %s buffer is null with non-zero length %d", kind, uint64(buf.len))
	}
	if len(dst) > 0 {
		copy(dst, unsafe.Slice((*byte)(unsafe.Pointer(buf.data)), len(dst)))
	}
	return nil
}

func readLastErrorMessage() string {
	var buf C.lxmss_buffer
	if C.lxmss_last_error(&buf) != statusOK {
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
		return errors.New("leanxmss: " + msg)
	}
	return fmt.Errorf(nativeErrorFormat, int(status))
}

func takeBuffer(buf C.lxmss_buffer) ([]byte, error) {
	if buf.data != nil && buf.len != 0 {
		defer C.lxmss_buffer_free(buf.data, buf.len)
	}
	length := uint64(buf.len)
	if length == 0 {
		return nil, nil
	}
	if buf.data == nil {
		return nil, fmt.Errorf("leanxmss: native buffer is null with non-zero length %d", length)
	}
	if length > maxBufferLen {
		return nil, fmt.Errorf("leanxmss: native buffer length %d exceeds limit %d", length, maxBufferLen)
	}
	n := int(length)
	src := unsafe.Slice((*byte)(unsafe.Pointer(buf.data)), n)
	out := make([]byte, n)
	copy(out, src)
	return out, nil
}
