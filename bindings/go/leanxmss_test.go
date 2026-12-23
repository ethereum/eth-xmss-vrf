//go:build cgo

package leanxmss

import (
	"encoding/binary"
	"encoding/hex"
	"errors"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

var _ io.Closer = (*SecretKey)(nil)

func TestSignsAndVerifiesAcrossRange(t *testing.T) {
	var seed Seed
	for i := range seed {
		seed[i] = 7
	}
	var message, other Message
	for i := range message {
		message[i] = 0x42
		other[i] = 0x43
	}

	if _, err := SecretKeyFromSeedPruned(seed, 33); err == nil {
		t.Fatal("expected error for b = 33")
	}

	key, err := SecretKeyFromSeedPruned(seed, 3)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Close()

	first, last, err := key.LeafIndices()
	if err != nil {
		t.Fatal(err)
	}
	if first != 0 || last != 7 {
		t.Fatalf("leaf indices = (%d, %d), want (0, 7)", first, last)
	}

	rawSeed, err := key.ToBytes()
	if err != nil {
		t.Fatal(err)
	}
	if rawSeed != seed {
		t.Fatal("ToBytes did not return seed")
	}

	pk, err := key.PublicKey()
	if err != nil {
		t.Fatal(err)
	}

	if _, err := key.Sign(message, 8); err == nil {
		t.Fatal("expected error signing outside range")
	}

	sig, err := key.Sign(message, 5)
	if err != nil {
		t.Fatal(err)
	}
	if sig.LeafIndex() != 5 {
		t.Fatalf("signature leaf index = %d, want 5", sig.LeafIndex())
	}

	if err := Verify(pk, message, sig); err != nil {
		t.Fatalf("valid signature rejected: %v", err)
	}
	if err := Verify(pk, other, sig); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("wrong message: err = %v, want ErrInvalidSignature", err)
	}
	moved := sig
	binary.BigEndian.PutUint32(moved[:4], 6)
	if err := Verify(pk, message, moved); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("moved leaf index: err = %v, want ErrInvalidSignature", err)
	}

	// Cache round trip.
	cache, err := key.CacheToBytes()
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := SecretKeyFromCacheBytes(seed, pk, cache)
	if err != nil {
		t.Fatal(err)
	}
	defer loaded.Close()
	sig2, err := loaded.Sign(message, 5)
	if err != nil {
		t.Fatal(err)
	}
	if sig2 != sig {
		t.Fatal("cached key produced different signature")
	}
	if _, err := SecretKeyFromCacheBytes(seed, pk, cache[1:]); err == nil {
		t.Fatal("truncated cache accepted")
	}

	// Closing invalidates subsequent calls and is idempotent.
	if err := loaded.Close(); err != nil {
		t.Fatal(err)
	}
	if err := loaded.Close(); err != nil {
		t.Fatal(err)
	}
	if _, err := loaded.PublicKey(); !errors.Is(err, ErrClosed) {
		t.Fatalf("closed key PublicKey err = %v, want ErrClosed", err)
	}
}

func TestKnownAnswer(t *testing.T) {
	data, err := os.ReadFile(filepath.Join("..", "..", "tests", "lean_xmss", "known_answer.hex"))
	if err != nil {
		t.Fatal(err)
	}
	fields := strings.Fields(string(data))
	pkBytes := unhex(t, fields[0])
	sigBytes := unhex(t, fields[1])
	var pk PublicKey
	var sig Signature
	var msg Message
	copy(pk[:], pkBytes)
	copy(sig[:], sigBytes)
	for i := range msg {
		msg[i] = byte((7*i + 3) % 256)
	}
	if err := Verify(pk, msg, sig); err != nil {
		t.Fatalf("known answer rejected: %v", err)
	}
	if ProtocolVersion() < 1 {
		t.Fatalf("ProtocolVersion = %d, want >= 1", ProtocolVersion())
	}

	// Verify rejects tampered pk.
	pkBad := pk
	pkBad[0] ^= 1
	if err := Verify(pkBad, msg, sig); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("tampered pk: err = %v, want ErrInvalidSignature", err)
	}

	// Every case in known_answer_rejects.hex must be rejected.
	rejectData, err := os.ReadFile(filepath.Join("..", "..", "tests", "lean_xmss", "known_answer_rejects.hex"))
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSpace(string(rejectData)), "\n")
	if len(lines) != 11 {
		t.Fatalf("expected 11 reject vectors, got %d", len(lines))
	}
	for _, line := range lines {
		parts := strings.Fields(line)
		name := parts[0]
		raw := unhex(t, strings.Join(parts[1:], ""))
		var rpk PublicKey
		var rmsg Message
		var rsig Signature
		copy(rpk[:], raw[:PublicKeyLen])
		copy(rmsg[:], raw[PublicKeyLen:PublicKeyLen+MessageLen])
		copy(rsig[:], raw[PublicKeyLen+MessageLen:])
		if err := Verify(rpk, rmsg, rsig); !errors.Is(err, ErrInvalidSignature) {
			t.Fatalf("reject vector %q: err = %v, want ErrInvalidSignature", name, err)
		}
	}
}

func unhex(t *testing.T, s string) []byte {
	t.Helper()
	out, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("invalid hex: %v", err)
	}
	return out
}
