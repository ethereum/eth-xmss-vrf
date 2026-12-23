//go:build cgo

package leanxmss

import (
	"bytes"
	"encoding/binary"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSignsAndVerifiesAcrossRange(t *testing.T) {
	var seed [32]byte
	for i := range seed {
		seed[i] = 7
	}
	var message, other [40]byte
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
	if binary.BigEndian.Uint32(sig[:4]) != 5 {
		t.Fatalf("signature leaf index = %d, want 5", binary.BigEndian.Uint32(sig[:4]))
	}

	if err := Verify(pk, message, sig); err != nil {
		t.Fatalf("valid signature rejected: %v", err)
	}
	if err := Verify(pk, other, sig); err == nil {
		t.Fatal("wrong message accepted")
	}
	moved := sig
	binary.BigEndian.PutUint32(moved[:4], 6)
	if err := Verify(pk, message, moved); err == nil {
		t.Fatal("moved leaf index accepted")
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

	// Closing invalidates subsequent calls.
	loaded.Close()
	loaded.Close()
	if _, err := loaded.PublicKey(); err == nil {
		t.Fatal("closed key still returned public key")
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
	var pk [40]byte
	var sig Signature
	var msg [40]byte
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
	// Verify rejects tampered pk
	pkBad := pk
	pkBad[0] ^= 1
	if err := Verify(pkBad, msg, sig); err == nil {
		t.Fatal("tampered pk accepted")
	}
	if bytes.Equal(pk[:], pkBad[:]) {
		t.Fatal("unreachable")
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
		var rpk, rmsg [40]byte
		var rsig Signature
		copy(rpk[:], raw[:40])
		copy(rmsg[:], raw[40:80])
		copy(rsig[:], raw[80:])
		if err := Verify(rpk, rmsg, rsig); err == nil {
			t.Fatalf("reject vector %q unexpectedly verified", name)
		}
	}
}

func unhex(t *testing.T, s string) []byte {
	t.Helper()
	out := make([]byte, len(s)/2)
	for i := 0; i < len(out); i++ {
		hi := fromHexNibble(t, s[2*i])
		lo := fromHexNibble(t, s[2*i+1])
		out[i] = (hi << 4) | lo
	}
	return out
}

func fromHexNibble(t *testing.T, b byte) byte {
	t.Helper()
	switch {
	case b >= '0' && b <= '9':
		return b - '0'
	case b >= 'a' && b <= 'f':
		return b - 'a' + 10
	case b >= 'A' && b <= 'F':
		return b - 'A' + 10
	default:
		t.Fatalf("invalid hex char %q", b)
		return 0
	}
}
