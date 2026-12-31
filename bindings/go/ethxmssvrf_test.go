//go:build cgo

package ethxmssvrf

import (
	"encoding/binary"
	"encoding/hex"
	"errors"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

var (
	_ io.Closer = (*XmssSecretKey)(nil)
	_ io.Closer = (*VrfSecretKey)(nil)
)

func TestXmssSignsAndVerifiesAcrossRange(t *testing.T) {
	var seed Seed
	for i := range seed {
		seed[i] = 7
	}
	var message, other XmssMessage
	for i := range message {
		message[i] = 0x42
		other[i] = 0x43
	}

	if _, err := XmssSecretKeyFromSeed(seed, 33); err == nil {
		t.Fatal("expected error for b = 33")
	}

	key, err := XmssSecretKeyFromSeed(seed, 3)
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

	if err := key.PrepareSubtree(8); err == nil {
		t.Fatal("expected error preparing subtree outside range")
	}
	if err := key.PrepareSubtree(5); err != nil {
		t.Fatalf("PrepareSubtree(5) failed: %v", err)
	}
	if err := key.PrepareSubtree(5); err != nil {
		t.Fatalf("idempotent PrepareSubtree(5) failed: %v", err)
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

	if err := XmssVerify(pk, message, sig); err != nil {
		t.Fatalf("valid signature rejected: %v", err)
	}
	if err := XmssVerify(pk, other, sig); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("wrong message: err = %v, want ErrInvalidSignature", err)
	}
	moved := sig
	binary.BigEndian.PutUint32(moved[:4], 6)
	if err := XmssVerify(pk, message, moved); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("moved leaf index: err = %v, want ErrInvalidSignature", err)
	}

	cache, err := key.CacheToBytes()
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := XmssSecretKeyFromCacheBytes(seed, pk, cache)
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
	if _, err := XmssSecretKeyFromCacheBytes(seed, pk, cache[1:]); err == nil {
		t.Fatal("truncated cache accepted")
	}

	if err := loaded.Close(); err != nil {
		t.Fatal(err)
	}
	if err := loaded.Close(); err != nil {
		t.Fatal(err)
	}
	if _, err := loaded.PublicKey(); !errors.Is(err, ErrClosed) {
		t.Fatalf("closed key PublicKey err = %v, want ErrClosed", err)
	}
	if err := loaded.PrepareSubtree(0); !errors.Is(err, ErrClosed) {
		t.Fatalf("closed key PrepareSubtree err = %v, want ErrClosed", err)
	}
	var nilKey *XmssSecretKey
	if err := nilKey.PrepareSubtree(0); !errors.Is(err, ErrClosed) {
		t.Fatalf("nil key PrepareSubtree err = %v, want ErrClosed", err)
	}
}

func TestVrfProvesAndVerifies(t *testing.T) {
	var seed Seed
	for i := range seed {
		seed[i] = 9
	}
	pinnedHex := "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca"

	if _, err := VrfSecretKeyFromSeed(seed, 5, 4); err == nil {
		t.Fatal("expected error for empty range")
	}

	key, err := VrfSecretKeyFromSeed(seed, 100, 199)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Close()

	first, last, err := key.Slots()
	if err != nil {
		t.Fatal(err)
	}
	if first != 100 || last != 199 {
		t.Fatalf("slots = (%d, %d), want (100, 199)", first, last)
	}

	pk, err := key.PublicKey()
	if err != nil {
		t.Fatal(err)
	}
	if hex.EncodeToString(pk[:]) != pinnedHex {
		t.Fatalf("VRF root mismatch: got %x, want %s", pk, pinnedHex)
	}

	if _, err := key.Prove(99); err == nil {
		t.Fatal("expected error proving slot 99")
	}
	if _, err := key.Prove(200); err == nil {
		t.Fatal("expected error proving slot 200")
	}

	proof, err := key.Prove(150)
	if err != nil {
		t.Fatal(err)
	}
	if err := VrfVerify(pk, 150, proof); err != nil {
		t.Fatalf("valid VRF proof rejected: %v", err)
	}
	if err := VrfVerify(pk, 151, proof); !errors.Is(err, ErrInvalidVrfProof) {
		t.Fatalf("wrong slot: err = %v, want ErrInvalidVrfProof", err)
	}
	if err := VrfVerify(pk, 150+(1<<32), proof); !errors.Is(err, ErrInvalidVrfProof) {
		t.Fatalf("high slot: err = %v, want ErrInvalidVrfProof", err)
	}
	if proof.Output() != VrfOutput(proof[:VrfOutputLen]) {
		t.Fatal("Output() mismatch")
	}

	cache, err := key.CacheToBytes()
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := VrfSecretKeyFromCacheBytes(seed, pk, cache)
	if err != nil {
		t.Fatal(err)
	}
	defer loaded.Close()
	proof2, err := loaded.Prove(150)
	if err != nil {
		t.Fatal(err)
	}
	if proof2 != proof {
		t.Fatal("cached VRF key produced different proof")
	}
	if _, err := VrfSecretKeyFromCacheBytes(seed, pk, cache[1:]); err == nil {
		t.Fatal("truncated VRF cache accepted")
	}
}

func TestXmssKnownAnswer(t *testing.T) {
	data, err := os.ReadFile(filepath.Join("..", "..", "tests", "lean_xmss", "known_answer.hex"))
	if err != nil {
		t.Fatal(err)
	}
	fields := strings.Fields(string(data))
	pkBytes := unhex(t, fields[0])
	sigBytes := unhex(t, fields[1])
	var pk XmssPublicKey
	var sig XmssSignature
	var msg XmssMessage
	copy(pk[:], pkBytes)
	copy(sig[:], sigBytes)
	for i := range msg {
		msg[i] = byte((7*i + 3) % 256)
	}
	if err := XmssVerify(pk, msg, sig); err != nil {
		t.Fatalf("known answer rejected: %v", err)
	}

	pkBad := pk
	pkBad[0] ^= 1
	if err := XmssVerify(pkBad, msg, sig); !errors.Is(err, ErrInvalidSignature) {
		t.Fatalf("tampered pk: err = %v, want ErrInvalidSignature", err)
	}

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
		var rpk XmssPublicKey
		var rmsg XmssMessage
		var rsig XmssSignature
		copy(rpk[:], raw[:XmssPublicKeyLen])
		copy(rmsg[:], raw[XmssPublicKeyLen:XmssPublicKeyLen+XmssMessageLen])
		copy(rsig[:], raw[XmssPublicKeyLen+XmssMessageLen:])
		if err := XmssVerify(rpk, rmsg, rsig); !errors.Is(err, ErrInvalidSignature) {
			t.Fatalf("reject vector %q: err = %v, want ErrInvalidSignature", name, err)
		}
	}
}

func TestVrfKnownAnswersAndRejects(t *testing.T) {
	vrfDir := filepath.Join("..", "..", "tests", "lean_vrf")
	validData, err := os.ReadFile(filepath.Join(vrfDir, "known_answer.hex"))
	if err != nil {
		t.Fatal(err)
	}
	validLines := strings.Split(strings.TrimSpace(string(validData)), "\n")
	if len(validLines) != 4 {
		t.Fatalf("expected 4 VRF valid vectors, got %d", len(validLines))
	}
	for _, line := range validLines {
		p := strings.Fields(line)
		name := p[0]
		var seed Seed
		copy(seed[:], unhex(t, p[1]))
		first, err := strconv.ParseUint(p[2], 10, 32)
		if err != nil {
			t.Fatal(err)
		}
		last, err := strconv.ParseUint(p[3], 10, 32)
		if err != nil {
			t.Fatal(err)
		}
		slot, err := strconv.ParseUint(p[4], 10, 32)
		if err != nil {
			t.Fatal(err)
		}
		var expectedPk VrfPublicKey
		var expectedProof VrfProof
		copy(expectedPk[:], unhex(t, p[5]))
		copy(expectedProof[:], unhex(t, p[6]))

		key, err := VrfSecretKeyFromSeed(seed, uint32(first), uint32(last))
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		pk, err := key.PublicKey()
		if err != nil {
			key.Close()
			t.Fatalf("%s: %v", name, err)
		}
		if pk != expectedPk {
			key.Close()
			t.Fatalf("%s: pk mismatch", name)
		}
		proof, err := key.Prove(uint32(slot))
		if err != nil {
			key.Close()
			t.Fatalf("%s: %v", name, err)
		}
		if proof != expectedProof {
			key.Close()
			t.Fatalf("%s: proof mismatch", name)
		}
		if err := VrfVerify(expectedPk, slot, proof); err != nil {
			key.Close()
			t.Fatalf("%s: valid proof rejected: %v", name, err)
		}
		cache, err := key.CacheToBytes()
		key.Close()
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		loaded, err := VrfSecretKeyFromCacheBytes(seed, expectedPk, cache)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		proof2, err := loaded.Prove(uint32(slot))
		loaded.Close()
		if err != nil || proof2 != expectedProof {
			t.Fatalf("%s: cached key proof mismatch: %v", name, err)
		}
	}

	rejectData, err := os.ReadFile(filepath.Join(vrfDir, "known_answer_rejects.hex"))
	if err != nil {
		t.Fatal(err)
	}
	rejectLines := strings.Split(strings.TrimSpace(string(rejectData)), "\n")
	if len(rejectLines) != 11 {
		t.Fatalf("expected 11 VRF reject vectors, got %d", len(rejectLines))
	}
	for _, line := range rejectLines {
		p := strings.Fields(line)
		name := p[0]
		var pk VrfPublicKey
		var proof VrfProof
		copy(pk[:], unhex(t, p[1]))
		slot, err := strconv.ParseUint(p[2], 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		copy(proof[:], unhex(t, p[3]))
		if err := VrfVerify(pk, slot, proof); !errors.Is(err, ErrInvalidVrfProof) {
			t.Fatalf("VRF reject vector %q: err = %v, want ErrInvalidVrfProof", name, err)
		}
	}
}

func TestCopiedKeyValuesShareOwnership(t *testing.T) {
	xmssSeed := Seed{0x21}
	xmssKey, err := XmssSecretKeyFromSeed(xmssSeed, 2)
	if err != nil {
		t.Fatal(err)
	}
	xmssCopy := *xmssKey
	if err := xmssKey.Close(); err != nil {
		t.Fatal(err)
	}
	if err := xmssCopy.Close(); err != nil {
		t.Fatal(err)
	}
	if _, err := xmssCopy.PublicKey(); !errors.Is(err, ErrClosed) {
		t.Fatalf("copied XMSS key after Close: err = %v, want ErrClosed", err)
	}

	vrfSeed := Seed{0x22}
	vrfKey, err := VrfSecretKeyFromSeed(vrfSeed, 0, 7)
	if err != nil {
		t.Fatal(err)
	}
	vrfCopy := *vrfKey
	if err := vrfKey.Close(); err != nil {
		t.Fatal(err)
	}
	if err := vrfCopy.Close(); err != nil {
		t.Fatal(err)
	}
	if _, err := vrfCopy.PublicKey(); !errors.Is(err, ErrClosed) {
		t.Fatalf("copied VRF key after Close: err = %v, want ErrClosed", err)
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
