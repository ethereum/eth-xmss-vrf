module

public import EthXmss.Spec.Keccak

/-!
# SHAKE256

FIPS 202 SHAKE256 sponge over `EthXmss.Semantics.keccakF1600`: rate `136` bytes, domain-separation
padding `0x1F ‖ 0^* ‖ 0x80` (or `0x9F` when `135` bytes remain in the last block), squeezed to any
requested byte length.
-/

@[expose] public section

namespace EthVRF.Shake

open EthXmss.Semantics EthXmss.Protocol.KeccakHash

/-- SHAKE256's first padding byte (FIPS 202, Sections 6.2 and B.2). -/
def padFirst : UInt8 := 0x1F

/-- Pads the final block (`0` to `135` remaining bytes) with `0x1F ‖ 0^* ‖ 0x80`. -/
def padBlock (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ padFirst)).modify (rate - 1) (· ^^^ padLast)

/-- Extracts the 136-byte rate of a Keccak state (first 17 little-endian 64-bit lanes). -/
def rateBytes (state : KeccakState) : List UInt8 :=
  (List.range 17).flatMap fun i => wordBytes (Keccak.lane state i)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Absorbs `wholeBlockCount` full 136-byte blocks followed by the padded final block. -/
def absorbWith : Nat → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbWith wholeBlockCount state (data.drop rate)

/-- Squeezes `more + 1` rate blocks (`136` bytes each). -/
def squeezeWith : Nat → KeccakState → m (List UInt8)
  | 0, state => pure (rateBytes state)
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeWith more next
    pure (rateBytes state ++ rest)

/-- SHAKE256 over a permutation `π`, squeezed to `outputBytes` bytes. -/
def shake256With (data : List UInt8) (outputBytes : Nat) : m (List UInt8) := do
  if outputBytes = 0 then
    pure []
  else
    let state ← absorbWith π (data.length / rate) (Vector.replicate 25 0) data
    let raw ← squeezeWith π ((outputBytes - 1) / rate) state
    pure (raw.take outputBytes)

end With

/-- SHAKE256 squeezed to `outputBytes` bytes over concrete `Keccak-f[1600]`. -/
def shake256 (data : List UInt8) (outputBytes : Nat) : List UInt8 :=
  Id.run (shake256With (fun s => pure (keccakF1600 s)) data outputBytes)

end EthVRF.Shake
