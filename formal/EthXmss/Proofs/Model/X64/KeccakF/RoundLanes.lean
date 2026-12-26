module

public import EthXmss.Proofs.Model.X64.KeccakF.Inv

/-!
# Bitvector representation of a Keccak-f[1600] round (x86-64 shared helper)
-/

namespace EthXmss.Model.X64.KeccakF

open EthXmss.Model.X64.Sym EthXmss.Model.Keccak EthXmss.Semantics

public section

/-- A rotation count of a literal below 64 is the literal. -/
theorem shiftCount_lit {n : Nat} (h : n < 64) : shiftCount .W64 (BitVec.ofNat 64 n) = n := by
  have h8 : Width.W8.bits = 8 := rfl
  simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h8]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

@[expose] def thetaBV (c : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  c ((x + 4) % 5) ^^^ (c ((x + 1) % 5)).rotateLeft 1

@[expose] def tBV (a c : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  a i ^^^ thetaBV c (i % 5)

@[expose] def bBV (a c : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => tBV a c 0
  | 1 => (tBV a c 6).rotateLeft 44
  | 2 => (tBV a c 12).rotateLeft 43
  | 3 => (tBV a c 18).rotateLeft 21
  | 4 => (tBV a c 24).rotateLeft 14
  | 5 => (tBV a c 3).rotateLeft 28
  | 6 => (tBV a c 9).rotateLeft 20
  | 7 => (tBV a c 10).rotateLeft 3
  | 8 => (tBV a c 16).rotateLeft 45
  | 9 => (tBV a c 22).rotateLeft 61
  | 10 => (tBV a c 1).rotateLeft 1
  | 11 => (tBV a c 7).rotateLeft 6
  | 12 => (tBV a c 13).rotateLeft 25
  | 13 => (tBV a c 19).rotateLeft 8
  | 14 => (tBV a c 20).rotateLeft 18
  | 15 => (tBV a c 4).rotateLeft 27
  | 16 => (tBV a c 5).rotateLeft 36
  | 17 => (tBV a c 11).rotateLeft 10
  | 18 => (tBV a c 17).rotateLeft 15
  | 19 => (tBV a c 23).rotateLeft 56
  | 20 => (tBV a c 2).rotateLeft 62
  | 21 => (tBV a c 8).rotateLeft 55
  | 22 => (tBV a c 14).rotateLeft 39
  | 23 => (tBV a c 15).rotateLeft 41
  | 24 => (tBV a c 21).rotateLeft 2
  | _ => 0

@[expose] def roundBV (a c : Nat → BitVec 64) (rc : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 0 then (bBV a c 0 ^^^ (~~~ bBV a c 1 &&& bBV a c 2)) ^^^ rc
  else bBV a c j ^^^
    (~~~ bBV a c (j - j % 5 + (j + 1) % 5) &&& bBV a c (j - j % 5 + (j + 2) % 5))

theorem tC_toBV (a c : Nat → UInt64) (i : Nat) :
    (tC a c i).toBitVec = tBV (fun j => (a j).toBitVec) (fun j => (c j).toBitVec) i := by
  simp only [tC, tBV, thetaD, thetaBV, UInt64.toBitVec_xor,
    toBitVec_rot_left _ (by decide : 1 < 64)]

theorem bC_toBV (a c : Nat → UInt64) (j : Nat) :
    (bC a c j).toBitVec = bBV (fun k => (a k).toBitVec) (fun k => (c k).toBitVec) j := by
  by_cases hj : j < 25
  · interval_cases j <;>
      simp (disch := decide) only [bC, bBV, rot_zero, toBitVec_rot_left, tC_toBV]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 25 := ⟨j - 25, by omega⟩
    rfl

theorem roundCL_toBV (a c : Nat → UInt64) (rc : UInt64) (j : Nat) :
    (roundCL a c rc j).toBitVec =
      roundBV (fun k => (a k).toBitVec) (fun k => (c k).toBitVec) rc.toBitVec j := by
  unfold roundCL roundBV
  split <;> simp only [chi, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    UInt64.toBitVec_not, bC_toBV]

end

end EthXmss.Model.X64.KeccakF
