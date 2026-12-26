module

public import EthXmss.Proofs.X64.KeccakF.Inv
public import EthXmss.Proofs.X64.KeccakF.Blocks
public import EthXmss.Proofs.Model.X64.KeccakF.RoundLanes

/-!
# The two halves of x86-64 `keccak_f`'s loop body compute Theta and Rho+Pi+Chi+Iota
-/

namespace EthXmss.Proofs.X64.KeccakF

open EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF EthXmss.Model.Keccak
open EthXmss.Semantics EthXmss.Asm.X64.Xmss

public section

private def parBV (a : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  a x ^^^ a (x + 5) ^^^ a (x + 10) ^^^ a (x + 15) ^^^ a (x + 20)

private theorem par_toBV (A : KeccakState) (x : Nat) :
    (par A x).toBitVec = parBV (fun j => (Keccak.lane A j).toBitVec) x := by
  simp only [par, parBV, UInt64.toBitVec_xor]

/-- **First half (`thetaHalf`)**: computes all 25 Theta-XORed lanes `t(j)` (with `rbp = rol(t(18), 21)`). -/
theorem theta_lanes [Labels] {env : Env} {m : MachineData} {S : SState} {x : Exit}
    (hx : exec thetaHalf startTheta = some (S, x)) (hm : Match env S m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 280)) {A : KeccakState}
    (hregs : AllOf (fun p : Reg64 × Nat => env.regs p.1 = (Keccak.lane A p.2).toBitVec) laneRegs)
    (hslots : AllOf (fun p : Nat × Nat => env.load 0 p.1 8 = (Keccak.lane A p.2).toBitVec) laneSlots) :
    AllOf (fun p : Reg64 × Nat =>
      m.regs.get64 p.1 = (tC (Keccak.lane A) (par A) p.2).toBitVec) midRegs ∧
    AllOf (fun p : Nat × Nat =>
      WordAt m.dmem (b + BitVec.ofNat 64 p.1)
        (tC (Keccak.lane A) (par A) p.2).toBitVec) midSlots ∧
    m.regs.get64 .rbp = (tC (Keccak.lane A) (par A) 18).toBitVec.rotateLeft 21 := by
  rw [thetaBody] at hx
  cases hx
  simp only [AllOf, laneRegs, laneSlots, midRegs, midSlots] at hregs hslots ⊢
  obtain ⟨h6, h7, h8, h10, h12, h13, h15, h16, h18, h19, h20, -⟩ := hregs
  obtain ⟨h0, h1, h2, h3, h4, h5, h9, h11, h14, h17, h21, h22, h23, h24, -⟩ := hslots
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩
  all_goals first
    | refine (hm.regs _ _ rfl).trans ?_
    | refine wordAt_of_eq (wordAt_write hm hb (by decide) rfl) ?_
  all_goals
    clear hm
    simp +instances (disch := decide) only [Sym.eval, BinOp.apply,
      low_W64, ext_W64, EthXmss.Model.X64.KeccakF.shiftCount_lit, Width.bits]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24]
    simp only [tC_toBV, par_toBV, tBV, thetaBV, parBV, Nat.reduceMod, Nat.reduceAdd]
    ac_rfl

/-- **Second half (`restHalf`)**: computes all 25 output lanes of `roundCL` from the Theta lanes. -/
theorem rest_lanes [Labels] {env : Env} {m : MachineData} {S : SState} {x : Exit}
    (hx : exec restHalf startRest = some (S, x)) (hm : Match env S m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 280)) {A : KeccakState} {rc : UInt64}
    (hregs : AllOf (fun p : Reg64 × Nat =>
      env.regs p.1 = (tC (Keccak.lane A) (par A) p.2).toBitVec) midRegs)
    (hslots : AllOf (fun p : Nat × Nat =>
      env.load 0 p.1 8 = (tC (Keccak.lane A) (par A) p.2).toBitVec) midSlots)
    (hb3 : env.regs .rbp = (tC (Keccak.lane A) (par A) 18).toBitVec.rotateLeft 21)
    (hrc : env.load 1 0 8 = rc.toBitVec) :
    AllOf (fun p : Reg64 × Nat =>
      m.regs.get64 p.1 = (roundCL (Keccak.lane A) (par A) rc p.2).toBitVec) laneRegs ∧
    AllOf (fun p : Nat × Nat =>
      WordAt m.dmem (b + BitVec.ofNat 64 p.1)
        (roundCL (Keccak.lane A) (par A) rc p.2).toBitVec) laneSlots := by
  rw [restBody] at hx
  cases hx
  simp only [AllOf, midRegs, midSlots, laneRegs, laneSlots] at hregs hslots ⊢
  obtain ⟨t24, t2, t4, t9, t21, t14, t6, t8, t12, t1, t15, -⟩ := hregs
  obtain ⟨t0, t3, t5, t7, t10, t11, t13, t16, t17, t19, t20, t22, t23, -⟩ := hslots
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩⟩
  all_goals first
    | refine (hm.regs _ _ rfl).trans ?_
    | refine wordAt_of_eq (wordAt_write hm hb (by decide) rfl) ?_
  all_goals
    clear hm
    simp +instances (disch := decide) only [Sym.eval, BinOp.apply, UnOp.apply,
      low_W64, ext_W64, EthXmss.Model.X64.KeccakF.shiftCount_lit, Width.bits]
    simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17,
      t19, t20, t21, t22, t23, t24, hb3, hrc, tC_toBV]
    simp only [roundCL_toBV, roundBV, bBV, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      reduceIte, OfNat.ofNat_ne_zero, Nat.succ_ne_zero]
    ac_rfl

end

end EthXmss.Proofs.X64.KeccakF
