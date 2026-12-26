module

public import EthXmss.Proofs.Arm.KeccakF.Inv
public import EthXmss.Proofs.Arm.KeccakF.Blocks
public import EthXmss.Proofs.Model.Arm.KeccakF.RoundLanes

/-!
# The two halves of AArch64 `keccak_f`'s loop body compute Theta and Rho+Pi+Chi+Iota
-/

namespace EthXmss.Proofs.Arm.KeccakF

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthXmss.Semantics EthXmss.Asm.Arm.Xmss

public section

set_option linter.unusedSimpArgs false in
/-- **First half (`b1a`)**: computes all 25 Theta lanes (21 unrotated + 4 pre-rotated). -/
theorem theta_lanes [Labels] {env : Env} {m : MachineData} {S : SState} {x : Exit}
    (hx : exec b1a startTheta = some (S, x)) (hm : Match env S m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 192)) {A : KeccakState}
    (hregs : AllOf (fun p : XReg × Nat => env.regs p.1 = (Keccak.lane A p.2).toBitVec) laneRegs)
    (hslots : AllOf (fun p : Nat × Nat => env.load 0 p.1 8 = (Keccak.lane A p.2).toBitVec) laneSlots) :
    AllOf (fun p : XReg × Nat =>
      (m.regs.getXReg p.1).toBitVec = (tC (Keccak.lane A) (par A) p.2).toBitVec) midRegs ∧
    AllOf (fun p : XReg × Nat × Nat =>
      (m.regs.getXReg p.1).toBitVec = (tC (Keccak.lane A) (par A) p.2.1).toBitVec.rotateRight p.2.2) midRotRegs ∧
    AllOf (fun p : Nat × Nat => WordAt m.dmem (b + BitVec.ofNat 64 p.1)
      (tC (Keccak.lane A) (par A) p.2).toBitVec) midSlots := by
  rw [thetaBody] at hx
  cases hx
  simp only [AllOf, laneRegs, laneSlots, midRegs, midRotRegs, midSlots] at hregs hslots ⊢
  obtain ⟨h0, h1, h3, h4, h5, h6, h7, h10, h11, h13, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, -⟩ := hregs
  obtain ⟨h2, h8, h9, h12, h14, -⟩ := hslots
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩,
          ⟨?_, ?_, ?_, ?_, trivial⟩,
          ⟨?_, ?_, ?_, ?_, trivial⟩⟩
  all_goals first
    | refine (hm.regs _ _ rfl).trans ?_
    | refine wordAt_of_eq (wordAt_write hm hb (by decide) rfl) ?_
  all_goals
    clear hm
    sym_simp
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24]
    simp only [par, tC, thetaD, UInt64.toBitVec_xor, toBitVec_rot,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.zero_lt_succ]
    ac_rfl

set_option linter.unusedSimpArgs false in
/-- **Second half (`b1b`)**: computes all 25 output lanes of `roundCL` from the Theta lanes. -/
theorem rest_lanes [Labels] {env : Env} {m : MachineData} {S : SState} {x : Exit}
    (hx : exec b1b startRest = some (S, x)) (hm : Match env S m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 192)) {A : KeccakState} {rc : UInt64}
    (hregs : AllOf (fun p : XReg × Nat =>
      env.regs p.1 = (tC (Keccak.lane A) (par A) p.2).toBitVec) midRegs)
    (hrot : AllOf (fun p : XReg × Nat × Nat =>
      env.regs p.1 = (tC (Keccak.lane A) (par A) p.2.1).toBitVec.rotateRight p.2.2) midRotRegs)
    (hslots : AllOf (fun p : Nat × Nat =>
      env.load 0 p.1 8 = (tC (Keccak.lane A) (par A) p.2).toBitVec) midSlots)
    (hrc : env.load 1 (0 + (BitVec.ofInt 64
      ((env.vars 0).apply_mem_extend { type := .UXTX, amount := .E0 })).toNat) 8 = rc.toBitVec) :
    AllOf (fun p : XReg × Nat =>
      (m.regs.getXReg p.1).toBitVec = (roundCL (Keccak.lane A) (par A) rc p.2).toBitVec) laneRegs ∧
    AllOf (fun p : Nat × Nat => WordAt m.dmem (b + BitVec.ofNat 64 p.1)
      (roundCL (Keccak.lane A) (par A) rc p.2).toBitVec) laneSlots := by
  rw [restBody] at hx
  cases hx
  simp only [AllOf, midRegs, midRotRegs, midSlots, laneRegs, laneSlots] at hregs hrot hslots ⊢
  obtain ⟨t0, t1, t6, t7, t8, t9, t10, t12, t13, t14, t17, t18, t19, t20, t22, t23, t24, -⟩ := hregs
  obtain ⟨r3, r4, r11, r16, -⟩ := hrot
  obtain ⟨t2, t5, t15, t21, -⟩ := hslots
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩,
          ⟨?_, ?_, ?_, ?_, ?_, trivial⟩⟩
  all_goals first
    | refine (hm.regs _ _ rfl).trans ?_
    | refine wordAt_of_eq (wordAt_write hm hb (by decide) rfl) ?_
  all_goals
    clear hm
    sym_simp
    simp only [t0, t1, t2, r3, r4, t5, t6, t7, t8, t9, t10, r11, t12, t13, t14, t15, r16, t17,
      t18, t19, t20, t21, t22, t23, t24, hrc]
    simp only [roundCL, bC, chi, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
      rot_zero, toBitVec_rot, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, reduceIte,
      OfNat.ofNat_ne_zero, Nat.succ_ne_zero, Nat.reduceLT, Nat.lt_irrefl, Nat.zero_lt_succ]
    ac_rfl

end

end EthXmss.Proofs.Arm.KeccakF
