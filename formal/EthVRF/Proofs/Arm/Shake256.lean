module

public import EthVRF.Proofs.Arm.Shake256Blocks
public import EthVRF.Proofs.Arm.Mem
public import EthVRF.Proofs.Arm.KeccakF.Spec
public import EthVRF.Proofs.Arm.Update
public import EthVRF.Proofs.Common.ShakeBridge

/-!
# Verified AArch64 `shake256` (2-or-3-part short-message specialization)

Proves `shake256_spec`: on 2 or 3 non-empty byte parts whose total length is `< 135`, AArch64
`shake256(parts, count, out)` writes `LeanVrf.shake40 (parts.flatMap Prod.snd)` to `out[0..40)`,
modifies no memory outside `out[0..40)` and its 592-byte stack frame, and preserves AAPCS64
callee-saved registers and SP.
-/

namespace EthVRF.Proofs.Arm.Shake256

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthVRF.Asm.Arm.Vrf EthVRF.Proofs.Arm.Mem EthVRF.Proofs.Arm.KeccakF EthVRF.Proofs.Arm.Update
open EthVRF.Proofs.Common

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `shake256`: 400 frame + 192 (`keccak_f`). -/
abbrev shake256Stack : Nat := 592

/-- Precondition for AArch64 `shake256(parts, count, out)`. -/
def Shake256Pre [Labels] (parts : List (BitVec 64 × List UInt8)) (m : MachineData) : Prop :=
  let partsPtr := m.regs.X0.toBitVec
  let count := m.regs.X1.toNat
  let outPtr := m.regs.X2.toBitVec
  let sb := stackBelow m shake256Stack
  (parts.length = 2 ∨ parts.length = 3) ∧
  count = parts.length ∧
  (∀ p ∈ parts, 0 < p.2.length) ∧
  (parts.flatMap Prod.snd).length < 135 ∧
  StackOk m shake256Stack ∧
  (BytesAt m.dmem vrfRcAddr rcBytes ∧ NoWrap vrfRcAddr 192 ∧
    Apart vrfRcAddr 192 sb shake256Stack) ∧
  NoWrap partsPtr (16 * parts.length) ∧
  Apart partsPtr (16 * parts.length) sb shake256Stack ∧
  (∀ i (hi : i < parts.length),
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * i)) (parts[i]'hi).1 ∧
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * i + 8)) (BitVec.ofNat 64 (parts[i]'hi).2.length) ∧
    BytesAt m.dmem (parts[i]'hi).1 (parts[i]'hi).2 ∧
    NoWrap (parts[i]'hi).1 (parts[i]'hi).2.length ∧
    Apart (parts[i]'hi).1 (parts[i]'hi).2.length sb shake256Stack) ∧
  Mapped m.dmem outPtr 40 ∧ NoWrap outPtr 40 ∧ Apart outPtr 40 sb shake256Stack

/-- Postcondition for AArch64 `shake256(parts, count, out)`. -/
def Shake256Post (parts : List (BitVec 64 × List UInt8)) (m m' : MachineData) : Prop :=
  let outPtr := m.regs.X2.toBitVec
  let sb := stackBelow m shake256Stack
  BytesAt m'.dmem outPtr (LeanVrf.shake40 (parts.flatMap Prod.snd)) ∧
  SameOutside m.dmem m'.dmem (fun a => InRange outPtr 40 a ∨ InRange sb shake256Stack a) ∧
  Saved m m'

end

public section

private theorem rcBytes_length : rcBytes.length = 192 := by
  show (EthXmss.Parameters.keccakRC.flatMap EthXmss.Protocol.KeccakHash.wordBytes).length = 192
  rw [show EthXmss.Parameters.keccakRC.flatMap EthXmss.Protocol.KeccakHash.wordBytes =
    Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
    Native.Keccak.Proof.length_wordsBytes]; rfl

private theorem wordAt_zero_of_bytesAt {d : DataMem} {a : BitVec 64}
    (h : BytesAt d a (List.replicate 8 0)) : WordAt d a 0#64 := fun i hi => by
  simp only [List.length_map, List.length_range] at hi
  have := h i (by simp only [List.length_replicate]; exact hi)
  simp only [List.getElem_replicate] at this
  simpa [byteOf] using this

private theorem load1_zero_of_get? {env : Env} {r off : Nat} {b : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (b, sz))
    (h : env.mem0.get? (b + BitVec.ofNat 64 off) = some 0) :
    env.load r off 1 = 0#64 := by
  unfold Env.load
  simp only [Env.base, hr, Option.map_some, Option.getD_some,
    List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    Nat.add_zero, h, Int.ofBytes]
  rfl

private theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (hx : BytesAt d a xs) (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) :
    BytesAt d a (xs ++ ys) := fun i hi => by
  rw [List.length_append] at hi
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by omega)
    rwa [addr_add, show xs.length + (i - xs.length) = i by omega] at this

private theorem flatMap_len_two {α β : Type} (f : α → List β) {l : List α} (h : l.length = 2) :
    l.flatMap f = f (l[0]'(by omega)) ++ f (l[1]'(by omega)) := by
  match l, h with | [a, b], _ => simp

private theorem flatMap_len_three {α β : Type} (f : α → List β) {l : List α} (h : l.length = 3) :
    l.flatMap f = f (l[0]'(by omega)) ++ f (l[1]'(by omega)) ++ f (l[2]'(by omega)) := by
  match l, h with | [a, b, c], _ => simp [List.append_assoc]

/-- Helper: state at `.LShake256_2` (`b5Offset`) after absorbing all parts. -/
private structure AfterAbsorb [Host] (m0 : MachineData) (msg : List UInt8) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b5Offset)
  sp : st.data.regs.SP.toBitVec = stackBelow m0 400
  x19 : st.data.regs.X19 = m0.regs.X2
  x22 : st.data.regs.X22.toBitVec = stackBelow m0 400 + 8#64
  x23_28 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
    st.data.regs.getXReg r = m0.regs.getXReg r
  saved :
    WordAt st.data.dmem (stackBelow m0 400 + 352#64) m0.regs.X29.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 360#64) m0.regs.X30.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 368#64) m0.regs.X22.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 376#64) m0.regs.X21.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 384#64) m0.regs.X20.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 392#64) m0.regs.X19.toBitVec
  state0 : BytesAt st.data.dmem (stackBelow m0 400 + 8#64) (List.replicate 200 0)
  buf : BytesAt st.data.dmem (stackBelow m0 400 + 208#64) msg
  pos : WordAt st.data.dmem (stackBelow m0 400 + 344#64) (BitVec.ofNat 64 msg.length)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack)
  kept : Kept m0.dmem st.data.dmem

/-- Run one `update` call (`b1`, `b2`, or `b4`) on part `idx`. -/
private theorem run_update_part [Host] {k : Nat}
    (hp : Placed Shake256.code k)
    (hupdate : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos))
    {m0 st : MachineData} {parts : List (BitVec 64 × List UInt8)}
    (hpre : Shake256Pre parts m0)
    {blk : List Directive} {blkOff nextOff szP : Nat} {S' : SState}
    (hInfix : blk.IsInfixAt Shake256.code blkOff) (hne : blk ≠ [])
    (hszP : szP ≤ 16 * parts.length)
    (hExec : exec blk (init [(400, true), (szP, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]) =
      some (S', .call Update.entryLabel))
    (hNext : blkOff + blk.length = nextOff)
    {idx : Nat} (hidx : idx < parts.length)
    (hS'sp : S'.sp = .ptr 0 0)
    (hS'mem : S'.mem = [])
    (hS'x0 : S'.reg .X0 = some (.ptr 0 8))
    (hS'x1 : S'.reg .X1 = some (.load 1 (16 * idx) 8))
    (hS'x2 : S'.reg .X2 = some (.load 1 (16 * idx + 8) 8))
    (hS'x20 : S'.reg .X20 = some (.ptr 1 0))
    (hS'keep : ∀ r, r ∈ [XReg.X19, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      S'.reg r = some (.reg r))
    {acc : List UInt8} (hsum : acc.length + (parts[idx]'hidx).2.length < 136)
    (hsp : st.regs.SP.toBitVec = stackBelow m0 400)
    (hx20 : st.regs.X20 = m0.regs.X0)
    (hstate : BytesAt st.dmem (stackBelow m0 400 + 8#64) (List.replicate 200 0))
    (hbuf : BytesAt st.dmem (stackBelow m0 400 + 208#64) acc)
    (hpos : WordAt st.dmem (stackBelow m0 400 + 344#64) (BitVec.ofNat 64 acc.length))
    (hsame : SameOutside m0.dmem st.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack))
    (hkept : Kept m0.dmem st.dmem) :
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = Host.addrOf (k + nextOff) ∧
      st'.data.regs.SP.toBitVec = stackBelow m0 400 ∧
      (∀ r, r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28] →
        st'.data.regs.getXReg r = st.regs.getXReg r) ∧
      (∀ o, 352 ≤ o → o < 400 →
        st'.data.dmem.get? (stackBelow m0 400 + BitVec.ofNat 64 o) =
        st.dmem.get? (stackBelow m0 400 + BitVec.ofNat 64 o)) ∧
      BytesAt st'.data.dmem (stackBelow m0 400 + 8#64) (List.replicate 200 0) ∧
      BytesAt st'.data.dmem (stackBelow m0 400 + 208#64) (acc ++ (parts[idx]'hidx).2) ∧
      WordAt st'.data.dmem (stackBelow m0 400 + 344#64)
        (BitVec.ofNat 64 (acc.length + (parts[idx]'hidx).2.length)) ∧
      SameOutside m0.dmem st'.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack) ∧
      Kept m0.dmem st'.data.dmem)
      ⟨st, Host.addrOf (k + blkOff)⟩ := by
  obtain ⟨_, _, hNonEmpty, _, hstk, _, hnwP, hapP, hParts, _, _, _⟩ := id hpre
  let sb := stackBelow m0 shake256Stack
  let frm := stackBelow m0 400
  let pPtr := m0.regs.X0.toBitVec
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp592 : 592 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 592 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 592) (by simpa [UInt64.toNat_toBitVec] using hsp592)
    simpa [sb, stackBelow, shake256Stack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 192 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 400) (by simpa [UInt64.toNat_toBitVec] using (show 400 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 400 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 592 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 400 := by unfold NoWrap; omega
  have hfrmN' : (stackBelow m0 400).toNat = sb.toNat + 192 := hfrmN
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hnwP' : pPtr.toNat + 16 * parts.length ≤ 2 ^ 64 := hnwP
  have hapP' : pPtr.toNat + 16 * parts.length ≤ sb.toNat ∨ sb.toNat + 592 ≤ pPtr.toNat := hapP
  have hfrmMap : Mapped st.dmem frm 400 := fun i hi => by
    have := hkept _ (hstk.2.2 (192 + i) (by show 192 + i < 592; omega))
    change (st.dmem.get? (sb + BitVec.ofNat 64 (192 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hPmap : Mapped st.dmem pPtr szP := fun i hi => by
    have hq : i / 16 < parts.length := by omega
    obtain ⟨hw0, hw1, -, -, -⟩ := hParts (i / 16) hq
    by_cases hr8 : i % 16 < 8
    · have := hw0 (i % 16) (by simp [hr8])
      rw [addr_add, show 16 * (i / 16) + i % 16 = i by omega] at this
      exact hkept _ (by rw [this]; rfl)
    · have := hw1 (i % 16 - 8) (by simp; omega)
      rw [addr_add, show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this
      exact hkept _ (by rw [this]; rfl)
  let env := Env.ofMachine st [(frm, 400), (pPtr, szP)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨hfrmMap, hfrmNw⟩, ⟨hPmap, by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
  have hm : Match env (init [(400, true), (szP, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]) st :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, rfl, fun h => absurd h (by decide), trivial⟩
      (hsp.trans (BitVec.add_zero frm).symm)
      ⟨by show st.regs.X20.toBitVec = _; rw [hx20]; exact (BitVec.add_zero pPtr).symm, trivial⟩
      trivial trivial trivial
  obtain ⟨hpW0, hpW1, hpB, hpNw, hpAp⟩ := hParts idx hidx
  have hpLenPos : 0 < (parts[idx]'hidx).2.length := hNonEmpty _ (List.getElem_mem hidx)
  have hpNw' : (parts[idx]'hidx).1.toNat + (parts[idx]'hidx).2.length ≤ 2 ^ 64 := hpNw
  have hpAp' : (parts[idx]'hidx).1.toNat + (parts[idx]'hidx).2.length ≤ sb.toNat ∨
      sb.toNat + 592 ≤ (parts[idx]'hidx).1.toNat := hpAp
  have hw0St : WordAt st.dmem (pPtr + BitVec.ofNat 64 (16 * idx)) (parts[idx]'hidx).1 := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame _ (by rw [inRange_iff hsbNw, add_toNat (by omega)]; omega), ← addr_add]
    exact hpW0 j (by simp [hj])
  have hw1St : WordAt st.dmem (pPtr + BitVec.ofNat 64 (16 * idx + 8)) (BitVec.ofNat 64 (parts[idx]'hidx).2.length) := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame _ (by rw [inRange_iff hsbNw, add_toNat (by omega)]; omega), ← addr_add]
    exact hpW1 j (by simp [hj])
  refine exec_at (infix_of hInfix hne hp) hExec hwf rfl hm fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = st.dmem := hm1.dmem_eq hwf hS'mem
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by
    have := hm1.sp; rw [hS'sp] at this; exact this.trans (BitVec.add_zero frm)
  have hx0_1 : st1.data.regs.X0.toBitVec = frm + 8#64 := hm1.regs .X0 _ hS'x0
  have hx1_1 : st1.data.regs.X1.toBitVec = (parts[idx]'hidx).1 :=
    (hm1.regs .X1 _ hS'x1).trans (load_of_wordAt (r := 1) hw0St)
  have hx2_1 : st1.data.regs.X2.toBitVec = BitVec.ofNat 64 (parts[idx]'hidx).2.length :=
    (hm1.regs .X2 _ hS'x2).trans (load_of_wordAt (r := 1) hw1St)
  have hx2Nat : st1.data.regs.X2.toNat = (parts[idx]'hidx).2.length := by
    show st1.data.regs.X2.toBitVec.toNat = _
    rw [hx2_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hkeep1 : ∀ r, r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st1.data.regs.getXReg r = st.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X19 _ (hS'keep .X19 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (((hm1.regs .X20 _ hS'x20).trans (BitVec.add_zero _)).trans (by show pPtr = st.regs.X20.toBitVec; rw [hx20]))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X21 _ (hS'keep .X21 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X22 _ (hS'keep .X22 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X23 _ (hS'keep .X23 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X24 _ (hS'keep .X24 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X25 _ (hS'keep .X25 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X26 _ (hS'keep .X26 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X27 _ (hS'keep .X27 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X28 _ (hS'keep .X28 (by simp)))
  -- Call update_short_spec(frm + 8, part.ptr, part.len)
  have hsbU : stackBelow st1.data updateShortStack = sb + 128#64 := by
    apply BitVec.eq_of_toNat_eq
    change (st1.data.regs.SP.toBitVec - 64#64).toNat = (sb + 128#64).toNat
    rw [hsp1, sub_toNat (by omega), add_toNat (by omega)]; omega
  have hupPre : UpdateShortPre acc.length st1.data := by
    refine ⟨by omega, by omega, ⟨by show st1.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp1]; exact hfrmAl,
        by show 64 ≤ st1.data.regs.SP.toBitVec.toNat; rw [hsp1]; omega, fun i hi => by
          dsimp only [updateShortStack] at hi
          show (st1.data.dmem.get? (stackBelow st1.data updateShortStack + BitVec.ofNat 64 i)).isSome = true
          rw [hd1, hsbU, addr_add]; exact hkept _ (hstk.2.2 (128 + i) (by show 128 + i < 592; omega))⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec 344
      rw [hd1, hx0_1]; intro i hi; rw [addr_add]; exact hfrmMap (8 + i) (by omega)
    · show NoWrap st1.data.regs.X0.toBitVec 344
      rw [hx0_1]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · show Apart st1.data.regs.X0.toBitVec 344 (stackBelow st1.data updateShortStack) 64
      rw [hx0_1, hsbU]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega
    · show WordAt st1.data.dmem (st1.data.regs.X0.toBitVec + 336#64) (BitVec.ofNat 64 acc.length)
      rw [hd1, hx0_1, addr_add]; exact hpos
    · show Mapped st1.data.dmem st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hd1, hx1_1, hx2Nat]; intro i hi
      exact hkept _ (by have := hpB i hi; rw [this]; rfl)
    · show NoWrap st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hx1_1, hx2Nat]; exact hpNw
    · show Apart st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat (stackBelow st1.data updateShortStack) 64
      rw [hx1_1, hx2Nat, hsbU]; unfold Apart; rw [add_toNat (by omega)]; omega
    · show Apart st1.data.regs.X0.toBitVec 344 st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hx0_1, hx1_1, hx2Nat]; unfold Apart; rw [add_toNat (by omega)]; omega
  refine call_then hpc1 (hupdate acc.length) hupPre fun st2 hpc2 hupPost => ?_
  obtain ⟨hcop2, hpos2, hsame2_1, hsav2⟩ := hupPost
  rw [hx0_1, hx1_1, hx2Nat, hd1] at hcop2
  rw [hx0_1, hx2Nat, hsbU, hd1] at hsame2_1
  rw [hx0_1, hx2Nat] at hpos2
  rw [addr_add] at hpos2
  have hpartBytes : EthXmss.Model.Arm.bytesOf st.dmem (parts[idx]'hidx).1 (parts[idx]'hidx).2.length =
      (parts[idx]'hidx).2 := by
    apply List.ext_getElem (by simp [EthXmss.Model.Arm.bytesOf])
    intro i hi1 hi2
    simp only [EthXmss.Model.Arm.bytesOf, List.getElem_map, List.getElem_range]
    rw [hsame _ (by rw [inRange_iff hsbNw, add_toNat (by omega)]; omega), hpB i hi2, Option.getD_some]
  rw [hpartBytes] at hcop2
  have hsame2_sub : ∀ p, ¬InRange (frm + BitVec.ofNat 64 (208 + acc.length)) (parts[idx]'hidx).2.length p →
      ¬InRange (frm + 344#64) 8 p → ¬InRange (sb + 128#64) 64 p →
      st2.data.dmem.get? p = st.dmem.get? p := fun p h1 h2 h3 => by
    apply hsame2_1 p
    rintro (ha | hb | hc)
    · rw [addr_add, show 8 + (200 + acc.length) = 208 + acc.length by omega] at ha; exact h1 ha
    · rw [addr_add] at hb; exact h2 hb
    · exact h3 hc
  refine .done _ ⟨by rw [hpc2, Nat.add_assoc, hNext], by rw [hsav2.2.1, hsp1],
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hsav2.1 _ (by decide)).trans (hkeep1 _ (by simp)),
    fun o ho1 ho2 => by
      apply hsame2_sub
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega,
    fun i hi => by
      have hi200 : i < 200 := by simpa only [List.length_replicate] using hi
      rw [addr_add, hsame2_sub _
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        ← addr_add]
      exact hstate i hi,
    bytesAt_append (fun i hi => by
      rw [addr_add, hsame2_sub _
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        ← addr_add]
      exact hbuf i hi) (by
        rw [addr_add]; rw [addr_add, show 8 + (200 + acc.length) = 208 + acc.length by omega] at hcop2; exact hcop2),
    hpos2,
    fun p hp' => by
      rw [hsame2_sub p
        (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega))
        (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega))
        (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame p hp'],
    fun p hp' => hsav2.2.2 p (by rw [hd1]; exact hkept p hp')⟩

/-- Phase 1: `b0` (`memset`), `b1` (part 0), `b2` (part 1), `b3` (branch on count = 2), optional `b4` (part 2). -/
private theorem absorb_phase [Host] {k : Nat}
    (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos))
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData}
    (hpre : Shake256Pre parts m0) :
    Eventually (step1 Host.exe) (AfterAbsorb m0 (parts.flatMap Prod.snd) k)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hLen23, hCnt, hNonEmpty, hMsgLt, hstk, _, _, _, _, _, _, _⟩ := id hpre
  let sb := stackBelow m0 shake256Stack
  let frm := stackBelow m0 400
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp592 : 592 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 592 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 592) (by simpa [UInt64.toNat_toBitVec] using hsp592)
    simpa [sb, stackBelow, shake256Stack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 192 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 400) (by simpa [UInt64.toNat_toBitVec] using (show 400 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 400 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 592 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 400 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap0 : Mapped m0.dmem frm 400 := fun i hi => by
    have := hstk.2.2 (192 + i) (by show 192 + i < 592; omega)
    change (m0.dmem.get? (sb + BitVec.ofNat 64 (192 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  -- Step 1: b0 (sub sp, #400; save regs; call memset(frm + 8, 0, 344))
  let env0 := Env.ofMachine m0 [(frm, 400)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap0, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (show m0.regs.SP.toBitVec = frm + BitVec.ofInt 64 400 from (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Shake256.b0_in_code (by decide) hp) shk_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hb0 : env0.regions[0]? = some (frm, 400) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange sb 592) := fun p hp' =>
    same_region hm0' hwf0 hb0 (by decide) p (fun h => hp' (by
      rw [inRange_iff hfrmNw] at h; rw [inRange_iff hsbNw]; omega))
  have hsp0 : st0.data.regs.SP.toBitVec = frm := (hm0'.sp).trans (BitVec.add_zero frm)
  have hx0_0 : st0.data.regs.X0.toBitVec = frm + 8#64 := hm0'.regs .X0 _ rfl
  have hx1_0 : st0.data.regs.X1.toBitVec = 0#64 := by
    have h := hm0'.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_0 : st0.data.regs.X2.toBitVec = 344#64 := by
    have h := hm0'.regs .X2 _ rfl; sym_simp at h; exact h
  have hx19_0 : st0.data.regs.X19 = m0.regs.X2 := UInt64.eq_of_toBitVec_eq (by
    have h := hm0'.regs .X19 _ rfl; sym_simp at h; exact h)
  have hx20_0 : st0.data.regs.X20 = m0.regs.X0 := UInt64.eq_of_toBitVec_eq (by
    have h := hm0'.regs .X20 _ rfl; sym_simp at h; exact h)
  have hx21_0 : st0.data.regs.X21 = m0.regs.X1 := UInt64.eq_of_toBitVec_eq (by
    have h := hm0'.regs .X21 _ rfl; sym_simp at h; exact h)
  have hx22_0 : st0.data.regs.X22.toBitVec = frm + 8#64 := hm0'.regs .X22 _ rfl
  have hx23_28_0 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st0.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq (r := _) hm0 hm0' rfl rfl
  have hslots0 :
      WordAt st0.data.dmem (frm + 352#64) m0.regs.X29.toBitVec ∧
      WordAt st0.data.dmem (frm + 360#64) m0.regs.X30.toBitVec ∧
      WordAt st0.data.dmem (frm + 368#64) m0.regs.X22.toBitVec ∧
      WordAt st0.data.dmem (frm + 376#64) m0.regs.X21.toBitVec ∧
      WordAt st0.data.dmem (frm + 384#64) m0.regs.X20.toBitVec ∧
      WordAt st0.data.dmem (frm + 392#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl⟩
  -- Call memset(frm + 8, 0, 344)
  have hmsPre : MemsetPre st0.data := by
    have hx2N : st0.data.regs.X2.toNat = 344 := by
      show st0.data.regs.X2.toBitVec.toNat = 344; rw [hx2_0]; rfl
    refine ⟨?_, ?_⟩
    · show Mapped st0.data.dmem st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
      rw [hx0_0, hx2N]; intro i hi; rw [addr_add]; exact hke0 _ (hfrmMap0 (8 + i) (by omega))
    · show NoWrap st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
      rw [hx0_0, hx2N]; unfold NoWrap; rw [add_toNat (by omega)]; omega
  refine call_then hpc0 hmemset hmsPre fun st1 hpc1 hmsPost => ?_
  obtain ⟨-, hfil1, hsame1_0, hsav1⟩ := hmsPost
  have hx2N0 : st0.data.regs.X2.toNat = 344 := by
    show st0.data.regs.X2.toBitVec.toNat = 344; rw [hx2_0]; rfl
  have hx1U8 : st0.data.regs.X1.toUInt8 = 0 := by
    show UInt8.ofNat st0.data.regs.X1.toBitVec.toNat = 0; rw [hx1_0]; rfl
  rw [hx0_0, hx2N0, hx1U8] at hfil1
  rw [hx0_0, hx2N0] at hsame1_0
  have hpc1' : st1.pc = Host.addrOf (k + Shake256.b1Offset) := by
    rw [hpc1, Nat.add_assoc, show Shake256.b0Offset + Shake256.b0.length = Shake256.b1Offset by decide]
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by rw [hsav1.2.1, hsp0]
  have hx19_1 : st1.data.regs.X19 = m0.regs.X2 := (hsav1.1 .X19 (by decide)).trans hx19_0
  have hx20_1 : st1.data.regs.X20 = m0.regs.X0 := (hsav1.1 .X20 (by decide)).trans hx20_0
  have hx21_1 : st1.data.regs.X21 = m0.regs.X1 := (hsav1.1 .X21 (by decide)).trans hx21_0
  have hx22_1 : st1.data.regs.X22.toBitVec = frm + 8#64 := by
    show (st1.data.regs.getXReg .X22).toBitVec = _; rw [hsav1.1 .X22 (by decide)]; exact hx22_0
  have hx23_28_1 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st1.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hsav1.1 _ (by decide)).trans (hx23_28_0 _ (by simp))
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange sb 592) := fun p hp' => by
    rw [hsame1_0 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame0 p hp']
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2.2 p (hke0 p hp')
  have hslotsEq1 : ∀ o, 352 ≤ o → o < 400 →
      st1.data.dmem.get? (frm + BitVec.ofNat 64 o) = st0.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun o ho1 ho2 =>
    hsame1_0 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
  have liftSlots : ∀ {d1 d2 : DataMem},
      (∀ o, 352 ≤ o → o < 400 → d2.get? (frm + BitVec.ofNat 64 o) = d1.get? (frm + BitVec.ofNat 64 o)) →
      (WordAt d1 (frm + 352#64) m0.regs.X29.toBitVec ∧ WordAt d1 (frm + 360#64) m0.regs.X30.toBitVec ∧
       WordAt d1 (frm + 368#64) m0.regs.X22.toBitVec ∧ WordAt d1 (frm + 376#64) m0.regs.X21.toBitVec ∧
       WordAt d1 (frm + 384#64) m0.regs.X20.toBitVec ∧ WordAt d1 (frm + 392#64) m0.regs.X19.toBitVec) →
      (WordAt d2 (frm + 352#64) m0.regs.X29.toBitVec ∧ WordAt d2 (frm + 360#64) m0.regs.X30.toBitVec ∧
       WordAt d2 (frm + 368#64) m0.regs.X22.toBitVec ∧ WordAt d2 (frm + 376#64) m0.regs.X21.toBitVec ∧
       WordAt d2 (frm + 384#64) m0.regs.X20.toBitVec ∧ WordAt d2 (frm + 392#64) m0.regs.X19.toBitVec) := by
    intro d1 d2 heq ⟨w0, w1, w2, w3, w4, w5⟩
    have lw : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 400 →
        WordAt d1 (frm + BitVec.ofNat 64 o) v → WordAt d2 (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w i hi => by
      simp only [List.length_map, List.length_range] at hi
      rw [addr_add, heq (o + i) (by omega) (by omega), ← addr_add]; exact w i (by simp [hi])
    exact ⟨lw (by decide) (by decide) w0, lw (by decide) (by decide) w1, lw (by decide) (by decide) w2,
      lw (by decide) (by decide) w3, lw (by decide) (by decide) w4, lw (by decide) (by decide) w5⟩
  have hslots1 := liftSlots hslotsEq1 hslots0
  have hst1_0 : BytesAt st1.data.dmem (frm + 8#64) (List.replicate 200 0) := fun i hi => by
    have hi200 : i < 200 := by simpa only [List.length_replicate] using hi
    have := hfil1 i (by simp only [List.length_replicate]; omega)
    simp only [List.getElem_replicate] at this ⊢
    exact this
  have hpos1 : WordAt st1.data.dmem (frm + 344#64) (BitVec.ofNat 64 ([] : List UInt8).length) := by
    apply wordAt_zero_of_bytesAt; intro i hi
    have hi8 : i < 8 := by simpa only [List.length_replicate] using hi
    rw [addr_add]
    have := hfil1 (336 + i) (by simp only [List.length_replicate]; omega)
    rw [addr_add, show 8 + (336 + i) = 344 + i by omega] at this
    simp only [List.getElem_replicate] at this ⊢
    exact this
  have hbuf1 : BytesAt st1.data.dmem (frm + 208#64) [] := fun _ h => absurd h (by simp)
  -- Length bounds for parts 0, 1 (and 2 if present)
  have h0lt : 0 < parts.length := by omega
  have h1lt : 1 < parts.length := by omega
  have hlen01 : (parts[0]'h0lt).2.length + (parts[1]'h1lt).2.length < 135 := by
    rcases hLen23 with h2 | h3
    · rw [flatMap_len_two Prod.snd h2, List.length_append] at hMsgLt; exact hMsgLt
    · rw [flatMap_len_three Prod.snd h3, List.length_append, List.length_append] at hMsgLt; omega
  -- Step 2: b1 (update part 0)
  have hst1Eq : st1 = ⟨st1.data, Host.addrOf (k + Shake256.b1Offset)⟩ := by cases st1; congr
  rw [hst1Eq]
  refine Eventually.bind (run_update_part (nextOff := Shake256.b2Offset) (szP := 32) hp hupdate hpre Shake256.b1_in_code (by decide) (by omega)
    shk_b1 (by decide) h0lt rfl rfl rfl rfl rfl rfl (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    (acc := []) (by simp; omega) hsp1 hx20_1 hst1_0 hbuf1 hpos1 hsame1 hke1) fun st2 h2 => ?_
  obtain ⟨hpc2, hsp2, hkeep2, hsl2Eq, hst2_0, hbuf2, hpos2, hsame2, hke2⟩ := h2
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hbuf2 hpos2
  have hslots2 := liftSlots hsl2Eq hslots1
  have hx19_2 : st2.data.regs.X19 = m0.regs.X2 := (hkeep2 .X19 (by simp)).trans hx19_1
  have hx20_2 : st2.data.regs.X20 = m0.regs.X0 := (hkeep2 .X20 (by simp)).trans hx20_1
  have hx21_2 : st2.data.regs.X21 = m0.regs.X1 := (hkeep2 .X21 (by simp)).trans hx21_1
  have hx22_2 : st2.data.regs.X22.toBitVec = frm + 8#64 := by
    show (st2.data.regs.getXReg .X22).toBitVec = _; rw [hkeep2 .X22 (by simp)]; exact hx22_1
  have hx23_28_2 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st2.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hkeep2 _ (by simp)).trans (hx23_28_1 _ (by simp))
  -- Step 3: b2 (update part 1)
  have hst2Eq : st2 = ⟨st2.data, Host.addrOf (k + Shake256.b2Offset)⟩ := by cases st2; congr
  rw [hst2Eq]
  refine Eventually.bind (run_update_part (nextOff := Shake256.b3Offset) (szP := 32) hp hupdate hpre Shake256.b2_in_code (by decide) (by omega)
    shk_b2 (by decide) h1lt rfl rfl rfl rfl rfl rfl (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    (acc := (parts[0]'h0lt).2) (by omega) hsp2 hx20_2 hst2_0 hbuf2 hpos2 hsame2 hke2) fun st3 h3 => ?_
  obtain ⟨hpc3, hsp3, hkeep3, hsl3Eq, hst3_0, hbuf3, hpos3, hsame3, hke3⟩ := h3
  have hslots3 := liftSlots hsl3Eq hslots2
  have hx19_3 : st3.data.regs.X19 = m0.regs.X2 := (hkeep3 .X19 (by simp)).trans hx19_2
  have hx20_3 : st3.data.regs.X20 = m0.regs.X0 := (hkeep3 .X20 (by simp)).trans hx20_2
  have hx21_3 : st3.data.regs.X21 = m0.regs.X1 := (hkeep3 .X21 (by simp)).trans hx21_2
  have hx22_3 : st3.data.regs.X22.toBitVec = frm + 8#64 := by
    show (st3.data.regs.getXReg .X22).toBitVec = _; rw [hkeep3 .X22 (by simp)]; exact hx22_2
  have hx23_28_3 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st3.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hkeep3 _ (by simp)).trans (hx23_28_2 _ (by simp))
  -- Step 4: b3 (cmp x21, #2; b.eq .LShake256_2)
  refine exec_at (infix_of Shake256.b3_in_code (by decide) hp) shk_b3 (Env.wf_nil _) hpc3 (match_nil _)
    fun st4 hm4 hpc4 => ?_
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq (Env.wf_nil _) rfl
  have hsp4 : st4.data.regs.SP.toBitVec = frm := by
    have h : st4.data.regs.SP = st3.data.regs.SP := Match.sp_eq (match_nil _) hm4 rfl; rw [h, hsp3]
  have hx19_4 : st4.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) (match_nil _) hm4 rfl rfl).trans hx19_3
  have hx20_4 : st4.data.regs.X20 = m0.regs.X0 := (Match.reg_eq (r := .X20) (match_nil _) hm4 rfl rfl).trans hx20_3
  have hx22_4 : st4.data.regs.X22.toBitVec = frm + 8#64 := by
    have h : st4.data.regs.X22 = st3.data.regs.X22 := Match.reg_eq (r := .X22) (match_nil _) hm4 rfl rfl; rw [h, hx22_3]
  have hx23_28_4 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st4.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm4 rfl rfl).trans (hx23_28_3 _ (by simp))
  simp only [PcOk] at hpc4; sym_simp at hpc4
  simp only [Env.ofMachine_regs, Reg64s.getXReg, hx21_3] at hpc4
  rcases hLen23 with hlen2 | hlen3
  · have hx1Eq2 : m0.regs.X1.toBitVec = 2#64 :=
      BitVec.eq_of_toNat_eq (by simp [UInt64.toNat_toBitVec, hCnt, hlen2])
    simp only [hx1Eq2, beq_self_eq_true, ↓reduceIte] at hpc4
    have hfm := flatMap_len_two Prod.snd hlen2
    refine .done _ ⟨hpc4.trans (hp.label Shake256.label_2_at), hsp4, hx19_4, hx22_4, hx23_28_4,
      by rw [hd4]; exact hslots3, by rw [hd4]; exact hst3_0,
      by rw [hd4, hfm]; exact hbuf3,
      by rw [hd4, hfm, List.length_append]; exact hpos3,
      fun p hp' => by rw [hd4]; exact hsame3 p hp',
      fun p hp' => by rw [hd4]; exact hke3 p hp'⟩
  · have hx1Ne2 : (m0.regs.X1.toBitVec == 2#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; simp [UInt64.toNat_toBitVec, hCnt, hlen3] at this
    simp only [hx1Ne2, Bool.false_eq_true, ↓reduceIte] at hpc4
    have hpc4' : st4.pc = Host.addrOf (k + Shake256.b4Offset) := by
      rw [hpc4, Nat.add_assoc, show Shake256.b3Offset + Shake256.b3.length = Shake256.b4Offset by decide]
    have hst4Eq : st4 = ⟨st4.data, Host.addrOf (k + Shake256.b4Offset)⟩ := by cases st4; congr
    rw [hst4Eq]
    have h2lt : 2 < parts.length := by omega
    have hfm := flatMap_len_three Prod.snd hlen3
    refine Eventually.mono (run_update_part (nextOff := Shake256.b5Offset) (szP := 48) hp hupdate hpre Shake256.b4_in_code (by decide) (by omega)
      shk_b4 (by decide) h2lt rfl rfl rfl rfl rfl rfl (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
      (acc := (parts[0]'h0lt).2 ++ (parts[1]'h1lt).2) (by rw [hfm, List.length_append] at hMsgLt; omega)
      hsp4 hx20_4 (by rw [hd4]; exact hst3_0) (by rw [hd4]; exact hbuf3)
      (by rw [hd4, List.length_append]; exact hpos3)
      (fun p hp' => by rw [hd4]; exact hsame3 p hp')
      (fun p hp' => by rw [hd4]; exact hke3 p hp')) fun st5 h5 => ?_
    obtain ⟨hpc5, hsp5, hkeep5, hsl5Eq, hst5_0, hbuf5, hpos5, hsame5, hke5⟩ := h5
    refine ⟨hpc5, hsp5, (hkeep5 .X19 (by simp)).trans hx19_4,
      by show (st5.data.regs.getXReg .X22).toBitVec = _; rw [hkeep5 .X22 (by simp)]; exact hx22_4,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hkeep5 _ (by simp)).trans (hx23_28_4 _ (by simp)),
      liftSlots hsl5Eq (by rw [hd4]; exact hslots3), hst5_0,
      by rw [hfm]; exact hbuf5, by rw [hfm, List.length_append]; exact hpos5, hsame5, hke5⟩

/-- XOR loop invariant at `.LShake256_3` (`b7Offset`) after `j ≤ 17` 8-byte words. -/
private structure XorInv [Host] (m0 : MachineData) (pad : List UInt8) (k j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b7Offset)
  lt : j < 17
  sp : st.data.regs.SP.toBitVec = stackBelow m0 400
  x8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * j)
  x19 : st.data.regs.X19 = m0.regs.X2
  x22 : st.data.regs.X22.toBitVec = stackBelow m0 400 + 8#64
  x23_28 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
    st.data.regs.getXReg r = m0.regs.getXReg r
  saved :
    WordAt st.data.dmem (stackBelow m0 400 + 352#64) m0.regs.X29.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 360#64) m0.regs.X30.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 368#64) m0.regs.X22.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 376#64) m0.regs.X21.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 384#64) m0.regs.X20.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 392#64) m0.regs.X19.toBitVec
  xored : BytesAt st.data.dmem (stackBelow m0 400 + 8#64) (pad.take (8 * j))
  zeroRest : BytesAt st.data.dmem (stackBelow m0 400 + BitVec.ofNat 64 (8 + 8 * j))
    (List.replicate (200 - 8 * j) 0)
  padBuf : BytesAt st.data.dmem (stackBelow m0 400 + 208#64) pad
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack)
  kept : Kept m0.dmem st.data.dmem

private theorem xor_step [Host] {k j : Nat} {m0 : MachineData} {pad : List UInt8}
    (hp : Placed Shake256.code k) (hstk : StackOk m0 shake256Stack) (hpadLen : pad.length = 136)
    {st : MachineState} (hI : XorInv m0 pad k j st) :
    Eventually (step1 Host.exe) (fun st' =>
      (st'.pc = Host.addrOf (k + Shake256.b8Offset) ∧
        st'.data.regs.SP.toBitVec = stackBelow m0 400 ∧
        st'.data.regs.X19 = m0.regs.X2 ∧
        (∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
          st'.data.regs.getXReg r = m0.regs.getXReg r) ∧
        (WordAt st'.data.dmem (stackBelow m0 400 + 352#64) m0.regs.X29.toBitVec ∧
         WordAt st'.data.dmem (stackBelow m0 400 + 360#64) m0.regs.X30.toBitVec ∧
         WordAt st'.data.dmem (stackBelow m0 400 + 368#64) m0.regs.X22.toBitVec ∧
         WordAt st'.data.dmem (stackBelow m0 400 + 376#64) m0.regs.X21.toBitVec ∧
         WordAt st'.data.dmem (stackBelow m0 400 + 384#64) m0.regs.X20.toBitVec ∧
         WordAt st'.data.dmem (stackBelow m0 400 + 392#64) m0.regs.X19.toBitVec) ∧
        BytesAt st'.data.dmem (stackBelow m0 400 + 8#64) (pad ++ List.replicate 64 0) ∧
        SameOutside m0.dmem st'.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack) ∧
        Kept m0.dmem st'.data.dmem) ∨
      XorInv m0 pad k (j + 1) st') st := by
  let sb := stackBelow m0 shake256Stack
  let frm := stackBelow m0 400
  have hsp592 : 592 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 592 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 592) (by simpa [UInt64.toNat_toBitVec] using hsp592)
    simpa [sb, stackBelow, shake256Stack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 192 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 400) (by simpa [UInt64.toNat_toBitVec] using (show 400 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 400 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 592 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 400 := by unfold NoWrap; omega
  have hfrmN' : (stackBelow m0 400).toNat = sb.toNat + 192 := hfrmN
  have hlt := hI.lt
  let a0 := frm + BitVec.ofNat 64 (8 + 8 * j)
  let a1 := frm + BitVec.ofNat 64 (208 + 8 * j)
  have ha0N : a0.toNat = frm.toNat + 8 + 8 * j := by rw [add_toNat (by omega)]; omega
  have ha1N : a1.toNat = frm.toNat + 208 + 8 * j := by rw [add_toNat (by omega)]; omega
  have hmap0 : Mapped st.data.dmem a0 8 := fun i hi => by
    have := hI.kept _ (hstk.2.2 (192 + 8 + 8 * j + i) (by show 192 + 8 + 8 * j + i < 592; omega))
    change (st.data.dmem.get? (sb + BitVec.ofNat 64 (192 + 8 + 8 * j + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (192 + 8 + 8 * j + i) = a0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hmap1 : Mapped st.data.dmem a1 8 := fun i hi => by
    have := hI.kept _ (hstk.2.2 (192 + 208 + 8 * j + i) (by show 192 + 208 + 8 * j + i < 592; omega))
    change (st.data.dmem.get? (sb + BitVec.ofNat 64 (192 + 208 + 8 * j + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (192 + 208 + 8 * j + i) = a1 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  let env := Env.ofMachine st.data [(a0, 8), (a1, 8)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨hmap0, by dsimp only; unfold NoWrap; omega⟩, ⟨hmap1, by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
  have hm : Match env sB7 st.data := match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl
    trivial trivial trivial
    ⟨by sym_simp; rw [Env.base_ofMachine _ _ _ rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [Env.ofMachine_regs, Reg64s.getXReg, hI.x22, hI.x8, a0, frm]
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat],
     by sym_simp; rw [Env.base_ofMachine _ _ _ rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [Env.ofMachine_regs, Reg64s.getXReg, hI.x22, hI.x8, a1, frm]
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
        congr 2; omega, trivial⟩
  refine exec_at (infix_of Shake256.b7_in_code (by decide) hp) shk_b7 hwf hI.pc hm
    fun st' hm' hpc' => ?_
  have hb0 : env.regions[0]? = some (a0, 8) := rfl
  have hsame'0 : SameOutside st.data.dmem st'.data.dmem (InRange a0 8) :=
    same_region hm' hwf hb0 (by decide)
  have hload0 : env.load 0 0 8 = 0#64 := by
    have hz : WordAt st.data.dmem (a0 + 0#64) 0#64 := by
      rw [BitVec.add_zero]; apply wordAt_zero_of_bytesAt; intro t ht
      have ht8 : t < 8 := by simpa only [List.length_replicate] using ht
      have := hI.zeroRest t (by simp only [List.length_replicate]; omega)
      simp only [List.getElem_replicate] at this ⊢
      exact this
    exact load_of_wordAt (r := 0) hz
  have hpadWord : BytesAt st'.data.dmem a0 ((pad.drop (8 * j)).take 8) := by
    have hw := hm'.bytesAt_write (r := 0) (o := 0) (n := 8) (b := a0) (sz := 8) rfl (by omega)
      (v := .bin .eor .W64 (.load 1 0 8) (.load 0 0 8)) (fun _ hi => findWrite_head hi)
    rw [BitVec.add_zero] at hw
    intro t ht
    have ht8 : t < 8 := by simp at ht; omega
    have hwt := hw t (by simp [ht8])
    simp only [List.getElem_map, List.getElem_range] at hwt
    rw [hwt]; sym_simp; rw [hload0, BitVec.xor_zero]
    have hbl := byteOf_load (env := env) (r := 1) (off := 0) (n := 8) ht8 (by decide)
    rw [hbl, Env.base_ofMachine _ _ _ rfl, Nat.zero_add, addr_add]
    have hpByte := hI.padBuf (8 * j + t) (by omega)
    rw [addr_add, show 208 + (8 * j + t) = 208 + 8 * j + t by omega] at hpByte
    rw [show env.mem0 = st.data.dmem from rfl, hpByte, Option.getD_some]
    simp
  have hxored' : BytesAt st'.data.dmem (frm + 8#64) (pad.take (8 * (j + 1))) := by
    have htake : pad.take (8 * (j + 1)) = pad.take (8 * j) ++ (pad.drop (8 * j)).take 8 := by
      rw [show 8 * (j + 1) = 8 * j + 8 by omega, List.take_add]
    rw [htake]
    refine bytesAt_append (fun t ht => by
      have ht' : t < 8 * j := by simp at ht; omega
      rw [addr_add, hsame'0 _ (by rw [inRange_iff (by omega), ha0N, add_toNat (a := frm) (by omega)]; omega),
          ← addr_add]
      exact hI.xored t ht) ?_
    rw [List.length_take, Nat.min_eq_left (by omega), addr_add]; exact hpadWord
  have hzeroRest' : BytesAt st'.data.dmem (frm + BitVec.ofNat 64 (8 + 8 * (j + 1)))
      (List.replicate (200 - 8 * (j + 1)) 0) := fun t ht => by
    have ht' : t < 200 - 8 * (j + 1) := by simpa only [List.length_replicate] using ht
    rw [addr_add, hsame'0 _ (by rw [inRange_iff (by omega), ha0N, add_toNat (a := frm) (by omega)]; omega)]
    have := hI.zeroRest (8 + t) (by simp only [List.length_replicate]; omega)
    rw [addr_add, show 8 + 8 * j + (8 + t) = 8 + 8 * (j + 1) + t by omega] at this
    simp only [List.getElem_replicate] at this ⊢
    exact this
  have hpadBuf' : BytesAt st'.data.dmem (frm + 208#64) pad := fun t ht => by
    rw [addr_add, hsame'0 _ (by rw [inRange_iff (by omega), ha0N, add_toNat (a := frm) (by omega)]; omega),
        ← addr_add]
    exact hI.padBuf t ht
  have hsame' : SameOutside m0.dmem st'.data.dmem (InRange sb 592) := fun p hp' => by
    rw [hsame'0 p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hI.same p hp']
  have hke' : Kept m0.dmem st'.data.dmem := fun p hp' => hm'.kept hwf p (hI.kept p hp')
  have hsp' : st'.data.regs.SP.toBitVec = frm := by
    have h : st'.data.regs.SP = st.data.regs.SP := Match.sp_eq hm hm' rfl; rw [h, hI.sp]
  have hx19' : st'.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) hm hm' rfl rfl).trans hI.x19
  have hx22' : st'.data.regs.X22.toBitVec = frm + 8#64 := by
    have h : st'.data.regs.X22 = st.data.regs.X22 := Match.reg_eq (r := .X22) hm hm' rfl rfl; rw [h, hI.x22]
  have hx23_28' : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st'.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm hm' rfl rfl).trans (hI.x23_28 _ (by simp))
  have liftS : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 400 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st'.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w t ht => by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hsame'0 _ (by rw [inRange_iff (by omega), ha0N, add_toNat (a := frm) (by omega)]; omega),
        ← addr_add]
    exact w t (by simp [ht])
  have hsaved' :
      WordAt st'.data.dmem (frm + 352#64) m0.regs.X29.toBitVec ∧
      WordAt st'.data.dmem (frm + 360#64) m0.regs.X30.toBitVec ∧
      WordAt st'.data.dmem (frm + 368#64) m0.regs.X22.toBitVec ∧
      WordAt st'.data.dmem (frm + 376#64) m0.regs.X21.toBitVec ∧
      WordAt st'.data.dmem (frm + 384#64) m0.regs.X20.toBitVec ∧
      WordAt st'.data.dmem (frm + 392#64) m0.regs.X19.toBitVec :=
    ⟨liftS (by decide) (by decide) hI.saved.1, liftS (by decide) (by decide) hI.saved.2.1,
     liftS (by decide) (by decide) hI.saved.2.2.1, liftS (by decide) (by decide) hI.saved.2.2.2.1,
     liftS (by decide) (by decide) hI.saved.2.2.2.2.1, liftS (by decide) (by decide) hI.saved.2.2.2.2.2⟩
  have hx8' : st'.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * (j + 1)) := by
    have h := hm'.regs .X8 _ rfl; sym_simp at h
    show (st'.data.regs.getXReg .X8).toBitVec = _
    rw [h, Env.ofMachine_regs, Reg64s.getXReg, hI.x8,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat,
        show 8 * j + 8 = 8 * (j + 1) by omega]
  simp only [PcOk] at hpc'; sym_simp at hpc'
  simp only [env, Env.ofMachine_regs, Reg64s.getXReg, hI.x8] at hpc'
  have hcmp : ((BitVec.ofNat 64 (8 * j) + 8#64) == 136#64) = decide (j + 1 = 17) := by
    by_cases h17 : j + 1 = 17
    · rw [decide_eq_true h17, beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [decide_eq_false h17, beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  rw [hcmp] at hpc'
  by_cases h17 : j + 1 = 17
  · simp only [decide_eq_true h17, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpc8 : st'.pc = Host.addrOf (k + Shake256.b8Offset) := by
      rw [hpc', Nat.add_assoc, show Shake256.b7Offset + Shake256.b7.length = Shake256.b8Offset by decide]
    rw [h17] at hxored' hzeroRest'
    have htakeAll : pad.take (8 * 17) = pad := List.take_of_length_le (by omega)
    rw [htakeAll] at hxored'
    have hstFull : BytesAt st'.data.dmem (frm + 8#64) (pad ++ List.replicate 64 0) :=
      bytesAt_append hxored' (by rw [hpadLen, addr_add]; exact hzeroRest')
    exact .done _ (.inl ⟨hpc8, hsp', hx19', hx23_28', hsaved', hstFull, hsame', hke'⟩)
  · simp only [decide_eq_false h17, Bool.not_false, ↓reduceIte] at hpc'
    exact .done _ (.inr ⟨hpc'.trans (hp.label Shake256.label_3_at), by omega, hsp', hx8',
      hx19', hx22', hx23_28', hsaved', hxored', hzeroRest', hpadBuf', hsame', hke'⟩)

private theorem byteOf_evalUBFM_lsr (x : BitVec 64) {k : Nat} (hk : k < 8) :
    byteOf (evalUBFM (w := .W64) x (8 * k) 63) 0 = byteOf x k := by
  have hmod : (8 * k) % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  have hge : (63 : Nat) ≥ 8 * k := by omega
  have hlt : x.toNat / 2 ^ (8 * k) < 2 ^ (63 - 8 * k + 1) := by
    have := x.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show 63 - 8 * k + 1 + 8 * k = 64 by omega]; exact this
  have hlt64 : x.toNat / 2 ^ (8 * k) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  simp [byteOf, evalUBFM, BitVec.take, hmod, hge, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]
  congr 1; exact Nat.mod_eq_of_lt hlt64

private theorem findWrite_b9_mem {L : List Write}
    (hL : ∀ j ∈ List.range 40,
      findWrite 1 j L =
        some (if j % 8 = 0 then .load 0 (8 + 8 * (j / 8)) 8
              else .un (.ubfm (8 * (j % 8)) 63) .W64 (.load 0 (8 + 8 * (j / 8)) 8), 0))
    {i : Nat} (hi : i < 40) :
    findWrite 1 i L =
      some (if i % 8 = 0 then .load 0 (8 + 8 * (i / 8)) 8
            else .un (.ubfm (8 * (i % 8)) 63) .W64 (.load 0 (8 + 8 * (i / 8)) 8), 0) :=
  hL i (List.mem_range.mpr hi)

/-- Phase 2: `b5` (zero pad tail), `b6` (`0x1f`/`0x80`), 17-iter `b7` XOR loop, `b8` (`keccak_f`), `b9` (40 byte stores + `ret`). -/
private theorem finalize_phase [Host] {k : Nat}
    (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hkeccakF : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost)
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData}
    (hpre : Shake256Pre parts m0)
    {st5 : MachineState} (hA : AfterAbsorb m0 (parts.flatMap Prod.snd) k st5) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ Shake256Post parts m0 st.data) st5 := by
  obtain ⟨_, _, _, hMsgLt, hstk, ⟨hrcB, hrcNw, hrcAp⟩, _, _, _, hmapOut, hnwOut, hapOut⟩ := id hpre
  let msg := parts.flatMap Prod.snd
  have hMsgLt' : msg.length < 135 := hMsgLt
  let sb := stackBelow m0 shake256Stack
  let frm := stackBelow m0 400
  let outPtr := m0.regs.X2.toBitVec
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp592 : 592 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 592 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 592) (by simpa [UInt64.toNat_toBitVec] using hsp592)
    simpa [sb, stackBelow, shake256Stack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 192 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 400) (by simpa [UInt64.toNat_toBitVec] using (show 400 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 400 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 592 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 400 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hnwOut' : outPtr.toNat + 40 ≤ 2 ^ 64 := hnwOut
  have hapOut' : outPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 592 ≤ outPtr.toNat := hapOut
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 400 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (192 + i) (by show 192 + i < 592; omega))
    change (d.get? (sb + BitVec.ofNat 64 (192 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  -- Step 1: b5 (call memset(frm + 208 + msg.length, 0, 136 - msg.length))
  let env5 := Env.ofMachine st5.data [(frm, 400)]
  have hwf5 : env5.WF := Env.wf_of ⟨⟨hfrmMap st5.data.dmem hA.kept, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm5 : Match env5 sB5 st5.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hA.sp.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  have hposLoad5 : env5.load 0 344 8 = BitVec.ofNat 64 msg.length := load_of_wordAt (r := 0) hA.pos
  refine exec_at (infix_of Shake256.b5_in_code (by decide) hp) shk_b5 hwf5 hA.pc hm5
    fun st6 hm6 hpc6 => ?_
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 rfl
  have hsp6 : st6.data.regs.SP.toBitVec = frm := (hm6.sp).trans (BitVec.add_zero frm)
  have hlt135 : (BitVec.ofNat 64 msg.length).ult 135#64 = true := by
    simp [BitVec.ult, BitVec.toNat_ofNat]; omega
  have hx20_6 : st6.data.regs.X20.toBitVec = frm + BitVec.ofNat 64 (8 + msg.length) := by
    have h := hm6.regs .X20 _ rfl; sym_simp at h
    simp only [env5, Env.ofMachine_regs, Reg64s.getXReg, hA.x22, hposLoad5, hlt135, ↓reduceIte] at h
    rw [h, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hx0_6 : st6.data.regs.X0.toBitVec = frm + BitVec.ofNat 64 (208 + msg.length) := by
    have h := hm6.regs .X0 _ rfl; sym_simp at h
    simp only [env5, Env.ofMachine_regs, Reg64s.getXReg, hA.x22, hposLoad5, hlt135, ↓reduceIte] at h
    rw [h, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    congr 2; omega
  have hx1_6 : st6.data.regs.X1.toBitVec = 0#64 := by
    have h := hm6.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_6 : st6.data.regs.X2.toNat = 136 - msg.length := by
    have h := hm6.regs .X2 _ rfl; sym_simp at h
    simp only [hposLoad5, hlt135, ↓reduceIte] at h
    show (st6.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [h, sub_toNat (by simp; omega)]; simp
  have hx19_6 : st6.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) hm5 hm6 rfl rfl).trans hA.x19
  have hx22_6 : st6.data.regs.X22.toBitVec = frm + 8#64 := by
    have h : st6.data.regs.X22 = st5.data.regs.X22 := Match.reg_eq (r := .X22) hm5 hm6 rfl rfl; rw [h, hA.x22]
  have hx23_28_6 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st6.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm5 hm6 rfl rfl).trans (hA.x23_28 _ (by simp))
  -- Call memset(frm + 208 + msg.length, 0, 136 - msg.length)
  have hmsPre : MemsetPre st6.data := by
    refine ⟨?_, ?_⟩
    · show Mapped st6.data.dmem st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat
      rw [hd6, hx0_6, hx2_6]; intro i hi; rw [addr_add]; exact hfrmMap st5.data.dmem hA.kept (208 + msg.length + i) (by omega)
    · show NoWrap st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat
      rw [hx0_6, hx2_6]; unfold NoWrap; rw [add_toNat (by omega)]; omega
  refine call_then hpc6 hmemset hmsPre fun st7 hpc7 hmsPost => ?_
  obtain ⟨-, hfil7, hsame7_6, hsav7⟩ := hmsPost
  have hx1U8 : st6.data.regs.X1.toUInt8 = 0 := by
    show UInt8.ofNat st6.data.regs.X1.toBitVec.toNat = 0; rw [hx1_6]; rfl
  rw [hx0_6, hx2_6, hx1U8] at hfil7
  rw [hx0_6, hx2_6, hd6] at hsame7_6
  have hpc7' : st7.pc = Host.addrOf (k + Shake256.b6Offset) := by
    rw [hpc7, Nat.add_assoc, show Shake256.b5Offset + Shake256.b5.length = Shake256.b6Offset by decide]
  have hsp7 : st7.data.regs.SP.toBitVec = frm := by rw [hsav7.2.1, hsp6]
  have hx19_7 : st7.data.regs.X19 = m0.regs.X2 := (hsav7.1 .X19 (by decide)).trans hx19_6
  have hx20_7 : st7.data.regs.X20.toBitVec = frm + BitVec.ofNat 64 (8 + msg.length) := by
    show (st7.data.regs.getXReg .X20).toBitVec = _; rw [hsav7.1 .X20 (by decide)]; exact hx20_6
  have hx22_7 : st7.data.regs.X22.toBitVec = frm + 8#64 := by
    show (st7.data.regs.getXReg .X22).toBitVec = _; rw [hsav7.1 .X22 (by decide)]; exact hx22_6
  have hx23_28_7 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st7.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hsav7.1 _ (by decide)).trans (hx23_28_6 _ (by simp))
  have hsame7 : SameOutside m0.dmem st7.data.dmem (InRange sb 592) := fun p hp' => by
    rw [hsame7_6 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hA.same p hp']
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hsav7.2.2 p (by rw [hd6]; exact hA.kept p hp')
  -- Step 2: b6 = b6a ++ b6b (XOR 0x1f at [frm + 208 + msg.length], then 0x80 at [frm + 343])
  have hb6aIn : b6a.IsInfixAt Shake256.code Shake256.b6Offset := by
    have h : b6a ++ b6b = Shake256.b6 := List.take_append_drop _ _
    have hinf := Shake256.b6_in_code; rw [← h] at hinf; exact (List.IsInfixAt.append hinf).1
  have hb6bIn : b6b.IsInfixAt Shake256.code (Shake256.b6Offset + b6a.length) := by
    have h : b6a ++ b6b = Shake256.b6 := List.take_append_drop _ _
    have hinf := Shake256.b6_in_code; rw [← h] at hinf; exact (List.IsInfixAt.append hinf).2
  let p1f := frm + BitVec.ofNat 64 (208 + msg.length)
  let p80 := frm + 343#64
  have hp1fN : p1f.toNat = frm.toNat + 208 + msg.length := by rw [add_toNat (by omega)]; omega
  have hp80N : p80.toNat = frm.toNat + 343 := by rw [add_toNat (by omega)]
  let env6a := Env.ofMachine st7.data [(p1f, 1)]
  have hwf6a : env6a.WF := Env.wf_of
    ⟨⟨fun j hj => by rw [show j = 0 by omega, BitVec.add_zero]; exact hfrmMap st7.data.dmem hke7 (208 + msg.length) (by omega),
      by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6a : Match env6a sB6a st7.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨show st7.data.regs.X20.toBitVec = p1f + BitVec.ofInt 64 (-200) by
        rw [hx20_7]; apply BitVec.eq_of_toNat_eq
        rw [show BitVec.ofInt 64 (-200) = -200#64 from by decide, ← BitVec.sub_eq_add_neg,
            sub_toNat (by omega), add_toNat (by omega)]; omega, trivial⟩
      trivial trivial trivial
  have hload1f : env6a.load 0 0 1 = 0#64 := by
    have hz : st7.data.dmem.get? (p1f + 0#64) = some 0 := by
      have := hfil7 0 (by simp only [List.length_replicate]; omega)
      simp only [List.getElem_replicate] at this
      exact this
    exact load1_zero_of_get? (env := env6a) (r := 0) (off := 0) (b := p1f) (sz := 1) rfl hz
  refine exec_at (infix_of hb6aIn (by decide) hp) shk_b6a hwf6a hpc7' hm6a
    fun st7b hm7b hpc7b => ?_
  have hb6a_0 : env6a.regions[0]? = some (p1f, 1) := rfl
  have hsame7b_7 : SameOutside st7.data.dmem st7b.data.dmem (InRange p1f 1) :=
    same_region hm7b hwf6a hb6a_0 (by decide)
  have hke7b : Kept m0.dmem st7b.data.dmem := fun p hp' => hm7b.kept hwf6a p (hke7 p hp')
  have hsp7b : st7b.data.regs.SP.toBitVec = frm := by
    have h : st7b.data.regs.SP = st7.data.regs.SP := Match.sp_eq hm6a hm7b rfl; rw [h, hsp7]
  have hx8_7b : st7b.data.regs.X8.toBitVec = 0#64 := by
    have h := hm7b.regs .X8 _ rfl; sym_simp at h; exact h
  have hx19_7b : st7b.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) hm6a hm7b rfl rfl).trans hx19_7
  have hx22_7b : st7b.data.regs.X22.toBitVec = frm + 8#64 := by
    have h : st7b.data.regs.X22 = st7.data.regs.X22 := Match.reg_eq (r := .X22) hm6a hm7b rfl rfl; rw [h, hx22_7]
  have hx23_28_7b : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st7b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm6a hm7b rfl rfl).trans (hx23_28_7 _ (by simp))
  have hpc7b' : st7b.pc = Host.addrOf (k + (Shake256.b6Offset + b6a.length)) := by
    simp only [PcOk] at hpc7b; rw [hpc7b, Nat.add_assoc]
  -- Now run b6b (XOR 0x80 at [sp, #343])
  let env6b := Env.ofMachine st7b.data [(frm, 400)]
  have hwf6b : env6b.WF := Env.wf_of ⟨⟨hfrmMap st7b.data.dmem hke7b, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6b : Match env6b sB6b st7b.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp7b.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  have hload80 : env6b.load 0 343 1 = 0#64 := by
    have hz7 : st7.data.dmem.get? p80 = some 0 := by
      have := hfil7 (135 - msg.length) (by simp only [List.length_replicate]; omega)
      rw [addr_add, show 208 + msg.length + (135 - msg.length) = 343 by omega] at this
      simp only [List.getElem_replicate] at this
      exact this
    have hz7b : st7b.data.dmem.get? (frm + 343#64) = some 0 := by
      rw [show frm + 343#64 = p80 from rfl, hsame7b_7 p80 (by rw [inRange_iff (by omega)]; omega), hz7]
    exact load1_zero_of_get? (env := env6b) (r := 0) (off := 343) (b := frm) (sz := 400) rfl hz7b
  refine exec_at (infix_of hb6bIn (by decide) hp) shk_b6b hwf6b hpc7b' hm6b
    fun st8 hm8 hpc8 => ?_
  have hb6b_0 : env6b.regions[0]? = some (frm, 400) := rfl
  have hsame8_7b : SameOutside st7b.data.dmem st8.data.dmem (InRange p80 1) := by
    intro p hp'
    exact hm8.get?_mem0 hwf6b fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; rw [hb6b_0] at hb; cases hb; dsimp only at h1 h2
      exact hp' (by rw [inRange_iff (by omega)]; omega)
  have hsame8_7 : SameOutside st7.data.dmem st8.data.dmem (fun p => InRange p1f 1 p ∨ InRange p80 1 p) := fun p hp' => by
    rw [hsame8_7b p (fun h => hp' (.inr h)), hsame7b_7 p (fun h => hp' (.inl h))]
  have hsame8 : SameOutside m0.dmem st8.data.dmem (InRange sb 592) := fun p hp' => by
    rw [hsame8_7 p (by
      rintro (h1 | h2)
      · rw [inRange_iff (by omega)] at h1; exact hp' (by rw [inRange_iff hsbNw]; omega)
      · rw [inRange_iff (by omega)] at h2; exact hp' (by rw [inRange_iff hsbNw]; omega)),
      hsame7 p hp']
  have hke8 : Kept m0.dmem st8.data.dmem := fun p hp' => hm8.kept hwf6b p (hke7b p hp')
  have hsp8 : st8.data.regs.SP.toBitVec = frm := (hm8.sp).trans (BitVec.add_zero frm)
  have hx8_8 : st8.data.regs.X8.toBitVec = 0#64 := by
    have h : st8.data.regs.X8 = st7b.data.regs.X8 := Match.reg_eq (r := .X8) hm6b hm8 rfl rfl; rw [h, hx8_7b]
  have hx19_8 : st8.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) hm6b hm8 rfl rfl).trans hx19_7b
  have hx22_8 : st8.data.regs.X22.toBitVec = frm + 8#64 := by
    have h : st8.data.regs.X22 = st7b.data.regs.X22 := Match.reg_eq (r := .X22) hm6b hm8 rfl rfl; rw [h, hx22_7b]
  have hx23_28_8 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st8.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm6b hm8 rfl rfl).trans (hx23_28_7b _ (by simp))
  have hnotPad : ∀ p : BitVec 64, p.toNat < frm.toNat + 208 ∨ frm.toNat + 344 ≤ p.toNat →
      st8.data.dmem.get? p = st5.data.dmem.get? p := fun p hp' => by
    rw [hsame8_7 p (by
      rintro (h1 | h2)
      · rw [inRange_iff (by omega)] at h1; omega
      · rw [inRange_iff (by omega)] at h2; omega),
      hsame7_6 p (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)]
  have liftS8 : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 400 →
      WordAt st5.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st8.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w t ht => by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hnotPad _ (by rw [add_toNat (by omega)]; omega), ← addr_add]
    exact w t (by simp [ht])
  have hsaved8 :
      WordAt st8.data.dmem (frm + 352#64) m0.regs.X29.toBitVec ∧
      WordAt st8.data.dmem (frm + 360#64) m0.regs.X30.toBitVec ∧
      WordAt st8.data.dmem (frm + 368#64) m0.regs.X22.toBitVec ∧
      WordAt st8.data.dmem (frm + 376#64) m0.regs.X21.toBitVec ∧
      WordAt st8.data.dmem (frm + 384#64) m0.regs.X20.toBitVec ∧
      WordAt st8.data.dmem (frm + 392#64) m0.regs.X19.toBitVec :=
    ⟨liftS8 (by decide) (by decide) hA.saved.1, liftS8 (by decide) (by decide) hA.saved.2.1,
     liftS8 (by decide) (by decide) hA.saved.2.2.1, liftS8 (by decide) (by decide) hA.saved.2.2.2.1,
     liftS8 (by decide) (by decide) hA.saved.2.2.2.2.1, liftS8 (by decide) (by decide) hA.saved.2.2.2.2.2⟩
  have hst8_0 : BytesAt st8.data.dmem (frm + 8#64) (List.replicate 200 0) := fun t ht => by
    have ht200 : t < 200 := by simpa only [List.length_replicate] using ht
    rw [addr_add, hnotPad _ (by rw [add_toNat (by omega)]; omega), ← addr_add]
    exact hA.state0 t ht
  have hpad8 : BytesAt st8.data.dmem (frm + 208#64) (EthVRF.Shake.padBlock msg) := by
    have hpLen : (EthVRF.Shake.padBlock msg).length = 136 := padBlock_length (by omega)
    intro t ht
    rw [padBlock_getElem (by omega) ht]
    rw [hpLen] at ht
    by_cases hlt : t < msg.length
    · have hne1 : t ≠ msg.length := by omega
      have hne2 : t ≠ 135 := by omega
      simp only [padByte, hlt, ↓reduceIte, hne1, hne2, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [addr_add, hsame8_7 _ (by
          rintro (h1 | h2)
          · rw [inRange_iff (by omega), hp1fN, add_toNat (a := frm) (by omega)] at h1; omega
          · rw [inRange_iff (by omega), hp80N, add_toNat (a := frm) (by omega)] at h2; omega),
        hsame7_6 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        ← addr_add]
      exact hA.buf t hlt
    · by_cases heq : t = msg.length
      · subst heq
        have hne2 : msg.length ≠ 135 := by omega
        simp only [padByte, lt_irrefl, ↓reduceIte, hne2]
        have hmem := hm7b.mem 0 p1f 1 rfl 0 (by decide)
        rw [BitVec.add_zero] at hmem
        rw [addr_add, show frm + BitVec.ofNat 64 (208 + msg.length) = p1f from rfl,
            hsame8_7b p1f (by rw [inRange_iff (by omega)]; omega), hmem]
        simp only [memByte, findWrite]
        change some (byteOf (Sym.eval env6a (.bin .eor .W32 (.load 0 0 1) (.lit 31))) 0) = some (0 ^^^ 0x1F)
        congr 1; sym_simp; rw [hload1f]; decide
      · by_cases h135 : t = 135
        · subst h135
          have hlt' : ¬(135 < msg.length) := by omega
          have hne1 : (135 : Nat) ≠ msg.length := by omega
          simp only [padByte, hlt', ↓reduceIte, hne1]
          have hmem := hm8.mem 0 frm 400 rfl 343 (by decide)
          rw [addr_add, show frm + BitVec.ofNat 64 (208 + 135) = frm + 343#64 from rfl, hmem]
          simp only [memByte, findWrite]
          change some (byteOf (Sym.eval env6b (.bin .eor .W32 (.load 0 343 1) (.lit 128))) 0) = some (0 ^^^ 0x80)
          congr 1; sym_simp; rw [hload80]; decide
        · simp only [padByte, hlt, ↓reduceIte, heq, h135]
          rw [addr_add, hsame8_7 _ (by
              rintro (h1 | h2)
              · rw [inRange_iff (by omega), hp1fN, add_toNat (a := frm) (by omega)] at h1; omega
              · rw [inRange_iff (by omega), hp80N, add_toNat (a := frm) (by omega)] at h2; omega)]
          have := hfil7 (t - msg.length) (by simp only [List.length_replicate]; omega)
          rw [addr_add, show 208 + msg.length + (t - msg.length) = 208 + t by omega] at this
          simp only [List.getElem_replicate] at this
          exact this
  have hpc7Loop : st8.pc = Host.addrOf (k + Shake256.b7Offset) := by
    simp only [PcOk] at hpc8
    rw [hpc8, Nat.add_assoc, show Shake256.b6Offset + b6a.length + b6b.length = Shake256.b7Offset by decide]
  -- Step 3: 17-iteration XOR loop (b7)
  have hI0 : XorInv m0 (EthVRF.Shake.padBlock msg) k 0 st8 :=
    ⟨hpc7Loop, by decide, hsp8, hx8_8, hx19_8, hx22_8, hx23_28_8, hsaved8,
     by simp; exact fun _ h => absurd h (by simp), hst8_0, hpad8, hsame8, hke8⟩
  have hloop := Sym.loop (tr := step1 Host.exe)
    (fun n st => ∃ j, n = 17 - j ∧ XorInv m0 (EthVRF.Shake.padBlock msg) k j st)
    (fun n st ⟨j, hn, hI⟩ => Eventually.mono (xor_step hp hstk (padBlock_length (by omega)) hI)
      fun st' hr => hr.imp id fun hI' => ⟨17 - (j + 1), by have := hI.lt; omega, j + 1, rfl, hI'⟩)
    ⟨0, rfl, hI0⟩
  refine Eventually.bind hloop fun st9 h9 => ?_
  obtain ⟨hpc9, hsp9, hx19_9, hx23_28_9, hsaved9, hst9_in, hsame9, hke9⟩ := h9
  -- Step 4: b8 (add x0, sp, #8; bl keccak_f)
  let env8 := Env.ofMachine st9.data [(frm, 400)]
  have hwf8 : env8.WF := Env.wf_of ⟨⟨hfrmMap st9.data.dmem hke9, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm8' : Match env8 sB8 st9.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp9.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Shake256.b8_in_code (by decide) hp) shk_b8 hwf8 hpc9 hm8'
    fun st10 hm10 hpc10 => ?_
  have hd10 : st10.data.dmem = st9.data.dmem := hm10.dmem_eq hwf8 rfl
  have hsp10 : st10.data.regs.SP.toBitVec = frm := (hm10.sp).trans (BitVec.add_zero frm)
  have hx0_10 : st10.data.regs.X0.toBitVec = frm + 8#64 := hm10.regs .X0 _ rfl
  have hx19_10 : st10.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) hm8' hm10 rfl rfl).trans hx19_9
  have hx23_28_10 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st10.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm8' hm10 rfl rfl).trans (hx23_28_9 _ (by simp))
  -- Call keccak_f(frm + 8)
  have hsbK : stackBelow st10.data vrfKeccakFStack = sb := by
    apply BitVec.eq_of_toNat_eq
    change (st10.data.regs.SP.toBitVec - 192#64).toNat = sb.toNat
    rw [hsp10, sub_toNat (by omega)]; omega
  have hkfPre : VrfKeccakFPre st10.data := by
    have hrcAp' : vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 592 ≤ vrfRcAddr.toNat := hrcAp
    have hrcNw' : vrfRcAddr.toNat + 192 ≤ 2 ^ 64 := hrcNw
    refine ⟨⟨by show st10.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp10]; exact hfrmAl,
        by show 192 ≤ st10.data.regs.SP.toBitVec.toNat; rw [hsp10]; omega, fun i hi => by
          dsimp only [vrfKeccakFStack] at hi
          show (st10.data.dmem.get? (stackBelow st10.data vrfKeccakFStack + BitVec.ofNat 64 i)).isSome = true
          rw [hd10, hsbK]; exact hke9 _ (hstk.2.2 i (by show i < 592; omega))⟩,
      ⟨fun i hi => by
          have hi192 : i < 192 := by rwa [rcBytes_length] at hi
          rw [hd10, hsame9 _ (by rw [inRange_iff hsbNw, add_toNat (a := vrfRcAddr) (by omega)]; omega)]
          exact hrcB i hi,
       hrcNw, by rw [hsbK]; dsimp only [vrfKeccakFStack]; unfold Apart; omega⟩,
      by show Mapped st10.data.dmem st10.data.regs.X0.toBitVec 200
         rw [hd10, hx0_10]; intro i hi; rw [addr_add]; exact hfrmMap st9.data.dmem hke9 (8 + i) (by omega),
      by show NoWrap st10.data.regs.X0.toBitVec 200
         rw [hx0_10]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by show Apart st10.data.regs.X0.toBitVec 200 (stackBelow st10.data vrfKeccakFStack) 192
         rw [hx0_10, hsbK]; unfold Apart; rw [add_toNat (by omega)]; omega,
      by show Apart st10.data.regs.X0.toBitVec 200 vrfRcAddr 192
         rw [hx0_10]; unfold Apart; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc10 hkeccakF hkfPre fun st11 hpc11 hkfPost => ?_
  obtain ⟨hkfOut, hsame11_10, hsav11⟩ := hkfPost
  rw [hx0_10, hd10] at hkfOut
  rw [hx0_10, hsbK, hd10] at hsame11_10
  have hbytesIn : EthXmss.Model.Arm.bytesOf st9.data.dmem (frm + 8#64) 200 = EthVRF.Shake.padBlock msg ++ List.replicate 64 0 := by
    have hlen200 : (EthVRF.Shake.padBlock msg ++ List.replicate 64 0).length = 200 := by
      rw [List.length_append, padBlock_length (by omega), List.length_replicate]
    apply List.ext_getElem (by rw [EthXmss.Model.Arm.bytesOf, List.length_map, List.length_range, hlen200])
    intro i hi1 hi2
    simp only [EthXmss.Model.Arm.bytesOf, List.getElem_map, List.getElem_range]
    rw [hst9_in i hi2, Option.getD_some]
  rw [hbytesIn] at hkfOut
  have hshake40Eq : LeanVrf.shake40 msg = (keccakF (EthVRF.Shake.padBlock msg ++ List.replicate 64 0)).take 40 :=
    shake40_short_pad (by omega)
  have hkfLen : (keccakF (EthVRF.Shake.padBlock msg ++ List.replicate 64 0)).length = 200 := by
    rw [keccakF, length_stateBytes]
  generalize keccakF (EthVRF.Shake.padBlock msg ++ List.replicate 64 0) = kfOut at hkfOut hkfLen hshake40Eq
  have hpc11' : st11.pc = Host.addrOf (k + Shake256.b9Offset) := by
    rw [hpc11, Nat.add_assoc, show Shake256.b8Offset + Shake256.b8.length = Shake256.b9Offset by decide]
  have hsp11 : st11.data.regs.SP.toBitVec = frm := by rw [hsav11.2.1, hsp10]
  have hx19_11 : st11.data.regs.X19 = m0.regs.X2 := (hsav11.1 .X19 (by decide)).trans hx19_10
  have hx23_28_11 : ∀ r, r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28] →
      st11.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hsav11.1 _ (by decide)).trans (hx23_28_10 _ (by simp))
  have hsame11 : SameOutside m0.dmem st11.data.dmem (InRange sb 592) := fun p hp' => by
    rw [hsame11_10 p (by
      rintro (h1 | h2)
      · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h1; exact hp' (by rw [inRange_iff hsbNw]; omega)
      · dsimp only [vrfKeccakFStack] at h2; rw [inRange_iff (by omega)] at h2; exact hp' (by rw [inRange_iff hsbNw]; omega)),
      hsame9 p hp']
  have hke11 : Kept m0.dmem st11.data.dmem := fun p hp' => hsav11.2.2 p (by rw [hd10]; exact hke9 p hp')
  have liftS11 : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 400 →
      WordAt st9.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st11.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w t ht => by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hsame11_10 _ (by
      rintro (ha | hb)
      · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at ha; omega
      · dsimp only [vrfKeccakFStack] at hb; rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)] at hb; omega), ← addr_add]
    exact w t (by simp [ht])
  have s29 := liftS11 (by decide) (by decide) hsaved9.1
  have s30 := liftS11 (by decide) (by decide) hsaved9.2.1
  have s22 := liftS11 (by decide) (by decide) hsaved9.2.2.1
  have s21 := liftS11 (by decide) (by decide) hsaved9.2.2.2.1
  have s20 := liftS11 (by decide) (by decide) hsaved9.2.2.2.2.1
  have s19 := liftS11 (by decide) (by decide) hsaved9.2.2.2.2.2
  -- Step 5: b9 (store 40 bytes to [outPtr..outPtr+40), restore regs & SP, ret)
  let env9 := Env.ofMachine st11.data [(frm, 400), (outPtr, 40)]
  have hwf9 : env9.WF := Env.wf_of
    ⟨⟨hfrmMap st11.data.dmem hke11, hfrmNw⟩, ⟨fun i hi => hke11 _ (hmapOut i hi), hnwOut⟩, trivial⟩
    (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
  have hm9 : Match env9 sB9 st11.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, rfl, fun h => absurd h (by decide), trivial⟩
      (hsp11.trans (BitVec.add_zero frm).symm)
      ⟨by show st11.data.regs.X19.toBitVec = _; rw [hx19_11]; exact (BitVec.add_zero outPtr).symm, trivial⟩
      trivial trivial trivial
  have hkfByte : ∀ o k (hk : k < 8) (ho : o + 8 ≤ 40),
      byteOf (evalUBFM (w := .W64) (env9.load 0 (8 + o) 8) (8 * k) 63) 0 = kfOut[o + k]'(by omega) := fun o k hk ho => by
    rw [byteOf_evalUBFM_lsr _ hk]
    have hbl := byteOf_load (env := env9) (r := 0) (off := 8 + o) (n := 8) hk (by decide)
    rw [hbl, Env.base_ofMachine _ _ _ rfl, show env9.mem0 = st11.data.dmem from rfl]
    have hget := hkfOut (o + k) (by omega)
    rw [addr_add, show 8 + (o + k) = 8 + o + k by omega] at hget
    rw [hget, Option.getD_some]
  have hkfByte0 : ∀ o (ho : o + 8 ≤ 40),
      byteOf (env9.load 0 (8 + o) 8) 0 = kfOut[o]'(by omega) := fun o ho => by
    have hbl := byteOf_load (env := env9) (r := 0) (off := 8 + o) (n := 8) (by decide : 0 < 8) (by decide)
    rw [hbl, Env.base_ofMachine _ _ _ rfl, show env9.mem0 = st11.data.dmem from rfl, Nat.add_zero]
    have hget := hkfOut o (by omega)
    rw [addr_add] at hget
    rw [hget, Option.getD_some]
  refine exec_at (infix_of Shake256.b9_in_code (by decide) hp) shk_b9 hwf9 hpc11' hm9
    fun st12 hm12 hpc12 => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have hx30 : st12.data.regs.X30 = m0.regs.X30 :=
      UInt64.eq_of_toBitVec_eq ((hm12.regs .X30 _ rfl).trans (load_of_wordAt (r := 0) s30))
    simp only [PcOk] at hpc12; rw [hpc12, retOf, retOf, hx30]
  · rw [hshake40Eq]
    intro i hi
    have hi40 : i < 40 := by rw [List.length_take, hkfLen] at hi; omega
    simp only [List.getElem_take]
    rw [hm12.mem 1 outPtr 40 rfl i hi40, memByte, findWrite_b9_mem (by decide +kernel) hi40]
    dsimp only
    congr 1
    split_ifs with hmod
    · have hiEq : 8 * (i / 8) = i := by omega
      have hres := hkfByte0 (8 * (i / 8)) (by omega)
      simpa only [Sym.eval, hiEq] using hres
    · have hiEq : 8 * (i / 8) + i % 8 = i := by omega
      have hres := hkfByte (8 * (i / 8)) (i % 8) (by omega) (by omega)
      simpa only [Sym.eval, UnOp.apply, low_W64, ext_W64, hiEq] using hres
  · have hb9_1 : env9.regions[1]? = some (outPtr, 40) := rfl
    intro p hp'
    rw [same_region hm12 hwf9 hb9_1 (by decide) p (fun h => hp' (.inl h)),
        show env9.mem0 = st11.data.dmem from rfl,
        hsame11 p (fun h => hp' (.inr h))]
  · refine ⟨?_, ?_, fun p hp' => hm12.kept hwf9 p (hke11 p hp')⟩
    · intro r hr
      cases r <;> try exact absurd hr (by decide)
      · exact UInt64.eq_of_toBitVec_eq ((hm12.regs .X19 _ rfl).trans (load_of_wordAt (r := 0) s19))
      · exact UInt64.eq_of_toBitVec_eq ((hm12.regs .X20 _ rfl).trans (load_of_wordAt (r := 0) s20))
      · exact UInt64.eq_of_toBitVec_eq ((hm12.regs .X21 _ rfl).trans (load_of_wordAt (r := 0) s21))
      · exact UInt64.eq_of_toBitVec_eq ((hm12.regs .X22 _ rfl).trans (load_of_wordAt (r := 0) s22))
      · exact (Match.reg_eq (r := .X23) hm9 hm12 rfl rfl).trans (hx23_28_11 .X23 (by simp))
      · exact (Match.reg_eq (r := .X24) hm9 hm12 rfl rfl).trans (hx23_28_11 .X24 (by simp))
      · exact (Match.reg_eq (r := .X25) hm9 hm12 rfl rfl).trans (hx23_28_11 .X25 (by simp))
      · exact (Match.reg_eq (r := .X26) hm9 hm12 rfl rfl).trans (hx23_28_11 .X26 (by simp))
      · exact (Match.reg_eq (r := .X27) hm9 hm12 rfl rfl).trans (hx23_28_11 .X27 (by simp))
      · exact (Match.reg_eq (r := .X28) hm9 hm12 rfl rfl).trans (hx23_28_11 .X28 (by simp))
      · exact UInt64.eq_of_toBitVec_eq ((hm12.regs .X29 _ rfl).trans (load_of_wordAt (r := 0) s29))
    · apply UInt64.eq_of_toBitVec_eq
      refine (hm12.sp).trans ?_
      exact BitVec.sub_add_cancel _ _

/-- **AArch64 `shake256` meets its contract (2 or 3 non-empty parts, total length < 135).** -/
theorem shake256_spec [Host] {k : Nat} (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos))
    (hkeccakF : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost)
    (parts : List (BitVec 64 × List UInt8)) :
    Spec (Labels.label Shake256.entryLabel) (Shake256Pre parts) (Shake256Post parts) := by
  intro m0 hpre
  rw [hp.label Shake256.entry_at, show Shake256.entryOffset = 0 from rfl, Nat.add_zero]
  refine Eventually.bind (absorb_phase hp hmemset hupdate hpre) fun st5 hA =>
    finalize_phase hp hmemset hkeccakF hpre hA

end

end EthVRF.Proofs.Arm.Shake256
