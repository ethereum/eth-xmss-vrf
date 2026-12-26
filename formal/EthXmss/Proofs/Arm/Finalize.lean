module

public import EthXmss.Proofs.Arm.FinalizeBlocks
public import EthXmss.Proofs.Arm.Mem
public import EthXmss.Proofs.Arm.KeccakF.Spec
public import EthXmss.Proofs.Common.HasherBytes

/-!
# Verified AArch64 `Hasher::finalize` for leanXMSS

Proves `finalize_spec`: pads the buffer via `memset` + two `eor` bytes, XORs the 17 rate words in
`.LFinalize_1`, invokes `keccak_f(h)`, restores its 32-byte frame, and tail-calls `b memcpy(out, h, 32)`.
-/

namespace EthXmss.Proofs.Arm.Finalize

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `Hasher::finalize`: 32 frame + 192 `keccak_f`. -/
abbrev finalizeStack : Nat := 224

/-- Precondition for AArch64 `Hasher::finalize(out, h)`. -/
def FinalizePre [Labels] (a : List UInt8) (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  let h := m.regs.X1.toBitVec
  let sb := stackBelow m finalizeStack
  StackOk m finalizeStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 sb finalizeStack) ∧
  Mapped m.dmem h 344 ∧ NoWrap h 344 ∧
  Apart h 344 sb finalizeStack ∧
  Apart xmssRcAddr 192 h 344 ∧
  HasherHolds (EthXmss.Model.Arm.bytesOf m.dmem h 344) a ∧
  Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
  Apart out 32 sb finalizeStack ∧
  Apart h 344 out 32

/-- Postcondition for AArch64 `Hasher::finalize(out, h)`. -/
def FinalizePost (a : List UInt8) (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  let h := m.regs.X1.toBitVec
  BytesAt m'.dmem out (hashBytes a) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange out 32 p ∨ InRange h 344 p ∨ InRange (stackBelow m finalizeStack) finalizeStack p) ∧
  Saved m m'

end

public section

private theorem b1a_in_code : b1a.IsInfixAt Finalize.code Finalize.b1Offset := by
  have h : b1a ++ b1b = Finalize.b1 := List.take_append_drop 4 _
  have := Finalize.b1_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b1b_in_code : b1b.IsInfixAt Finalize.code (Finalize.b1Offset + 4) := by
  have h : b1a ++ b1b = Finalize.b1 := List.take_append_drop 4 _
  have := Finalize.b1_in_code; rw [← h] at this
  have h2 := (List.IsInfixAt.append this).2
  rwa [show b1a.length = 4 from rfl] at h2

private theorem b1b_next : Finalize.b1Offset + 4 + b1b.length = Finalize.b2Offset := by decide

private theorem getD_bytesOf (d : DataMem) (a : BitVec 64) {n i : Nat} (hi : i < n) :
    (EthXmss.Model.Arm.bytesOf d a n).getD i 0 = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [EthXmss.Model.Arm.bytesOf, List.getD_eq_getElem?_getD, hi]

private theorem byteOf_mod' (x : BitVec 64) (k : Nat) :
    byteOf x k = UInt8.ofNat (x.toNat / 2 ^ (8 * k) % 256) := by
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UInt8.toNat_ofNat']; omega

private theorem byteOf_xor_u64 (x y : BitVec 64) (k : Nat) :
    byteOf (x ^^^ y) k = byteOf x k ^^^ byteOf y k := by
  rw [byteOf_mod', byteOf_mod', byteOf_mod']; exact u64_xor_byte

private theorem byteOf_load8 {env : Env} {r k : Nat} {b : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (b, sz)) (hk : k < 8) :
    byteOf (env.load r 0 8) k = (env.mem0.get? (b + BitVec.ofNat 64 k)).getD 0 := by
  have h := EthXmss.Model.Arm.Sym.byteOf_load (env := env) (r := r) (off := 0) (n := 8) (t := k) hk (by decide)
  rw [show env.base r = b by simp [Env.base, hr], Nat.zero_add] at h; exact h

private theorem load1_eq (env : Env) {r off : Nat} {a : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (a, sz)) :
    env.load r off 1 = BitVec.ofNat 64 ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat := by
  unfold Env.load
  simp only [Env.base, hr, Option.map_some, Option.getD_some, List.range_succ, List.range_zero,
    List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, Int.ofBytes, List.foldr]
  apply BitVec.eq_of_toNat_eq
  have hlt := ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat_lt
  simp only [Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega

private theorem wordAt_of_holds {d : DataMem} {h : BitVec 64} {a : List UInt8}
    (hmap : Mapped d h 344) (hh : HasherHolds (EthXmss.Model.Arm.bytesOf d h 344) a) :
    WordAt d (h + 336#64) (BitVec.ofNat 64 (a.length % 136)) := by
  obtain ⟨rest, hr, hbytes⟩ := hh
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  have hget := congrArg (fun l => l.getD (336 + j) 0) hbytes
  rw [getD_bytesOf d h (by omega)] at hget
  have hlen1 : (stateBytes (sponge a) ++ (a.drop (136 * (a.length / 136)) ++ rest)).length = 336 := by
    simp only [List.length_append, length_stateBytes, List.length_drop, hr]; omega
  rw [show stateBytes (sponge a) ++ (a.drop (136 * (a.length / 136)) ++ (rest ++ EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64)) =
      (stateBytes (sponge a) ++ (a.drop (136 * (a.length / 136)) ++ rest)) ++ EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64 by
    simp only [List.append_assoc]] at hget
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left] at hget
  rw [show (EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64)[j]?.getD 0 =
      (EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64).getD j 0 from rfl,
    wordBytes_toUInt64_getD _ (by omega) hj, ← byteOf_mod'] at hget
  rw [addr_add]
  have hm := hmap (336 + j) (by omega)
  revert hm hget
  cases d.get? (h + BitVec.ofNat 64 (336 + j)) with
  | none => simp
  | some b =>
    intro hget _
    simp only [Option.getD_some, List.getElem_map, List.getElem_range] at hget ⊢
    exact congrArg some hget

variable [Host] {k : Nat}

/-- Run the 17-iteration XOR loop `Finalize.b2` from `q = 0` to `q = 17` (exiting to `b3`). -/
private theorem xor_loop_spec (hp : Placed Finalize.code k) {h : BitVec 64} {st0 : MachineState}
    (hpc0 : st0.pc = Host.addrOf (k + Finalize.b2Offset))
    (hmap : Mapped st0.data.dmem h 344) (hnw : NoWrap h 344)
    (hx19 : st0.data.regs.X19.toBitVec = h) (hx8 : st0.data.regs.X8.toBitVec = 0#64) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + Finalize.b3Offset) ∧
        (∀ r, calleeSaved r = true → st.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
        st.data.regs.SP = st0.data.regs.SP ∧
        (∀ j < 136, st.data.dmem.get? (h + BitVec.ofNat 64 j) =
          some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
                (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
        SameOutside st0.data.dmem st.data.dmem (InRange h 136) ∧
        Kept st0.data.dmem st.data.dmem) st0 := by
  let Inv (q : Nat) (st : MachineState) : Prop :=
    st.pc = Host.addrOf (k + Finalize.b2Offset) ∧ q < 17 ∧
    st.data.regs.X19.toBitVec = h ∧ st.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * q) ∧
    (∀ r, calleeSaved r = true → st.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
    st.data.regs.SP = st0.data.regs.SP ∧
    (∀ j < 8 * q, st.data.dmem.get? (h + BitVec.ofNat 64 j) =
      some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
            (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
    SameOutside st0.data.dmem st.data.dmem (InRange h (8 * q)) ∧
    Kept st0.data.dmem st.data.dmem
  have step : ∀ q st, Inv q st →
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + Finalize.b3Offset) ∧
          (∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
          st'.data.regs.SP = st0.data.regs.SP ∧
          (∀ j < 136, st'.data.dmem.get? (h + BitVec.ofNat 64 j) =
            some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
                  (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
          SameOutside st0.data.dmem st'.data.dmem (InRange h 136) ∧
          Kept st0.data.dmem st'.data.dmem) ∨ Inv (q + 1) st') st := by
    intro q st ⟨hpc, hlt, hx19s, hx8s, hcal, hsp, hxored, hsame, hkept⟩
    unfold NoWrap at hnw
    let p0 := h + BitVec.ofNat 64 (8 * q)
    let p1 := h + BitVec.ofNat 64 (200 + 8 * q)
    have hp0N : p0.toNat = h.toNat + 8 * q := add_toNat (by omega)
    have hp1N : p1.toNat = h.toNat + (200 + 8 * q) := add_toNat (by omega)
    let env := Env.ofMachine st.data [(p0, 8), (p1, 8)]
    have hwf : env.WF := Env.wf_of
      ⟨⟨fun j hj => by rw [addr_add]; exact hkept _ (hmap _ (by omega)), by unfold NoWrap; dsimp only; omega⟩,
       ⟨fun j hj => by rw [addr_add]; exact hkept _ (hmap _ (by omega)), by unfold NoWrap; dsimp only; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by unfold Apart; dsimp only; omega))
    have hm : Match env sB2 st.data := match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl trivial trivial trivial
      ⟨by sym_simp; simp [Env.ofMachine_regs, Reg64s.getXReg, hx19s, hx8s, p0],
       by sym_simp; simp [Env.ofMachine_regs, Reg64s.getXReg, hx19s, hx8s, p1, BitVec.add_assoc,
            BitVec.add_comm (BitVec.ofNat 64 (8 * q)), ← BitVec.ofNat_add], trivial⟩
    refine exec_at (infix_of Finalize.b2_in_code (by decide) hp) fin_b2 hwf hpc hm
      fun st' hm' hpc' => ?_
    have hsav := Match.saved hm hm' hwf rfl rfl
    have hcal' : ∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st0.data.regs.getXReg r :=
      fun r hr => (hsav.1 r hr).trans (hcal r hr)
    have hsp' : st'.data.regs.SP = st0.data.regs.SP := hsav.2.1.trans hsp
    have hx19' : st'.data.regs.X19.toBitVec = h := by
      rw [show st'.data.regs.X19 = st.data.regs.X19 from hsav.1 .X19 (by decide), hx19s]
    have hx8' : st'.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * (q + 1)) := by
      have h' := hm'.regs .X8 _ rfl; sym_simp at h'
      show (st'.data.regs.getXReg .X8).toBitVec = _
      rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx8s, ← BitVec.ofNat_add, Nat.mul_succ]
    have hkept' : Kept st0.data.dmem st'.data.dmem := fun p hp' => hm'.kept hwf p (hkept p hp')
    have hsame'_s : SameOutside st.data.dmem st'.data.dmem (InRange p0 8) := fun p hp' =>
      hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
        simp only [env, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
        dsimp only at h1 h2; exact hp' ((inRange_iff (by omega)).mpr (by omega))
    have hsame' : SameOutside st0.data.dmem st'.data.dmem (InRange h (8 * (q + 1))) := fun p hp' => by
      rw [hsame'_s p (fun h8 => hp' (by rw [inRange_iff (by omega), hp0N] at h8; rw [inRange_iff (by omega)]; omega)),
        hsame p (fun hq => hp' (by rw [inRange_iff (by omega)] at hq; rw [inRange_iff (by omega)]; omega))]
    have hxored' : ∀ j < 8 * (q + 1), st'.data.dmem.get? (h + BitVec.ofNat 64 j) =
        some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
              (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0) := fun j hj => by
      by_cases hltq : j < 8 * q
      · rw [hsame'_s _ (by rw [inRange_iff (by omega), hp0N, add_toNat (by omega)]; omega)]
        exact hxored j hltq
      · have hk : j - 8 * q < 8 := by omega
        have hm_j := hm'.mem 0 p0 8 rfl (j - 8 * q) hk
        rw [addr_add, show 8 * q + (j - 8 * q) = j by omega] at hm_j
        rw [hm_j]; simp only [memByte, findWrite, Nat.zero_le, Nat.zero_add, hk, and_self, ↓reduceIte, Nat.sub_zero]
        congr 1; sym_simp
        rw [byteOf_xor_u64, byteOf_load8 (r := 1) rfl hk, byteOf_load8 (r := 0) rfl hk]
        simp only [env, Env.ofMachine_mem0, p0, p1, addr_add,
          show 8 * q + (j - 8 * q) = j by omega, show 200 + 8 * q + (j - 8 * q) = 200 + j by omega]
        rw [hsame _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega),
          hsame _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega), UInt8.xor_comm]
    simp only [PcOk] at hpc'; sym_simp at hpc'
    simp only [env, Env.ofMachine_regs, Reg64s.getXReg, hx8s] at hpc'
    have hcmp : (BitVec.ofNat 64 (8 * q) + 8#64 == 136#64) = decide (q + 1 = 17) := by
      rw [← BitVec.ofNat_add, show 8 * q + 8 = 8 * (q + 1) by omega]
      by_cases h17 : q + 1 = 17
      · rw [h17]; decide
      · simp only [h17, decide_false, beq_eq_false_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
    rw [hcmp] at hpc'
    by_cases h17 : q + 1 = 17
    · simp only [h17, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
      rw [h17] at hxored' hsame'
      exact .done _ (.inl ⟨by rw [hpc', Nat.add_assoc, show Finalize.b2Offset + Finalize.b2.length = Finalize.b3Offset by decide],
        hcal', hsp', hxored', hsame', hkept'⟩)
    · simp only [h17, decide_false, Bool.not_false, ↓reduceIte] at hpc'
      exact .done _ (.inr ⟨hpc'.trans (hp.label Finalize.label_1_at), by omega,
        hx19', hx8', hcal', hsp', hxored', hsame', hkept'⟩)
  exact Sym.loop (fun μ st => ∃ q, μ = 17 - q ∧ Inv q st)
    (fun _ _ ⟨q, _, hI⟩ => Eventually.mono (step q _ hI) fun st' h =>
      h.imp_right fun h' => ⟨17 - (q + 1), by have := hI.2.1; omega, q + 1, rfl, h'⟩)
    ⟨0, rfl, ⟨hpc0, by decide, hx19, hx8, fun _ _ => rfl, rfl, fun _ hj => absurd hj (by omega),
      (fun _ _ => rfl), fun _ h => h⟩⟩

/-- Phase 1 of `Hasher::finalize`: save frame, `memset` tail to 0, write `0x01` and `0x80` pad bytes,
arriving at `Finalize.b2Offset`. -/
private theorem pad_spec (hp : Placed Finalize.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    {a : List UInt8} (m0 : MachineData) (hpre : FinalizePre a m0) :
    let h := m0.regs.X1.toBitVec
    let frm := stackBelow m0 32
    let H0 := EthXmss.Model.Arm.bytesOf m0.dmem h 344
    let pos := a.length % 136
    Eventually (step1 Host.exe) (fun st1b =>
      st1b.pc = Host.addrOf (k + Finalize.b2Offset) ∧
      st1b.data.regs.SP.toBitVec = frm ∧
      st1b.data.regs.X19.toBitVec = h ∧
      st1b.data.regs.X20 = m0.regs.X0 ∧
      st1b.data.regs.X8.toBitVec = 0#64 ∧
      (∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
        st1b.data.regs.getXReg r = m0.regs.getXReg r) ∧
      WordAt st1b.data.dmem (frm + 0#64) m0.regs.X30.toBitVec ∧
      WordAt st1b.data.dmem (frm + 8#64) m0.regs.X21.toBitVec ∧
      WordAt st1b.data.dmem (frm + 16#64) m0.regs.X20.toBitVec ∧
      WordAt st1b.data.dmem (frm + 24#64) m0.regs.X19.toBitVec ∧
      (∀ j < 200, st1b.data.dmem.get? (h + BitVec.ofNat 64 j) = m0.dmem.get? (h + BitVec.ofNat 64 j)) ∧
      (∀ j < 136, (st1b.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0 =
        (finalBlock ((H0.drop 200).take pos)).getD j 0) ∧
      SameOutside m0.dmem st1b.data.dmem (fun p => InRange h 344 p ∨ InRange frm 32 p) ∧
      Kept m0.dmem st1b.data.dmem) { pc := Host.addrOf (k + Finalize.entryOffset), data := m0 } := by
  obtain ⟨hstk, _, hmapH, hnwH, hapH, _, hholds0, _, _, _, _⟩ := id hpre
  set h := m0.regs.X1.toBitVec
  set sb := stackBelow m0 finalizeStack
  set frm := stackBelow m0 32
  set H0 := EthXmss.Model.Arm.bytesOf m0.dmem h 344
  set pos := a.length % 136
  have hposLt : pos < 136 := Nat.mod_lt _ (by decide)
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp224 : 224 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 224 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 224) (by simpa [UInt64.toNat_toBitVec] using hsp224)
    simpa [sb, stackBelow, finalizeStack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 32 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 32) (by
      have : 32 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hfrmNw : NoWrap frm 32 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap0 : Mapped m0.dmem frm 32 := fun i hi => by
    have := hstk.2.2 (192 + i) (by show 192 + i < 224; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 finalizeStack + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 224) (m := 32) (by decide)] at this
  have hapFrmH : Apart frm 32 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 224 ≤ h.toNat at hapH; omega
  let env0 := Env.ofMachine m0 [(frm, 32), (h, 344)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap0, hfrmNw⟩, ⟨hmapH, hnwH⟩, trivial⟩
    (List.pairwise_pair.mpr hapFrmH)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, rfl, nofun, trivial⟩
      (show m0.regs.SP.toBitVec = frm + BitVec.ofInt 64 32 from (BitVec.sub_add_cancel _ _).symm)
      ⟨(BitVec.add_zero h).symm, trivial⟩ trivial trivial trivial
  have hposW0 : WordAt m0.dmem (h + 336#64) (BitVec.ofNat 64 pos) := wordAt_of_holds hmapH hholds0
  have hposLoad0 : env0.load 1 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 1) hposW0
  refine exec_at (infix_of Finalize.b0_in_code (by decide) hp) fin_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (frm, 32) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange frm 32) :=
    same_region hm0' hwf0 hb0_0 (by decide)
  have hslots0 :
      WordAt st0.data.dmem (frm + 0#64) m0.regs.X30.toBitVec ∧
      WordAt st0.data.dmem (frm + 8#64) m0.regs.X21.toBitVec ∧
      WordAt st0.data.dmem (frm + 16#64) m0.regs.X20.toBitVec ∧
      WordAt st0.data.dmem (frm + 24#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 0) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 8) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 16) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 24) (by decide) rfl) (by sym_simp; rfl)⟩
  have hcalHigh0 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
      st0.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq (r := _) hm0 hm0' rfl rfl
  have hmin135 : (if (BitVec.ofNat 64 pos).ult 135#64 = true then BitVec.ofNat 64 pos else 135#64) =
      BitVec.ofNat 64 pos := by
    by_cases h135 : pos = 135
    · rw [h135]; decide
    · have : (BitVec.ofNat 64 pos).ult 135#64 = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      simp [this]
  have hsp0 : st0.data.regs.SP.toBitVec = frm := (hm0'.sp).trans (BitVec.add_zero _)
  have hx19_0 : st0.data.regs.X19.toBitVec = h := (hm0'.regs .X19 _ rfl).trans (BitVec.add_zero _)
  have hx20_0 : st0.data.regs.X20 = m0.regs.X0 :=
    UInt64.toBitVec_inj.mp (by have h' := hm0'.regs .X20 _ rfl; sym_simp at h'; exact h')
  have hx21_0 : st0.data.regs.X21.toBitVec = h + BitVec.ofNat 64 pos := by
    have h' := hm0'.regs .X21 _ rfl; sym_simp at h'
    rw [hposLoad0, hmin135, show env0.base 1 = h from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h'
    exact h'
  have hx0_0 : st0.data.regs.X0.toBitVec = h + BitVec.ofNat 64 (200 + pos) := by
    have h' := hm0'.regs .X0 _ rfl; sym_simp at h'
    rw [hposLoad0, hmin135, show env0.base 1 = h from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h'
    show (st0.data.regs.getXReg .X0).toBitVec = _
    rw [h', BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 pos), ← BitVec.ofNat_add]
  have hx1_0 : st0.data.regs.X1.toBitVec = 0#64 := by
    have h' := hm0'.regs .X1 _ rfl; sym_simp at h'; exact h'
  have hx2_0 : st0.data.regs.X2.toBitVec = BitVec.ofNat 64 (136 - pos) := by
    have h' := hm0'.regs .X2 _ rfl; sym_simp at h'
    rw [hposLoad0, hmin135] at h'
    show (st0.data.regs.getXReg .X2).toBitVec = _; rw [h']
    apply BitVec.eq_of_toNat_eq; rw [sub_toNat (by simp [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 136 - pos < 2 ^ 64)]
  have hx2_0N : st0.data.regs.X2.toNat = 136 - pos := by
    show st0.data.regs.X2.toBitVec.toNat = _; rw [hx2_0, BitVec.toNat_ofNat]; omega
  have hmsPre : MemsetPre st0.data :=
    ⟨by show Mapped st0.data.dmem st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
        rw [hx0_0, hx2_0N]; intro j hj; rw [addr_add]; exact hke0 _ (hmapH _ (by omega)),
     by show NoWrap st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
        rw [hx0_0, hx2_0N]; unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc0 hmemset hmsPre fun st1 hpc1 hmsPost => ?_
  obtain ⟨-, hfil1, hsame1_0, hsav1⟩ := hmsPost
  rw [hx0_0, hx2_0N, show st0.data.regs.X1.toUInt8 = 0 by
    show UInt8.ofNat st0.data.regs.X1.toBitVec.toNat = 0; rw [hx1_0]; rfl] at hfil1
  rw [hx0_0, hx2_0N] at hsame1_0
  have hpc1a : st1.pc = Host.addrOf (k + Finalize.b1Offset) := by
    rw [hpc1, Nat.add_assoc, show Finalize.b0Offset + Finalize.b0.length = Finalize.b1Offset by decide]
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by rw [hsav1.2.1, hsp0]
  have hx19_1 : st1.data.regs.X19.toBitVec = h := by
    rw [show st1.data.regs.X19 = st0.data.regs.X19 from hsav1.1 .X19 (by decide), hx19_0]
  have hx20_1 : st1.data.regs.X20 = m0.regs.X0 := (hsav1.1 .X20 (by decide)).trans hx20_0
  have hx21_1 : st1.data.regs.X21.toBitVec = h + BitVec.ofNat 64 pos := by
    rw [show st1.data.regs.X21 = st0.data.regs.X21 from hsav1.1 .X21 (by decide), hx21_0]
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2.2 p (hke0 p hp')
  let padAddr := h + BitVec.ofNat 64 (200 + pos)
  have hpadNw : NoWrap padAddr 1 := by unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega
  let env1a := Env.ofMachine st1.data [(padAddr, 1)]
  have hwf1a : env1a.WF := Env.wf_of ⟨⟨fun j hj => by
    rw [show j = 0 by omega, BitVec.add_zero]; exact hke1 _ (hmapH (200 + pos) (by omega)), hpadNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1a : Match env1a sB1a st1.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by show (st1.data.regs.getXReg .X21).toBitVec = _
        sym_simp
        rw [show (st1.data.regs.getXReg .X21).toBitVec = h + BitVec.ofNat 64 pos from hx21_1,
          show env1a.base 0 = padAddr from rfl]
        simp only [padAddr]
        rw [BitVec.ofNat_add, BitVec.add_comm (200#64 : BitVec 64), ← BitVec.add_assoc h,
          BitVec.add_assoc (h + BitVec.ofNat 64 pos),
          show (200#64 : BitVec 64) + BitVec.ofInt 64 (-200) = 0#64 by decide,
          BitVec.add_zero], trivial⟩
    trivial trivial trivial
  refine exec_at (infix_of b1a_in_code (by decide) hp) fin_b1a hwf1a hpc1a hm1a
    fun st1a hm1a' hpc1a' => ?_
  have hpc1b : st1a.pc = Host.addrOf (k + (Finalize.b1Offset + 4)) := by
    simp only [PcOk] at hpc1a'; rw [hpc1a', Nat.add_assoc]; rfl
  have hsav1a := Match.saved hm1a hm1a' hwf1a rfl rfl
  have hsp1a : st1a.data.regs.SP.toBitVec = frm := by rw [hsav1a.2.1, hsp1]
  have hx19_1a : st1a.data.regs.X19.toBitVec = h := by
    rw [show st1a.data.regs.X19 = st1.data.regs.X19 from hsav1a.1 .X19 (by decide), hx19_1]
  have hx20_1a : st1a.data.regs.X20 = m0.regs.X0 := (hsav1a.1 .X20 (by decide)).trans hx20_1
  have hx8_1a : st1a.data.regs.X8.toBitVec = 0#64 := by
    have h' := hm1a'.regs .X8 _ rfl; sym_simp at h'; exact h'
  have hke1a : Kept m0.dmem st1a.data.dmem := fun p hp' => hm1a'.kept hwf1a p (hke1 p hp')
  have hsame1a_1 : SameOutside st1.data.dmem st1a.data.dmem (InRange padAddr 1) := fun p hp' =>
    hm1a'.get?_mem0 hwf1a fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      simp only [env1a, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
      dsimp only at h1 h2; exact hp' ((inRange_iff hpadNw).mpr (by omega))
  have hpadByte1a : st1a.data.dmem.get? padAddr = some 0x01 := by
    have hm_0 := hm1a'.mem 0 padAddr 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at hm_0; rw [hm_0]
    simp only [memByte, findWrite]
    have hl0 : env1a.load 0 0 1 = 0#64 := by
      rw [load1_eq env1a (r := 0) (off := 0) rfl]; simp only [env1a, Env.ofMachine_mem0, BitVec.add_zero]
      have hf := hfil1 0 (by simp; omega); rw [BitVec.add_zero, List.getElem_replicate] at hf
      rw [hf]; rfl
    change some (byteOf (Sym.eval env1a (.bin .eor .W32 (.load 0 0 1) (.lit 1))) 0) = some 0x01
    sym_simp; rw [hl0]; rfl
  let env1b := Env.ofMachine st1a.data [(h, 344)]
  have hwf1b : env1b.WF := Env.wf_of ⟨⟨fun j hj => hke1a _ (hmapH j hj), hnwH⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1b : Match env1b sB1b st1a.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨hx19_1a.trans (BitVec.add_zero h).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b1b_in_code (by decide) hp) fin_b1b hwf1b hpc1b hm1b
    fun st1b hm1b' hpc1b' => ?_
  have hsav1b := Match.saved hm1b hm1b' hwf1b rfl rfl
  have hsame1b_1a : SameOutside st1a.data.dmem st1b.data.dmem (InRange (h + 335#64) 1) := fun p hp' =>
    hm1b'.get?_mem0 hwf1b fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      simp only [env1b, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
      dsimp only at h1 h2; apply hp'
      unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsame1b_st0 : SameOutside st0.data.dmem st1b.data.dmem (InRange h 344) := fun p hp' => by
    rw [hsame1b_1a p (fun h1 => hp' (by
          unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega)),
      hsame1a_1 p (fun h1 => hp' (by
          unfold NoWrap at hnwH; rw [inRange_iff hpadNw, add_toNat (by omega)] at h1
          rw [inRange_iff hnwH]; omega)),
      hsame1_0 p (fun h1 => hp' (by
          unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega))]
  have liftSlot1b : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 32 →
      WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st1b.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame1b_st0 _ (by
      unfold NoWrap at hnwH; unfold Apart at hapFrmH
      rw [inRange_iff hnwH, add_toNat (by omega)]; omega), ← addr_add]
    exact hw j (by simp [hj])
  refine .done _ ⟨?_, by rw [hsav1b.2.1, hsp1a],
    by rw [show st1b.data.regs.X19 = st1a.data.regs.X19 from hsav1b.1 .X19 (by decide), hx19_1a],
    (hsav1b.1 .X20 (by decide)).trans hx20_1a,
    by show (st1b.data.regs.getXReg .X8).toBitVec = _
       rw [Match.reg_eq (r := .X8) hm1b hm1b' rfl rfl]; exact hx8_1a,
    fun r hr => by
      have hcal : calleeSaved r = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hsav1b.1 r hcal).trans ((hsav1a.1 r hcal).trans ((hsav1.1 r hcal).trans (hcalHigh0 r hr))),
    liftSlot1b (by decide) hslots0.1, liftSlot1b (by decide) hslots0.2.1,
    liftSlot1b (by decide) hslots0.2.2.1, liftSlot1b (by decide) hslots0.2.2.2,
    ?_, ?_, ?_, fun p hp' => hm1b'.kept hwf1b p (hke1a p hp')⟩
  · simp only [PcOk] at hpc1b'; rw [hpc1b', Nat.add_assoc, b1b_next]
  · intro j hj
    rw [hsame1b_1a _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw, add_toNat (by omega),
          add_toNat (by omega)]; omega),
      hsame1_0 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame0 _ (by unfold NoWrap at hnwH; unfold Apart at hapFrmH; rw [inRange_iff hfrmNw, add_toNat (by omega)]; omega)]
  · intro j hj
    have htailLen : ((H0.drop 200).take pos).length = pos := by simp [H0, EthXmss.Model.Arm.bytesOf]; omega
    rw [getD_finalBlock _ (by change ((H0.drop 200).take pos).length < 136; omega) hj, htailLen]
    have htailGet : ∀ t < pos, ((H0.drop 200).take pos).getD t 0 =
        (m0.dmem.get? (h + BitVec.ofNat 64 (200 + t))).getD 0 := fun t ht => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, getD_bytesOf m0.dmem h (by omega)]
    by_cases h135 : j = 135
    · subst h135
      have hm_335 := hm1b'.mem 0 h 344 rfl 335 (by decide)
      rw [hm_335]; simp only [memByte, findWrite, Nat.le_refl, show (335 : Nat) < 335 + 1 by decide,
        and_self, ↓reduceIte, Nat.sub_self, Option.getD_some]
      have hl335 := load1_eq env1b (r := 0) (off := 335) rfl
      have hb335 : (st1a.data.dmem.get? (h + 335#64)).getD 0 =
          if pos = 135 then (0x01 : UInt8) else 0 := by
        by_cases hp135 : pos = 135
        · simp only [hp135, ↓reduceIte]
          have : h + 335#64 = padAddr := by simp [padAddr, hp135]
          rw [this, hpadByte1a]; rfl
        · simp only [hp135, ↓reduceIte]
          rw [hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw,
            add_toNat (by omega), add_toNat (by omega)]; omega)]
          have hf := hfil1 (135 - pos) (by simp; omega)
          rw [addr_add, show 200 + pos + (135 - pos) = 335 by omega, List.getElem_replicate] at hf
          rw [hf]; rfl
      change byteOf (Sym.eval env1b (.bin .eor .W32 (.load 0 335 1) (.lit 128))) 0 = _
      sym_simp; rw [hl335]; simp only [env1b, Env.ofMachine_mem0, hb335]
      have hnotlt : ¬(135 < pos) := by omega
      by_cases hp135 : pos = 135
      · simp [hp135]; decide
      · simp [hp135, hnotlt, Ne.symm hp135]; decide
    · rw [hsame1b_1a _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega)]
      by_cases hlt : j < pos
      · rw [hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw,
            add_toNat (by omega), add_toNat (by omega)]; omega),
          hsame1_0 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)]; omega),
          hsame0 _ (by unfold NoWrap at hnwH; unfold Apart at hapFrmH; rw [inRange_iff hfrmNw, add_toNat (by omega)]; omega),
          htailGet j hlt]
        have hne : j ≠ pos := by omega
        simp [hlt, hne, h135]
      · by_cases heq : j = pos
        · subst heq
          have : h + BitVec.ofNat 64 (200 + pos) = padAddr := rfl
          rw [this, hpadByte1a, Option.getD_some]; simp [h135]
        · rw [hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw,
            add_toNat (by omega), add_toNat (by omega)]; omega)]
          have hf := hfil1 (j - pos) (by simp; omega)
          rw [addr_add, show 200 + pos + (j - pos) = 200 + j by omega, List.getElem_replicate] at hf
          rw [hf, Option.getD_some]; simp [hlt, heq, h135]
  · intro p hp'
    rw [hsame1b_st0 p (fun h1 => hp' (.inl h1)), hsame0 p (fun h1 => hp' (.inr h1))]

/-- Phase 3 of `Hasher::finalize`: restore frame in `b4` and tail-call `b memcpy(out, h, 32)`. -/
private theorem tail_memcpy_spec (hp : Placed Finalize.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {a : List UInt8} {m0 : MachineData} {st4 : MachineState}
    (hpre : FinalizePre a m0)
    (hpc4 : st4.pc = Host.addrOf (k + Finalize.b4Offset))
    (hsp4 : st4.data.regs.SP.toBitVec = stackBelow m0 32)
    (hx19_4 : st4.data.regs.X19.toBitVec = m0.regs.X1.toBitVec)
    (hx20_4 : st4.data.regs.X20 = m0.regs.X0)
    (hcalHigh4 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
      st4.data.regs.getXReg r = m0.regs.getXReg r)
    (hslots4 :
      WordAt st4.data.dmem (stackBelow m0 32 + 0#64) m0.regs.X30.toBitVec ∧
      WordAt st4.data.dmem (stackBelow m0 32 + 8#64) m0.regs.X21.toBitVec ∧
      WordAt st4.data.dmem (stackBelow m0 32 + 16#64) m0.regs.X20.toBitVec ∧
      WordAt st4.data.dmem (stackBelow m0 32 + 24#64) m0.regs.X19.toBitVec)
    (hdig4 : ∀ j < 32, st4.data.dmem.get? (m0.regs.X1.toBitVec + BitVec.ofNat 64 j) =
      some ((hashBytes a).getD j 0))
    (hsame4 : SameOutside m0.dmem st4.data.dmem (fun p =>
      InRange m0.regs.X1.toBitVec 344 p ∨ InRange (stackBelow m0 finalizeStack) finalizeStack p))
    (hke4 : Kept m0.dmem st4.data.dmem) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ FinalizePost a m0 st.data) st4 := by
  obtain ⟨hstk, _, hmapH, hnwH, _, _, _, hmapO, hnwO, _, hapHO⟩ := id hpre
  set out := m0.regs.X0.toBitVec
  set h := m0.regs.X1.toBitVec
  set frm := stackBelow m0 32
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp224 : 224 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 32 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 32) (by
      have : 32 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hfrmNw : NoWrap frm 32 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap0 : Mapped m0.dmem frm 32 := fun i hi => by
    have := hstk.2.2 (192 + i) (by show 192 + i < 224; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 finalizeStack + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 224) (m := 32) (by decide)] at this
  let env4 := Env.ofMachine st4.data [(frm, 32)]
  have hwf4 : env4.WF := Env.wf_of ⟨⟨fun j hj => hke4 _ (hfrmMap0 j hj), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm4 : Match env4 sB4 st4.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp4.trans (BitVec.add_zero _).symm)
      trivial trivial trivial trivial
  have hl30 : env4.load 0 0 8 = m0.regs.X30.toBitVec := load_of_wordAt (r := 0) hslots4.1
  have hl21 : env4.load 0 8 8 = m0.regs.X21.toBitVec := load_of_wordAt (r := 0) hslots4.2.1
  have hl20 : env4.load 0 16 8 = m0.regs.X20.toBitVec := load_of_wordAt (r := 0) hslots4.2.2.1
  have hl19 : env4.load 0 24 8 = m0.regs.X19.toBitVec := load_of_wordAt (r := 0) hslots4.2.2.2
  refine exec_at (infix_of Finalize.b4_in_code (by decide) hp) fin_b4 hwf4 hpc4 hm4
    fun st5 hm5 hpc5 => ?_
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq hwf4 rfl
  have hsp5 : st5.data.regs.SP = m0.regs.SP :=
    UInt64.toBitVec_inj.mp ((hm5.sp).trans (BitVec.sub_add_cancel _ _))
  have hx30_5 : st5.data.regs.X30 = m0.regs.X30 :=
    UInt64.toBitVec_inj.mp ((hm5.regs .X30 _ rfl).trans hl30)
  have hx0_5 : st5.data.regs.X0.toBitVec = out := by
    have h' := hm5.regs .X0 _ rfl; sym_simp at h'
    show (st5.data.regs.getXReg .X0).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx20_4]
  have hx1_5 : st5.data.regs.X1.toBitVec = h := by
    have h' := hm5.regs .X1 _ rfl; sym_simp at h'
    show (st5.data.regs.getXReg .X1).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx19_4]
  have hx2_5 : st5.data.regs.X2.toBitVec = 32#64 := by
    have h' := hm5.regs .X2 _ rfl; sym_simp at h'; exact h'
  have hx2_5N : st5.data.regs.X2.toNat = 32 := by
    show st5.data.regs.X2.toBitVec.toNat = 32; rw [hx2_5]; rfl
  have hcal5 : ∀ r, calleeSaved r = true → st5.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact UInt64.toBitVec_inj.mp ((hm5.regs .X19 _ rfl).trans hl19)
    · exact UInt64.toBitVec_inj.mp ((hm5.regs .X20 _ rfl).trans hl20)
    · exact UInt64.toBitVec_inj.mp ((hm5.regs .X21 _ rfl).trans hl21)
    · exact (Match.reg_eq (r := .X22) hm4 hm5 rfl rfl).trans (hcalHigh4 .X22 (by simp))
    · exact (Match.reg_eq (r := .X23) hm4 hm5 rfl rfl).trans (hcalHigh4 .X23 (by simp))
    · exact (Match.reg_eq (r := .X24) hm4 hm5 rfl rfl).trans (hcalHigh4 .X24 (by simp))
    · exact (Match.reg_eq (r := .X25) hm4 hm5 rfl rfl).trans (hcalHigh4 .X25 (by simp))
    · exact (Match.reg_eq (r := .X26) hm4 hm5 rfl rfl).trans (hcalHigh4 .X26 (by simp))
    · exact (Match.reg_eq (r := .X27) hm4 hm5 rfl rfl).trans (hcalHigh4 .X27 (by simp))
    · exact (Match.reg_eq (r := .X28) hm4 hm5 rfl rfl).trans (hcalHigh4 .X28 (by simp))
    · exact (Match.reg_eq (r := .X29) hm4 hm5 rfl rfl).trans (hcalHigh4 .X29 (by simp))
  simp only [PcOk] at hpc5
  have hmcPre : MemcpyPre st5.data :=
    ⟨by show Mapped st5.data.dmem st5.data.regs.X0.toBitVec st5.data.regs.X2.toNat
        rw [hx0_5, hx2_5N, hd5]; exact fun j hj => hke4 _ (hmapO j hj),
     by show Mapped st5.data.dmem st5.data.regs.X1.toBitVec st5.data.regs.X2.toNat
        rw [hx1_5, hx2_5N, hd5]; exact fun j hj => hke4 _ (hmapH j (by omega)),
     by show NoWrap st5.data.regs.X0.toBitVec st5.data.regs.X2.toNat; rw [hx0_5, hx2_5N]; exact hnwO,
     by show NoWrap st5.data.regs.X1.toBitVec st5.data.regs.X2.toNat; rw [hx1_5, hx2_5N]; unfold NoWrap at hnwH ⊢; omega,
     by show Apart st5.data.regs.X0.toBitVec st5.data.regs.X2.toNat st5.data.regs.X1.toBitVec st5.data.regs.X2.toNat
        rw [hx0_5, hx1_5, hx2_5N]; unfold Apart at hapHO ⊢; omega⟩
  have hrun := hmemcpy st5.data hmcPre
  rw [← hpc5] at hrun
  exact Eventually.mono hrun fun st6 ⟨hpc6, _, hcop6, hsame6_5, hsav6⟩ => by
    rw [hx0_5, hx1_5, hx2_5N, hd5] at hcop6
    rw [hx0_5, hx2_5N, hd5] at hsame6_5
    refine ⟨by rw [hpc6]; simp only [retOf, hx30_5], ?_, ?_, ?_⟩
    · intro j hj
      have hlenH : (hashBytes a).length = 32 := by
        rw [show hashBytes a = Native.Keccak.wordsBytes (EthXmss.Protocol.KeccakHash.keccak256 a).toList from rfl,
          Native.Keccak.Proof.length_wordsBytes, Vector.length_toList]
      have hj32 : j < 32 := hlenH ▸ hj
      have hc := hcop6 j (by simp [EthXmss.Model.Arm.bytesOf, hj32])
      simp only [EthXmss.Model.Arm.bytesOf, List.getElem_map, List.getElem_range] at hc
      rw [hc, hdig4 j hj32, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some]
    · intro p hp'
      rw [hsame6_5 p (fun h1 => hp' (.inl h1)),
        hsame4 p (fun h1 => h1.elim (fun ha => hp' (.inr (.inl ha))) (fun hb => hp' (.inr (.inr hb))))]
    · exact ⟨fun r hr => (hsav6.1 r hr).trans (hcal5 r hr), hsav6.2.1.trans hsp5,
        fun p hp' => hsav6.2.2 p (by rw [hd5]; exact hke4 p hp')⟩

/-- **AArch64 `Hasher::finalize` meets its specification.** -/
theorem finalize_spec (hp : Placed Finalize.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) XmssKeccakFPre XmssKeccakFPost)
    {a : List UInt8} :
    Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a) := by
  intro m0 hpre
  obtain ⟨hstk, ⟨hrcB, hrcNw, hrcAp⟩, hmapH, hnwH, hapH, hapRcH, hholds0, _, _, _, _⟩ := id hpre
  set h := m0.regs.X1.toBitVec
  set sb := stackBelow m0 finalizeStack
  set frm := stackBelow m0 32
  set H0 := EthXmss.Model.Arm.bytesOf m0.dmem h 344
  set pos := a.length % 136
  have hsp224 : 224 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 224 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 224) (by simpa [UInt64.toNat_toBitVec] using hsp224)
    simpa [sb, stackBelow, finalizeStack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 32 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 32) (by
      have : 32 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hsbNw224 : NoWrap sb 224 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 32 := by unfold NoWrap; omega
  have hapFrmH : Apart frm 32 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 224 ≤ h.toNat at hapH; omega
  rw [hp.label Finalize.entry_at]
  refine Eventually.bind (pad_spec hp hmemset m0 hpre)
    fun st1b ⟨hpc2, hsp1b, hx19_1b, hx20_1b, hx8_1b, hcalHigh1b, hs1_0, hs1_8, hs1_16, hs1_24,
              hstUnch1b, hbuf1b, hsame1b, hke1b⟩ => ?_
  refine Eventually.bind (xor_loop_spec hp hpc2 (fun j hj => hke1b _ (hmapH j hj)) hnwH hx19_1b hx8_1b)
    fun st3 ⟨hpc3, hcal3_1b, hsp3_1b, hxored3, hsame3_1b, hkept3_1b⟩ => ?_
  have hsp3 : st3.data.regs.SP.toBitVec = frm := by rw [hsp3_1b, hsp1b]
  have hx19_3 : st3.data.regs.X19.toBitVec = h := by
    rw [show st3.data.regs.X19 = st1b.data.regs.X19 from hcal3_1b .X19 (by decide), hx19_1b]
  have hx20_3 : st3.data.regs.X20 = m0.regs.X0 := (hcal3_1b .X20 (by decide)).trans hx20_1b
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hkept3_1b p (hke1b p hp')
  have hsame3 : SameOutside m0.dmem st3.data.dmem (fun p => InRange h 344 p ∨ InRange sb finalizeStack p) := fun p hp' => by
    rw [hsame3_1b p (fun h1 => hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))),
      hsame1b p (fun h1 => h1.elim (fun ha => hp' (.inl ha))
        (fun hb => hp' (.inr (by rw [inRange_iff hfrmNw] at hb; rw [inRange_iff hsbNw224]; omega))))]
  have hxor200 : EthXmss.Model.Arm.bytesOf st3.data.dmem h 200 =
      xorBlock (H0.take 200) (finalBlock ((H0.drop 200).take pos)) := by
    apply ext_getD (by simp [EthXmss.Model.Arm.bytesOf, xorBlock, length_stateBytes])
    intro j hj
    have hj200 : j < 200 := by simpa [EthXmss.Model.Arm.bytesOf] using hj
    rw [getD_bytesOf _ _ hj200, getD_xorBlock _ _ hj200]
    have hstGet : (H0.take 200).getD j 0 = (m0.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj200, ← List.getD_eq_getElem?_getD,
        getD_bytesOf m0.dmem h (by omega)]
    by_cases h136 : j < 136
    · rw [if_pos_eq h136, hstGet, hxored3 j h136, Option.getD_some, hstUnch1b j hj200, hbuf1b j h136]
    · rw [if_neg_eq h136, hstGet, hsame3_1b _ (by
        unfold NoWrap at hnwH
        rw [inRange_iff (by omega), add_toNat (by omega)]; omega), hstUnch1b j hj200]
  refine exec_at (infix_of Finalize.b3_in_code (by decide) hp) fin_b3 (Env.wf_nil _) hpc3
    (match_nil _) fun st3b hm3b hpc3b => ?_
  have hd3b : st3b.data.dmem = st3.data.dmem := hm3b.dmem_eq (Env.wf_nil _) rfl
  have hsav3b := Match.saved (match_nil _) hm3b (Env.wf_nil _) rfl rfl
  have hsp3b : st3b.data.regs.SP.toBitVec = frm := by rw [hsav3b.2.1, hsp3]
  have hx0_3b : st3b.data.regs.X0.toBitVec = h := by
    have h' := hm3b.regs .X0 _ rfl; sym_simp at h'
    show (st3b.data.regs.getXReg .X0).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx19_3]
  have hsbKf : stackBelow st3b.data xmssKeccakFStack = sb := by
    unfold stackBelow; rw [hsp3b]; change (m0.regs.SP.toBitVec - 32#64) - 192#64 = m0.regs.SP.toBitVec - 224#64
    rw [BitVec.sub_sub]; rfl
  have hkfPre : XmssKeccakFPre st3b.data := by
    refine ⟨⟨by show st3b.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp3b]; have := hstk.1; omega,
      by show 192 ≤ st3b.data.regs.SP.toBitVec.toNat; rw [hsp3b]; omega, fun j hj => by
        rw [show st3b.data.regs.SP.toBitVec - BitVec.ofNat 64 xmssKeccakFStack = sb from hsbKf, hd3b]
        exact hke3 _ (hstk.2.2 j (by change j < 192 at hj; show j < 224; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by
          rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
            Native.Keccak.Proof.length_wordsBytes]; rfl
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hd3b, hsame3 _ (by
          rintro (h1 | h2)
          · unfold NoWrap at hnwH hrcNw; unfold Apart at hapRcH
            rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
          · unfold NoWrap at hrcNw; unfold Apart at hrcAp
            change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 224 ≤ xmssRcAddr.toNat at hrcAp
            rw [inRange_iff hsbNw224, add_toNat (by omega)] at h2; omega)]
        exact hrcB j hj, hrcNw, by
          rw [hsbKf]; unfold Apart at hrcAp ⊢
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 224 ≤ xmssRcAddr.toNat at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 192 ≤ xmssRcAddr.toNat; omega⟩,
      by rw [hx0_3b, hd3b]; exact fun j hj => hke3 _ (hmapH j (by omega)),
      by rw [hx0_3b]; unfold NoWrap at hnwH ⊢; omega,
      by rw [hx0_3b, hsbKf]; unfold Apart at hapH ⊢
         change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 224 ≤ h.toNat at hapH
         change h.toNat + 200 ≤ sb.toNat ∨ sb.toNat + 192 ≤ h.toNat; omega,
      by rw [hx0_3b]; unfold Apart at hapRcH ⊢; omega⟩
  refine call_then hpc3b hkf hkfPre fun st4 hpc4 hkfPost => ?_
  obtain ⟨hkfOut, hsame4_3b, hsav4⟩ := hkfPost
  rw [hx0_3b, hd3b] at hkfOut
  rw [hx0_3b, hsbKf, hd3b] at hsame4_3b
  have hsame4_1b : SameOutside st1b.data.dmem st4.data.dmem (fun p => InRange h 344 p ∨ InRange sb 192 p) := fun p hp' => by
    rw [hsame4_3b p (by
      rintro (h1 | h2)
      · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
      · exact hp' (.inr h2)),
      hsame3_1b p (fun h1 => hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega)))]
  have liftSlot4 : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 32 →
      WordAt st1b.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st4.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame4_1b _ (by
      rintro (h1 | h2)
      · unfold NoWrap at hnwH; unfold Apart at hapFrmH
        rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
      · rw [inRange_iff (by omega), add_toNat (by omega), hfrmN, hsbN] at h2; omega), ← addr_add]
    exact hw j (by simp [hj])
  refine tail_memcpy_spec hp hmemcpy hpre
    (by rw [hpc4, Nat.add_assoc, show Finalize.b3Offset + Finalize.b3.length = Finalize.b4Offset by decide])
    (by rw [hsav4.2.1, hsp3b])
    (by rw [show st4.data.regs.X19 = st3b.data.regs.X19 from hsav4.1 .X19 (by decide),
            show st3b.data.regs.X19 = st3.data.regs.X19 from hsav3b.1 .X19 (by decide), hx19_3])
    ((hsav4.1 .X20 (by decide)).trans ((hsav3b.1 .X20 (by decide)).trans hx20_3))
    (fun r hr => by
      have hcal : calleeSaved r = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hsav4.1 r hcal).trans ((hsav3b.1 r hcal).trans ((hcal3_1b r hcal).trans (hcalHigh1b r hr))))
    ⟨liftSlot4 (by decide) hs1_0, liftSlot4 (by decide) hs1_8,
     liftSlot4 (by decide) hs1_16, liftSlot4 (by decide) hs1_24⟩
    (fun j hj => by
      have hfinEq : hashBytes a = (keccakF (xorBlock (H0.take 200) (finalBlock ((H0.drop 200).take pos)))).take 32 := by
        rw [hashBytes, ← finalize_eq hholds0, finalize, bufLen_of_holds hholds0, absorb, digestOf]
      have hkfJ := hkfOut j (by rw [keccakF, length_stateBytes]; omega)
      rw [hkfJ, hxor200, hfinEq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
        List.getElem?_eq_getElem (by rw [keccakF, length_stateBytes]; omega), Option.getD_some])
    (fun p hp' => by
      rw [hsame4_3b p (by
        rintro (h1 | h2)
        · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
        · exact hp' (.inr (by change InRange sb 192 p at h2; rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw224]; omega))),
        hsame3 p hp'])
    (fun p hp' => hsav4.2.2 p (by rw [hd3b]; exact hke3 p hp'))

end

end EthXmss.Proofs.Arm.Finalize
