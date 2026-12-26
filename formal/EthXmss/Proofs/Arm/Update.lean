module

public import EthXmss.Proofs.Arm.UpdateBlocks
public import EthXmss.Proofs.Arm.Mem
public import EthXmss.Proofs.Arm.KeccakF.Spec
public import EthXmss.Proofs.Common.HasherBytes

/-!
# Verified AArch64 `Hasher::update` for leanXMSS (full multi-block loop)
-/

namespace EthXmss.Proofs.Arm.Update

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `Hasher::update`: 64 frame + 192 `keccak_f`. -/
abbrev updateStack : Nat := 256

/-- Precondition for AArch64 `Hasher::update(h, data, len)`. -/
def UpdatePre [Labels] (a : List UInt8) (m : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec
  let data := m.regs.X1.toBitVec
  let len := m.regs.X2.toNat
  let sb := stackBelow m updateStack
  0 < len ∧
  StackOk m updateStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 sb updateStack) ∧
  Mapped m.dmem h 344 ∧ NoWrap h 344 ∧
  Apart h 344 sb updateStack ∧
  Apart xmssRcAddr 192 h 344 ∧
  HasherHolds (EthXmss.Model.Arm.bytesOf m.dmem h 344) a ∧
  Mapped m.dmem data len ∧ NoWrap data len ∧
  Apart data len sb updateStack ∧
  Apart h 344 data len

/-- Postcondition for AArch64 `Hasher::update(h, data, len)`. -/
def UpdatePost (a : List UInt8) (m m' : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec
  let data := m.regs.X1.toBitVec
  let len := m.regs.X2.toNat
  HasherHolds (EthXmss.Model.Arm.bytesOf m'.dmem h 344)
    (a ++ EthXmss.Model.Arm.bytesOf m.dmem data len) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange h 344 p ∨ InRange (stackBelow m updateStack) updateStack p) ∧
  Saved m m'

end

public section

private theorem length_bytesOf (d : DataMem) (a : BitVec 64) (n : Nat) :
    (EthXmss.Model.Arm.bytesOf d a n).length = n := by
  simp [EthXmss.Model.Arm.bytesOf]

private theorem getD_bytesOf (d : DataMem) (a : BitVec 64) {n i : Nat} (hi : i < n) :
    (EthXmss.Model.Arm.bytesOf d a n).getD i 0 = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [EthXmss.Model.Arm.bytesOf, List.getD_eq_getElem?_getD, hi]

private theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    EthXmss.Model.Arm.bytesOf d' a n = EthXmss.Model.Arm.bytesOf d a n := by
  unfold EthXmss.Model.Arm.bytesOf
  apply List.map_congr_left
  intro i hi; rw [h i (List.mem_range.mp hi)]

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

private theorem wordAt_of_bytesAt_wordBytes {d : DataMem} {p : BitVec 64} {v : Nat}
    (hv : v < 2 ^ 64) (h : WordAt d p (BitVec.ofNat 64 v)) :
    ∀ j < 8, d.get? (p + BitVec.ofNat 64 j) =
      some ((EthXmss.Protocol.KeccakHash.wordBytes v.toUInt64).getD j 0) := fun j hj => by
  have hw := h j (by simp [hj])
  simp only [List.getElem_map, List.getElem_range] at hw
  rw [hw, wordBytes_toUInt64_getD v hv hj, byteOf_mod']

/-- Saved registers written by `b1` at `[sp - 64, sp)`. -/
private def SavedSlots (m0 : MachineData) (d : DataMem) : Prop :=
  let frm := stackBelow m0 64
  WordAt d (frm + 0#64) m0.regs.X30.toBitVec ∧
  WordAt d (frm + 8#64) m0.regs.X25.toBitVec ∧
  WordAt d (frm + 16#64) m0.regs.X24.toBitVec ∧
  WordAt d (frm + 24#64) m0.regs.X23.toBitVec ∧
  WordAt d (frm + 32#64) m0.regs.X22.toBitVec ∧
  WordAt d (frm + 40#64) m0.regs.X21.toBitVec ∧
  WordAt d (frm + 48#64) m0.regs.X20.toBitVec ∧
  WordAt d (frm + 56#64) m0.regs.X19.toBitVec

/-- Callee-saved regs `X26..X29` not spilled by `b1`. -/
private def CalHigh (m0 m : MachineData) : Prop :=
  ∀ r, r ∈ [XReg.X26, .X27, .X28, .X29] → m.regs.getXReg r = m0.regs.getXReg r

/-- Loop iterations only touch `[h, h + 344)` and `[sp - 256, sp - 64)` (leaving `[sp - 64, sp)` intact). -/
private def LoopChg (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange m0.regs.X0.toBitVec 344 p ∨ InRange (stackBelow m0 updateStack) 192 p

private structure LoopInv [Host] (m0 : MachineData) (a : List UInt8) (k off : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Update.b3Offset)
  lt : off < m0.regs.X2.toNat
  sp : st.data.regs.SP.toBitVec = stackBelow m0 64
  x19 : st.data.regs.X19 = m0.regs.X2
  x20 : st.data.regs.X20 = m0.regs.X0
  x21 : st.data.regs.X21 = m0.regs.X1
  x23 : st.data.regs.X23.toBitVec = m0.regs.X0.toBitVec + 200#64
  x24 : st.data.regs.X24.toBitVec = 136#64
  x9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 off
  x8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 ((a.length + off) % 136)
  calHigh : CalHigh m0 st.data
  holds : HasherHolds (EthXmss.Model.Arm.bytesOf st.data.dmem m0.regs.X0.toBitVec 344)
    (a ++ (EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X1.toBitVec m0.regs.X2.toNat).take off)
  slots : SavedSlots m0 st.data.dmem
  same : SameOutside m0.dmem st.data.dmem (fun p =>
    InRange m0.regs.X0.toBitVec 344 p ∨ InRange (stackBelow m0 updateStack) updateStack p)
  kept : Kept m0.dmem st.data.dmem

private abbrev UpdPost (a : List UInt8) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ UpdatePost a m0 st.data

variable [Host] {k : Nat}

/-- Epilogue `b12 → b13`: restores `X19..X25, X30`, `SP += 64`, `ret`. -/
private theorem epilogue_spec (hp : Placed Update.code k) {a : List UInt8} {m0 : MachineData}
    (hpre : UpdatePre a m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + Update.b12Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 64)
    (hcal : CalHigh m0 st.data)
    (hholds : HasherHolds (EthXmss.Model.Arm.bytesOf st.data.dmem m0.regs.X0.toBitVec 344)
      (a ++ EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X1.toBitVec m0.regs.X2.toNat))
    (hslots : SavedSlots m0 st.data.dmem)
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange m0.regs.X0.toBitVec 344 p ∨ InRange (stackBelow m0 updateStack) updateStack p))
    (hkept : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe) (UpdPost a m0) st := by
  obtain ⟨-, hstk, -⟩ := id hpre
  set sb := stackBelow m0 updateStack
  set frm := stackBelow m0 64
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp256 : 256 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 64 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 64) (by
      have : 64 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hfrmNw : NoWrap frm 64 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap0 : Mapped m0.dmem frm 64 := fun i hi => by
    have := hstk.2.2 (192 + i) (by show 192 + i < 256; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 updateStack + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 256) (m := 64) (by decide)] at this
  let env := Env.ofMachine st.data [(frm, 64)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => hkept _ (hfrmMap0 i hi), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sB12 st.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp.trans (BitVec.add_zero _).symm)
      trivial trivial trivial trivial
  obtain ⟨hs30, hs25, hs24, hs23, hs22, hs21, hs20, hs19⟩ := hslots
  have hl30 : env.load 0 0 8 = m0.regs.X30.toBitVec := load_of_wordAt (r := 0) hs30
  have hl25 : env.load 0 8 8 = m0.regs.X25.toBitVec := load_of_wordAt (r := 0) hs25
  have hl24 : env.load 0 16 8 = m0.regs.X24.toBitVec := load_of_wordAt (r := 0) hs24
  have hl23 : env.load 0 24 8 = m0.regs.X23.toBitVec := load_of_wordAt (r := 0) hs23
  have hl22 : env.load 0 32 8 = m0.regs.X22.toBitVec := load_of_wordAt (r := 0) hs22
  have hl21 : env.load 0 40 8 = m0.regs.X21.toBitVec := load_of_wordAt (r := 0) hs21
  have hl20 : env.load 0 48 8 = m0.regs.X20.toBitVec := load_of_wordAt (r := 0) hs20
  have hl19 : env.load 0 56 8 = m0.regs.X19.toBitVec := load_of_wordAt (r := 0) hs19
  refine exec_at (infix_of Update.b12_in_code (by decide) hp) upd_b12 hwf hpc hm
    fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have hsp1 : st1.data.regs.SP = m0.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    exact (hm1.sp).trans (BitVec.sub_add_cancel _ _)
  have hx30_1 : st1.data.regs.X30 = m0.regs.X30 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X30 _ rfl).trans hl30)
  have hcal1 : ∀ r, calleeSaved r = true → st1.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact UInt64.toBitVec_inj.mp ((hm1.regs .X19 _ rfl).trans hl19)
    · exact UInt64.toBitVec_inj.mp ((hm1.regs .X20 _ rfl).trans hl20)
    · exact UInt64.toBitVec_inj.mp ((hm1.regs .X21 _ rfl).trans hl21)
    · exact UInt64.toBitVec_inj.mp ((hm1.regs .X22 _ rfl).trans hl22)
    · exact UInt64.toBitVec_inj.mp ((hm1.regs .X23 _ rfl).trans hl23)
    · exact UInt64.toBitVec_inj.mp ((hm1.regs .X24 _ rfl).trans hl24)
    · exact UInt64.toBitVec_inj.mp ((hm1.regs .X25 _ rfl).trans hl25)
    · exact (Match.reg_eq (r := .X26) hm hm1 rfl rfl).trans (hcal .X26 (by simp))
    · exact (Match.reg_eq (r := .X27) hm hm1 rfl rfl).trans (hcal .X27 (by simp))
    · exact (Match.reg_eq (r := .X28) hm hm1 rfl rfl).trans (hcal .X28 (by simp))
    · exact (Match.reg_eq (r := .X29) hm hm1 rfl rfl).trans (hcal .X29 (by simp))
  have hpc13 : st1.pc = Host.addrOf (k + Update.b13Offset) := by
    simp only [PcOk] at hpc1
    rw [hpc1, Nat.add_assoc, show Update.b12Offset + Update.b12.length = Update.b13Offset by decide]
  refine exec_at (infix_of Update.b13_in_code (by decide) hp) upd_b13 (Env.wf_nil _) hpc13
    (match_nil _) fun st2 hm2 hpc2 => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have h30 : st2.data.regs.X30 = st1.data.regs.X30 := Match.reg_eq (r := .X30) (match_nil _) hm2 rfl rfl
    simp only [PcOk] at hpc2; rw [hpc2]; simp only [retOf, h30, hx30_1]
  · rw [hm2.dmem_eq (Env.wf_nil _) rfl, Env.ofMachine_mem0, hd1]; exact hholds
  · intro p hp'; rw [hm2.dmem_eq (Env.wf_nil _) rfl, Env.ofMachine_mem0, hd1]; exact hsame p hp'
  · refine ⟨fun r hr => ?_, (Match.sp_eq (match_nil _) hm2 rfl).trans hsp1,
      fun p hp' => by rw [hm2.dmem_eq (Env.wf_nil _) rfl, Env.ofMachine_mem0, hd1]; exact hkept p hp'⟩
    have h21 : st2.data.regs.getXReg r = st1.data.regs.getXReg r :=
      (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl rfl).1 r hr
    exact h21.trans (hcal1 r hr)

/-- Block `b2` (`.LUpdate_2`): `cmp x25, x19; mov x9, x25; b.hs .LUpdate_9`. -/
private theorem b2_step (hp : Placed Update.code k) {a : List UInt8} {m0 : MachineData}
    (hpre : UpdatePre a m0) {off' : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + Update.b2Offset))
    (hle : off' ≤ m0.regs.X2.toNat)
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 64)
    (hx19 : st.data.regs.X19 = m0.regs.X2)
    (hx20 : st.data.regs.X20 = m0.regs.X0)
    (hx21 : st.data.regs.X21 = m0.regs.X1)
    (hx23 : st.data.regs.X23.toBitVec = m0.regs.X0.toBitVec + 200#64)
    (hx24 : st.data.regs.X24.toBitVec = 136#64)
    (hx25 : st.data.regs.X25.toBitVec = BitVec.ofNat 64 off')
    (hx8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 ((a.length + off') % 136))
    (hcal : CalHigh m0 st.data)
    (hholds : HasherHolds (EthXmss.Model.Arm.bytesOf st.data.dmem m0.regs.X0.toBitVec 344)
      (a ++ (EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X1.toBitVec m0.regs.X2.toNat).take off'))
    (hslots : SavedSlots m0 st.data.dmem)
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange m0.regs.X0.toBitVec 344 p ∨ InRange (stackBelow m0 updateStack) updateStack p))
    (hkept : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => UpdPost a m0 st' ∨ LoopInv m0 a k off' st') st := by
  have hlenLt : m0.regs.X2.toNat < 2 ^ 64 := m0.regs.X2.toNat_lt
  refine exec_at (infix_of Update.b2_in_code (by decide) hp) upd_b2 (Env.wf_nil _) hpc
    (match_nil _) fun st' hm' hpc' => ?_
  have hd' : st'.data.dmem = st.data.dmem := hm'.dmem_eq (Env.wf_nil _) rfl
  have hsp' : st'.data.regs.SP.toBitVec = stackBelow m0 64 := by
    rw [Match.sp_eq (match_nil _) hm' rfl, hsp]
  have hx19' : st'.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) (match_nil _) hm' rfl rfl).trans hx19
  have hx20' : st'.data.regs.X20 = m0.regs.X0 := (Match.reg_eq (r := .X20) (match_nil _) hm' rfl rfl).trans hx20
  have hx21' : st'.data.regs.X21 = m0.regs.X1 := (Match.reg_eq (r := .X21) (match_nil _) hm' rfl rfl).trans hx21
  have hx23' : st'.data.regs.X23.toBitVec = m0.regs.X0.toBitVec + 200#64 := by
    show (st'.data.regs.getXReg .X23).toBitVec = _
    rw [Match.reg_eq (r := .X23) (match_nil _) hm' rfl rfl]; exact hx23
  have hx24' : st'.data.regs.X24.toBitVec = 136#64 := by
    show (st'.data.regs.getXReg .X24).toBitVec = _
    rw [Match.reg_eq (r := .X24) (match_nil _) hm' rfl rfl]; exact hx24
  have hx8' : st'.data.regs.X8.toBitVec = BitVec.ofNat 64 ((a.length + off') % 136) := by
    show (st'.data.regs.getXReg .X8).toBitVec = _
    rw [Match.reg_eq (r := .X8) (match_nil _) hm' rfl rfl]; exact hx8
  have hx9' : st'.data.regs.X9.toBitVec = BitVec.ofNat 64 off' := by
    have h := hm'.regs .X9 _ rfl; sym_simp at h
    show (st'.data.regs.getXReg .X9).toBitVec = _
    rw [h, Env.ofMachine_regs, Reg64s.getXReg, hx25]
  have hcal' : CalHigh m0 st'.data := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm' rfl rfl).trans (hcal _ (by simp))
  simp only [PcOk] at hpc'; sym_simp at hpc'
  simp only [Env.ofMachine_regs, Reg64s.getXReg, hx25, hx19] at hpc'
  have hult : (BitVec.ofNat 64 off').ult m0.regs.X2.toBitVec = decide (off' < m0.regs.X2.toNat) := by
    rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off' < 2 ^ 64), UInt64.toNat_toBitVec]
  rw [hult] at hpc'
  by_cases heq : off' = m0.regs.X2.toNat
  · simp only [show ¬(off' < m0.regs.X2.toNat) by omega, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    have hholds' : HasherHolds (EthXmss.Model.Arm.bytesOf st'.data.dmem m0.regs.X0.toBitVec 344)
        (a ++ EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X1.toBitVec m0.regs.X2.toNat) := by
      have ht : (EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X1.toBitVec m0.regs.X2.toNat).take off' =
          EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X1.toBitVec m0.regs.X2.toNat :=
        List.take_of_length_le (by rw [length_bytesOf]; omega)
      rw [hd', ← ht]; exact hholds
    exact Eventually.mono (epilogue_spec hp hpre (hpc'.trans (hp.label Update.label_9_at))
      hsp' hcal' hholds' (by rw [hd']; exact hslots) (fun p hp' => by rw [hd']; exact hsame p hp')
      (fun p hp' => by rw [hd']; exact hkept p hp')) fun _ => Or.inl
  · simp only [show off' < m0.regs.X2.toNat by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpc3 : st'.pc = Host.addrOf (k + Update.b3Offset) := by
      rw [hpc', Nat.add_assoc, show Update.b2Offset + Update.b2.length = Update.b3Offset by decide]
    exact .done _ (Or.inr ⟨hpc3, by omega, hsp', hx19', hx20', hx21', hx23', hx24', hx9', hx8',
      hcal', by rw [hd']; exact hholds, by rw [hd']; exact hslots,
      fun p hp' => by rw [hd']; exact hsame p hp', fun p hp' => by rw [hd']; exact hkept p hp'⟩)

/-- Helper: the 17-iteration 8-byte XOR loop `.LUpdate_7` (`b9`), XORing `[h+200..h+336)` into `[h..h+136)`. -/
private structure XorInv [Host] (h : BitVec 64) (d0 : DataMem) (k q : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Update.b9Offset)
  lt : q < 17
  x20 : st.data.regs.X20.toBitVec = h
  x8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * q)
  sp : st.data.regs.SP = st.data.regs.SP
  xored : ∀ j < 8 * q,
    st.data.dmem.get? (h + BitVec.ofNat 64 j) =
      some ((d0.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^ (d0.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)
  same : SameOutside d0 st.data.dmem (InRange h (8 * q))
  kept : Kept d0 st.data.dmem

/-- Run the 17-iteration XOR loop `b9` from `q = 0` to `q = 17` (exiting to `b10`). -/
private theorem xor_loop_spec (hp : Placed Update.code k) {h : BitVec 64} {st0 : MachineState}
    (hpc0 : st0.pc = Host.addrOf (k + Update.b9Offset))
    (hmap : Mapped st0.data.dmem h 344) (hnw : NoWrap h 344)
    (hx20 : st0.data.regs.X20.toBitVec = h) (hx8 : st0.data.regs.X8.toBitVec = 0#64) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + Update.b10Offset) ∧
        (∀ r, calleeSaved r = true → st.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
        st.data.regs.SP = st0.data.regs.SP ∧
        (∀ j < 136, st.data.dmem.get? (h + BitVec.ofNat 64 j) =
          some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
                (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
        SameOutside st0.data.dmem st.data.dmem (InRange h 136) ∧
        Kept st0.data.dmem st.data.dmem) st0 := by
  let Inv (q : Nat) (st : MachineState) : Prop :=
    st.pc = Host.addrOf (k + Update.b9Offset) ∧ q < 17 ∧
    st.data.regs.X20.toBitVec = h ∧ st.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * q) ∧
    (∀ r, calleeSaved r = true → st.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
    st.data.regs.SP = st0.data.regs.SP ∧
    (∀ j < 8 * q, st.data.dmem.get? (h + BitVec.ofNat 64 j) =
      some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
            (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
    SameOutside st0.data.dmem st.data.dmem (InRange h (8 * q)) ∧
    Kept st0.data.dmem st.data.dmem
  have step : ∀ q st, Inv q st →
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + Update.b10Offset) ∧
          (∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
          st'.data.regs.SP = st0.data.regs.SP ∧
          (∀ j < 136, st'.data.dmem.get? (h + BitVec.ofNat 64 j) =
            some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
                  (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
          SameOutside st0.data.dmem st'.data.dmem (InRange h 136) ∧
          Kept st0.data.dmem st'.data.dmem) ∨ Inv (q + 1) st') st := by
    intro q st ⟨hpc, hlt, hx20s, hx8s, hcal, hsp, hxored, hsame, hkept⟩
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
    have hm : Match env sB9 st.data := match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl trivial trivial trivial
      ⟨by sym_simp; simp [Env.ofMachine_regs, Reg64s.getXReg, hx20s, hx8s, p0],
       by sym_simp; simp [Env.ofMachine_regs, Reg64s.getXReg, hx20s, hx8s, p1, BitVec.add_assoc,
            BitVec.add_comm (BitVec.ofNat 64 (8 * q)), ← BitVec.ofNat_add], trivial⟩
    refine exec_at (infix_of Update.b9_in_code (by decide) hp) upd_b9 hwf hpc hm
      fun st' hm' hpc' => ?_
    have hsav := Match.saved hm hm' hwf rfl rfl
    have hcal' : ∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st0.data.regs.getXReg r :=
      fun r hr => (hsav.1 r hr).trans (hcal r hr)
    have hsp' : st'.data.regs.SP = st0.data.regs.SP := hsav.2.1.trans hsp
    have hx20' : st'.data.regs.X20.toBitVec = h := by
      rw [show st'.data.regs.X20 = st.data.regs.X20 from hsav.1 .X20 (by decide), hx20s]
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
      exact .done _ (.inl ⟨by rw [hpc', Nat.add_assoc, show Update.b9Offset + Update.b9.length = Update.b10Offset by decide],
        hcal', hsp', hxored', hsame', hkept'⟩)
    · simp only [h17, decide_false, Bool.not_false, ↓reduceIte] at hpc'
      exact .done _ (.inr ⟨hpc'.trans (hp.label Update.label_7_at), by omega,
        hx20', hx8', hcal', hsp', hxored', hsame', hkept'⟩)
  exact Sym.loop (fun μ st => ∃ q, μ = 17 - q ∧ Inv q st)
    (fun _ _ ⟨q, _, hI⟩ => Eventually.mono (step q _ hI) fun st' h =>
      h.imp_right fun h' => ⟨17 - (q + 1), by have := hI.2.1; omega, q + 1, rfl, h'⟩)
    ⟨0, rfl, ⟨hpc0, by decide, hx20, hx8, fun _ _ => rfl, rfl, fun _ hj => absurd hj (by omega),
      (fun _ _ => rfl), fun _ h => h⟩⟩

/-- One full iteration of AArch64 `Hasher::update`'s loop starting at `b3` (`.LUpdate_3`). -/
private theorem loop_step (hp : Placed Update.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) XmssKeccakFPre XmssKeccakFPost)
    {a : List UInt8} {m0 : MachineData} (hpre : UpdatePre a m0)
    {off : Nat} {st : MachineState} (hI : LoopInv m0 a k off st) :
    Eventually (step1 Host.exe)
      (fun st' => UpdPost a m0 st' ∨ ∃ off', off < off' ∧ off' ≤ m0.regs.X2.toNat ∧
        LoopInv m0 a k off' st') st := by
  obtain ⟨hlenPos, hstk, ⟨hrcB, hrcNw, hrcAp⟩, hmapH, hnwH, hapH, hapRcH, -,
          hmapD, hnwD, hapD, hapHD⟩ := id hpre
  set h := m0.regs.X0.toBitVec
  set data := m0.regs.X1.toBitVec
  set len := m0.regs.X2.toNat
  set sb := stackBelow m0 updateStack
  set frm := stackBelow m0 64
  set D := EthXmss.Model.Arm.bytesOf m0.dmem data len
  set pos := (a.length + off) % 136
  set take := min (136 - pos) (len - off)
  have hlt := hI.lt
  have hlenLt : len < 2 ^ 64 := m0.regs.X2.toNat_lt
  have hposLt : pos < 136 := Nat.mod_lt _ (by decide)
  have htakePos : 0 < take := by omega
  have htakeLe1 : pos + take ≤ 136 := by omega
  have htakeLe2 : off + take ≤ len := by omega
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp256 : 256 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 256 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 256) (by simpa [UInt64.toNat_toBitVec] using hsp256)
    simpa [sb, stackBelow, updateStack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 64 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 64) (by
      have : 64 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hsbNw256 : NoWrap sb 256 := by unfold NoWrap; omega
  have hsbNw192 : NoWrap sb 192 := by unfold NoWrap; omega
  have hDlen : D.length = len := length_bytesOf ..
  have liftSlots : ∀ {d1 d2 : DataMem}, SavedSlots m0 d1 →
      SameOutside d1 d2 (LoopChg m0) → SavedSlots m0 d2 := fun {d1 d2} hs hchg => by
    have lift1 : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 64 →
        WordAt d1 (frm + BitVec.ofNat 64 o) v → WordAt d2 (frm + BitVec.ofNat 64 o) v := by
      intro o v ho hw j hj
      simp only [List.length_map, List.length_range] at hj
      rw [addr_add, hchg _ (fun hc => by
        rcases hc with hc1 | hc2
        · unfold NoWrap at hnwH; unfold Apart at hapH
          change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 256 ≤ h.toNat at hapH
          rw [inRange_iff hnwH, add_toNat (by omega), hfrmN] at hc1; omega
        · rw [inRange_iff hsbNw192, add_toNat (by omega), hfrmN, hsbN] at hc2; omega),
        ← addr_add]
      exact hw j (by simp [hj])
    exact ⟨lift1 (by decide) hs.1, lift1 (by decide) hs.2.1, lift1 (by decide) hs.2.2.1,
      lift1 (by decide) hs.2.2.2.1, lift1 (by decide) hs.2.2.2.2.1, lift1 (by decide) hs.2.2.2.2.2.1,
      lift1 (by decide) hs.2.2.2.2.2.2.1, lift1 (by decide) hs.2.2.2.2.2.2.2⟩
  -- Step 1: b3 (compute x22 = take, x25 = off + take, branch tbz to b6)
  refine exec_at (infix_of Update.b3_in_code (by decide) hp) upd_b3 (Env.wf_nil _) hI.pc
    (match_nil _) fun st3 hm3 hpc3 => ?_
  have hd3 : st3.data.dmem = st.data.dmem := hm3.dmem_eq (Env.wf_nil _) rfl
  have hsp3 : st3.data.regs.SP.toBitVec = frm := by rw [Match.sp_eq (match_nil _) hm3 rfl, hI.sp]
  have hx19_3 : st3.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) (match_nil _) hm3 rfl rfl).trans hI.x19
  have hx20_3 : st3.data.regs.X20 = m0.regs.X0 := (Match.reg_eq (r := .X20) (match_nil _) hm3 rfl rfl).trans hI.x20
  have hx21_3 : st3.data.regs.X21 = m0.regs.X1 := (Match.reg_eq (r := .X21) (match_nil _) hm3 rfl rfl).trans hI.x21
  have hx23_3 : st3.data.regs.X23.toBitVec = h + 200#64 := by
    show (st3.data.regs.getXReg .X23).toBitVec = _
    rw [Match.reg_eq (r := .X23) (match_nil _) hm3 rfl rfl]; exact hI.x23
  have hx24_3 : st3.data.regs.X24.toBitVec = 136#64 := by
    show (st3.data.regs.getXReg .X24).toBitVec = _
    rw [Match.reg_eq (r := .X24) (match_nil _) hm3 rfl rfl]; exact hI.x24
  have hx8_3 : st3.data.regs.X8.toBitVec = BitVec.ofNat 64 pos := by
    show (st3.data.regs.getXReg .X8).toBitVec = _
    rw [Match.reg_eq (r := .X8) (match_nil _) hm3 rfl rfl]; exact hI.x8
  have hx9_3 : st3.data.regs.X9.toBitVec = BitVec.ofNat 64 off := by
    show (st3.data.regs.getXReg .X9).toBitVec = _
    rw [Match.reg_eq (r := .X9) (match_nil _) hm3 rfl rfl]; exact hI.x9
  have hcal3 : CalHigh m0 st3.data := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm3 rfl rfl).trans (hI.calHigh _ (by simp))
  have hsubA : (136#64 - BitVec.ofNat 64 pos).toNat = 136 - pos := sub_toNat (by simp; omega)
  have hsubB : (m0.regs.X2.toBitVec - BitVec.ofNat 64 off).toNat = len - off :=
    sub_toNat (by simp [UInt64.toNat_toBitVec]; omega)
  have hcselVal : (if (136#64 - BitVec.ofNat 64 pos).ult (m0.regs.X2.toBitVec - BitVec.ofNat 64 off) = true
      then 136#64 - BitVec.ofNat 64 pos else m0.regs.X2.toBitVec - BitVec.ofNat 64 off) =
      BitVec.ofNat 64 take := by
    rw [BitVec.ult, hsubA, hsubB]
    by_cases hc : 136 - pos < len - off
    · simp only [decide_eq_true hc, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; rw [hsubA, BitVec.toNat_ofNat]; omega
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; rw [hsubB, BitVec.toNat_ofNat]; omega
  have hx22_3 : st3.data.regs.X22.toBitVec = BitVec.ofNat 64 take := by
    have h' := hm3.regs .X22 _ rfl; sym_simp at h'
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hI.x24, hI.x8, hI.x19, hI.x9] at h'
    exact h'.trans hcselVal
  have hx25_3 : st3.data.regs.X25.toBitVec = BitVec.ofNat 64 (off + take) := by
    have h' := hm3.regs .X25 _ rfl; sym_simp at h'
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hI.x24, hI.x8, hI.x19, hI.x9] at h'
    exact h'.trans (by rw [hcselVal, BitVec.add_comm, ← BitVec.ofNat_add])
  have hpc6 : st3.pc = Host.addrOf (k + Update.b6Offset) := by
    simp only [PcOk] at hpc3; sym_simp at hpc3
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hI.x24, hI.x8, hI.x19, hI.x9] at hpc3
    rw [show (a.length + off) % 136 = pos from rfl, hcselVal] at hpc3
    have hleLen : ((BitVec.ofNat 64 take + BitVec.ofNat 64 off).ult m0.regs.X2.toBitVec ||
        (BitVec.ofNat 64 take + BitVec.ofNat 64 off == m0.regs.X2.toBitVec)) = true := by
      rw [BitVec.add_comm, ← BitVec.ofNat_add]
      by_cases he : off + take = len
      · have hev : BitVec.ofNat 64 (off + take) = m0.regs.X2.toBitVec :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), UInt64.toNat_toBitVec]; exact he)
        simp [hev]
      · have hlt2 : (BitVec.ofNat 64 (off + take)).ult m0.regs.X2.toBitVec = true := by
          rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), UInt64.toNat_toBitVec]
          exact decide_eq_true (by omega)
        simp [hlt2]
    rw [hleLen] at hpc3
    have hnoC : (BitVec.unsigned (BitVec.ofNat 64 take + BitVec.ofNat 64 off) !=
        (BitVec.ofNat 64 take).unsigned + (BitVec.ofNat 64 off).unsigned) = false := by
      rw [← BitVec.ofNat_add]
      simp only [BitVec.unsigned, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : take < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : take + off < 2 ^ 64), Int.natCast_add, bne_self_eq_false]
    simp only [hnoC, ↓reduceIte] at hpc3
    exact hpc3.trans (hp.label Update.label_5_at)
  -- Step 2: b6 (set up args & bl memcpy)
  refine exec_at (infix_of Update.b6_in_code (by decide) hp) upd_b6 (Env.wf_nil _) hpc6
    (match_nil _) fun st6 hm6 hpc6' => ?_
  have hd6 : st6.data.dmem = st.data.dmem := (hm6.dmem_eq (Env.wf_nil _) rfl).trans hd3
  have hsp6 : st6.data.regs.SP.toBitVec = frm := by rw [Match.sp_eq (match_nil _) hm6 rfl, hsp3]
  have hx19_6 : st6.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) (match_nil _) hm6 rfl rfl).trans hx19_3
  have hx20_6 : st6.data.regs.X20 = m0.regs.X0 := (Match.reg_eq (r := .X20) (match_nil _) hm6 rfl rfl).trans hx20_3
  have hx21_6 : st6.data.regs.X21 = m0.regs.X1 := (Match.reg_eq (r := .X21) (match_nil _) hm6 rfl rfl).trans hx21_3
  have hx22_6 : st6.data.regs.X22.toBitVec = BitVec.ofNat 64 take := by
    show (st6.data.regs.getXReg .X22).toBitVec = _
    rw [Match.reg_eq (r := .X22) (match_nil _) hm6 rfl rfl]; exact hx22_3
  have hx23_6 : st6.data.regs.X23.toBitVec = h + 200#64 := by
    show (st6.data.regs.getXReg .X23).toBitVec = _
    rw [Match.reg_eq (r := .X23) (match_nil _) hm6 rfl rfl]; exact hx23_3
  have hx24_6 : st6.data.regs.X24.toBitVec = 136#64 := by
    show (st6.data.regs.getXReg .X24).toBitVec = _
    rw [Match.reg_eq (r := .X24) (match_nil _) hm6 rfl rfl]; exact hx24_3
  have hx25_6 : st6.data.regs.X25.toBitVec = BitVec.ofNat 64 (off + take) := by
    show (st6.data.regs.getXReg .X25).toBitVec = _
    rw [Match.reg_eq (r := .X25) (match_nil _) hm6 rfl rfl]; exact hx25_3
  have hcal6 : CalHigh m0 st6.data := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm6 rfl rfl).trans (hcal3 _ (by simp))
  have hx0_6 : st6.data.regs.X0.toBitVec = h + BitVec.ofNat 64 (200 + pos) := by
    have h' := hm6.regs .X0 _ rfl; sym_simp at h'
    show (st6.data.regs.getXReg .X0).toBitVec = _
    rw [h']; simp only [Env.ofMachine_regs, Reg64s.getXReg, hx23_3, hx8_3, BitVec.add_assoc]
    rw [show (200#64 : BitVec 64) + BitVec.ofNat 64 pos = BitVec.ofNat 64 (200 + pos) from (BitVec.ofNat_add 200 pos).symm]
  have hx1_6 : st6.data.regs.X1.toBitVec = data + BitVec.ofNat 64 off := by
    have h' := hm6.regs .X1 _ rfl; sym_simp at h'
    show (st6.data.regs.getXReg .X1).toBitVec = _
    rw [h']; simp only [Env.ofMachine_regs, Reg64s.getXReg, hx21_3, hx9_3]; rfl
  have hx2_6 : st6.data.regs.X2.toBitVec = BitVec.ofNat 64 take := by
    have h' := hm6.regs .X2 _ rfl; sym_simp at h'
    show (st6.data.regs.getXReg .X2).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx22_3]
  have hx2_6N : st6.data.regs.X2.toNat = take := by
    show st6.data.regs.X2.toBitVec.toNat = take; rw [hx2_6, BitVec.toNat_ofNat]; omega
  -- Call memcpy(h + 200 + pos, data + off, take)
  have hmcPre : MemcpyPre st6.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st6.data.dmem st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat
      rw [hx0_6, hx2_6N, hd6]; intro j hj; rw [addr_add]; exact hI.kept _ (hmapH _ (by omega))
    · show Mapped st6.data.dmem st6.data.regs.X1.toBitVec st6.data.regs.X2.toNat
      rw [hx1_6, hx2_6N, hd6]; intro j hj; rw [addr_add]; exact hI.kept _ (hmapD _ (by omega))
    · show NoWrap st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat
      rw [hx0_6, hx2_6N]; unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega
    · show NoWrap st6.data.regs.X1.toBitVec st6.data.regs.X2.toNat
      rw [hx1_6, hx2_6N]; unfold NoWrap at hnwD ⊢; rw [add_toNat (by omega)]; omega
    · show Apart st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat
          st6.data.regs.X1.toBitVec st6.data.regs.X2.toNat
      rw [hx0_6, hx1_6, hx2_6N]; unfold Apart at hapHD ⊢; unfold NoWrap at hnwH hnwD
      rw [add_toNat (by omega), add_toNat (by omega)]; omega
  refine call_then hpc6' hmemcpy hmcPre fun st7 hpc7 hmcPost => ?_
  obtain ⟨-, hcop7, hsame7_6, hsav7⟩ := hmcPost
  rw [hx0_6, hx1_6, hx2_6N] at hcop7
  rw [hx0_6, hx2_6N] at hsame7_6
  have hpc7' : st7.pc = Host.addrOf (k + Update.b7Offset) := by
    rw [hpc7, Nat.add_assoc, show Update.b6Offset + Update.b6.length = Update.b7Offset by decide]
  have hsp7 : st7.data.regs.SP.toBitVec = frm := by rw [hsav7.2.1, hsp6]
  have hx19_7 : st7.data.regs.X19 = m0.regs.X2 := (hsav7.1 .X19 (by decide)).trans hx19_6
  have hx20_7 : st7.data.regs.X20 = m0.regs.X0 := (hsav7.1 .X20 (by decide)).trans hx20_6
  have hx21_7 : st7.data.regs.X21 = m0.regs.X1 := (hsav7.1 .X21 (by decide)).trans hx21_6
  have hx22_7 : st7.data.regs.X22.toBitVec = BitVec.ofNat 64 take := by
    rw [show st7.data.regs.X22 = st6.data.regs.X22 from hsav7.1 .X22 (by decide), hx22_6]
  have hx23_7 : st7.data.regs.X23.toBitVec = h + 200#64 := by
    rw [show st7.data.regs.X23 = st6.data.regs.X23 from hsav7.1 .X23 (by decide), hx23_6]
  have hx24_7 : st7.data.regs.X24.toBitVec = 136#64 := by
    rw [show st7.data.regs.X24 = st6.data.regs.X24 from hsav7.1 .X24 (by decide), hx24_6]
  have hx25_7 : st7.data.regs.X25.toBitVec = BitVec.ofNat 64 (off + take) := by
    rw [show st7.data.regs.X25 = st6.data.regs.X25 from hsav7.1 .X25 (by decide), hx25_6]
  have hcal7 : CalHigh m0 st7.data := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (hsav7.1 _ (by decide)).trans (hcal6 _ (by simp))
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hsav7.2.2 p (by rw [hd6]; exact hI.kept p hp')
  have hsame7_st : SameOutside st.data.dmem st7.data.dmem (LoopChg m0) := fun p hp' => by
    rw [hsame7_6 p (fun h1 => hp' (.inl (by
      unfold NoWrap at hnwH
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
      rw [inRange_iff hnwH]; omega))), hd6]
  -- Step 3: b7 (pos' = pos + take, store to [h + 336], branch if pos' < 136)
  have hpos7W : WordAt st7.data.dmem (h + 336#64) (BitVec.ofNat 64 pos) := by
    have hposSt : WordAt st.data.dmem (h + 336#64) (BitVec.ofNat 64 pos) := by
      have hh := wordAt_of_holds (fun j hj => hI.kept _ (hmapH j hj)) hI.holds
      rw [List.length_append, List.length_take, length_bytesOf, Nat.min_eq_left (by omega : off ≤ len)] at hh
      exact hh
    intro j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame7_6 _ (by
      unfold NoWrap at hnwH
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
      hd6, ← addr_add]
    exact hposSt j (by simp [hj])
  let env7 := Env.ofMachine st7.data [(h, 344)]
  have hwf7 : env7.WF := Env.wf_of ⟨⟨fun j hj => hke7 _ (hmapH j hj), hnwH⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm7 : Match env7 sB7 st7.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨show st7.data.regs.X20.toBitVec = h + 0#64 by rw [hx20_7, BitVec.add_zero], trivial⟩
      trivial trivial trivial
  have hposLoad7 : env7.load 0 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 0) hpos7W
  refine exec_at (infix_of Update.b7_in_code (by decide) hp) upd_b7 hwf7 hpc7' hm7
    fun st7' hm7' hpc7'' => ?_
  have hb7_0 : env7.regions[0]? = some (h, 344) := rfl
  have hsame7'_7 : SameOutside st7.data.dmem st7'.data.dmem (InRange (h + 336#64) 8) := fun p hp' =>
    hm7'.get?_mem0 hwf7 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      simp only [env7, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
      dsimp only at h1 h2; apply hp'
      unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsame7'_st : SameOutside st.data.dmem st7'.data.dmem (LoopChg m0) := fun p hp' => by
    rw [hsame7'_7 p (fun h1 => hp' (.inl (by
      unfold NoWrap at hnwH
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
      rw [inRange_iff hnwH]; omega))), hsame7_st p hp']
  have hsame7' : SameOutside m0.dmem st7'.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) := fun p hp' => by
    rw [hsame7'_st p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
      rw [inRange_iff hsbNw192] at hb; rw [inRange_iff hsbNw256]; omega)))), hI.same p hp']
  have hke7' : Kept m0.dmem st7'.data.dmem := fun p hp' => hm7'.kept hwf7 p (hke7 p hp')
  have hsp7' : st7'.data.regs.SP.toBitVec = frm := by rw [Match.sp_eq hm7 hm7' rfl, hsp7]
  have hx19_7' : st7'.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) hm7 hm7' rfl rfl).trans hx19_7
  have hx20_7' : st7'.data.regs.X20 = m0.regs.X0 := (Match.reg_eq (r := .X20) hm7 hm7' rfl rfl).trans hx20_7
  have hx21_7' : st7'.data.regs.X21 = m0.regs.X1 := (Match.reg_eq (r := .X21) hm7 hm7' rfl rfl).trans hx21_7
  have hx23_7' : st7'.data.regs.X23.toBitVec = h + 200#64 := by
    show (st7'.data.regs.getXReg .X23).toBitVec = _
    rw [Match.reg_eq (r := .X23) hm7 hm7' rfl rfl]; exact hx23_7
  have hx24_7' : st7'.data.regs.X24.toBitVec = 136#64 := by
    show (st7'.data.regs.getXReg .X24).toBitVec = _
    rw [Match.reg_eq (r := .X24) hm7 hm7' rfl rfl]; exact hx24_7
  have hx25_7' : st7'.data.regs.X25.toBitVec = BitVec.ofNat 64 (off + take) := by
    show (st7'.data.regs.getXReg .X25).toBitVec = _
    rw [Match.reg_eq (r := .X25) hm7 hm7' rfl rfl]; exact hx25_7
  have hcal7' : CalHigh m0 st7'.data := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm7 hm7' rfl rfl).trans (hcal7 _ (by simp))
  have hsum7 : env7.load 0 336 8 + st7.data.regs.X22.toBitVec = BitVec.ofNat 64 (pos + take) := by
    rw [hposLoad7, hx22_7, ← BitVec.ofNat_add]
  have hx8_7' : st7'.data.regs.X8.toBitVec = BitVec.ofNat 64 (pos + take) := by
    have h' := hm7'.regs .X8 _ rfl; sym_simp at h'
    show (st7'.data.regs.getXReg .X8).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg]; exact hsum7
  have hpos7'W : WordAt st7'.data.dmem (h + 336#64) (BitVec.ofNat 64 (pos + take)) := by
    have hw := wordAt_write hm7' hb7_0 (o := 336) (by decide) rfl
    refine wordAt_of_eq hw ?_
    sym_simp; rw [Env.ofMachine_regs, Reg64s.getXReg]; exact hsum7
  -- Characterize the 344 bytes of `h` in `st7'`!
  set H := EthXmss.Model.Arm.bytesOf st.data.dmem h 344
  set Hmid := writeAt (writeAt H (200 + pos) ((D.drop off).take take)) 336
    (EthXmss.Protocol.KeccakHash.wordBytes (pos + take).toUInt64)
  have hbufLenH : bufLen H = pos := by
    rw [bufLen_of_holds hI.holds, List.length_append, List.length_take, hDlen,
      Nat.min_eq_left (by omega : off ≤ len)]
  have hL1 : (writeAt H (200 + pos) ((D.drop off).take take)).length = 344 :=
    (length_writeAt (by simp [H, length_bytesOf, hDlen]; omega)).trans (length_bytesOf _ _ _)
  have hHmidLen : Hmid.length = 344 :=
    (length_writeAt (by rw [hL1]; simp [EthXmss.Protocol.KeccakHash.wordBytes])).trans hL1
  have hHmidEq : EthXmss.Model.Arm.bytesOf st7'.data.dmem h 344 = Hmid := by
    apply ext_getD (by rw [length_bytesOf, hHmidLen])
    intro j hj
    rw [length_bytesOf] at hj
    rw [getD_bytesOf _ _ hj]
    dsimp only [Hmid]
    rw [getD_writeAt _ _ 336 j (by rw [hL1]; simp [EthXmss.Protocol.KeccakHash.wordBytes])]
    by_cases h336 : 336 ≤ j ∧ j < 336 + 8
    · rw [if_pos_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
      have hwb := wordAt_of_bytesAt_wordBytes (by omega) hpos7'W (j - 336) (by omega)
      rw [addr_add, show 336 + (j - 336) = j by omega] at hwb
      rw [hwb, Option.getD_some]
    · rw [if_neg_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
      rw [hsame7'_7 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
        add_toNat (by omega), add_toNat (by omega)]; omega)]
      rw [getD_writeAt H ((D.drop off).take take) (200 + pos) j (by simp [H, length_bytesOf, hDlen]; omega)]
      have htakeLen : ((D.drop off).take take).length = take := by simp [hDlen]; omega
      by_cases hcp : 200 + pos ≤ j ∧ j < 200 + pos + take
      · rw [if_pos_eq (by omega)]
        have hc := hcop7 (j - (200 + pos)) (by rw [length_bytesOf]; omega)
        rw [addr_add, show 200 + pos + (j - (200 + pos)) = j by omega] at hc
        rw [hc, Option.getD_some]
        simp only [EthXmss.Model.Arm.bytesOf, List.getElem_map, List.getElem_range]
        rw [addr_add, hd6, hI.same _ (by
          rintro (h1 | h2)
          · unfold NoWrap at hnwH hnwD; unfold Apart at hapHD
            rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
          · unfold NoWrap at hnwD; unfold Apart at hapD
            change data.toNat + len ≤ sb.toNat ∨ sb.toNat + 256 ≤ data.toNat at hapD
            rw [inRange_iff hsbNw256, add_toNat (by omega)] at h2; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          show D = EthXmss.Model.Arm.bytesOf m0.dmem data len from rfl,
          ← List.getD_eq_getElem?_getD, getD_bytesOf m0.dmem data (by omega)]
      · rw [if_neg_eq (by omega)]
        rw [hsame7_6 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)]; omega),
          hd6, getD_bytesOf st.data.dmem h hj]
  have hholdsStep : HasherHolds (updateStep H (D.drop off)).1 (a ++ D.take (off + take)) := by
    obtain ⟨k', hk0, hkl, hrest, hh'⟩ := holds_updateStep (data := D.drop off) hI.holds
      (by rw [ne_eq, List.drop_eq_nil_iff, hDlen]; omega)
    have hk' : k' = take := by
      have h2 : (updateStep H (D.drop off)).2 =
          (D.drop off).drop (min (136 - bufLen H) (D.drop off).length) := by
        simp only [updateStep]; split <;> rfl
      rw [hrest] at h2
      have := congrArg List.length h2
      simp only [List.length_drop, hbufLenH, hDlen] at this hkl; omega
    rw [List.append_assoc, ← List.take_add, hk'] at hh'
    exact hh'
  -- Evaluate b7 branch: pos + take < 136
  simp only [PcOk] at hpc7''; sym_simp at hpc7''
  simp only [env7, Env.ofMachine_regs, Reg64s.getXReg, hsum7] at hpc7''
  have hult7 : (BitVec.ofNat 64 (pos + take)).ult 136#64 = decide (pos + take < 136) := by
    rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos + take < 2 ^ 64)]; rfl
  rw [hult7] at hpc7''
  by_cases hlt136 : pos + take < 136
  · simp only [decide_eq_true hlt136, ↓reduceIte] at hpc7''
    have hupdEq : (updateStep H (D.drop off)).1 = Hmid := by
      dsimp only [updateStep, Hmid, take]
      rw [hbufLenH, List.length_drop, hDlen, if_neg_eq (by omega)]
    have hholds7' : HasherHolds (EthXmss.Model.Arm.bytesOf st7'.data.dmem h 344) (a ++ D.take (off + take)) := by
      rw [hHmidEq, ← hupdEq]; exact hholdsStep
    have hmod7' : (a.length + (off + take)) % 136 = pos + take := by
      have : (a.length + (off + take)) % 136 = ((a.length + off) % 136 + take) % 136 := by omega
      rw [this, Nat.mod_eq_of_lt hlt136]
    rw [← hmod7'] at hx8_7'
    exact Eventually.mono (b2_step hp hpre (hpc7''.trans (hp.label Update.label_2_at)) htakeLe2
      hsp7' hx19_7' hx20_7' hx21_7' hx23_7' hx24_7' hx25_7' hx8_7' hcal7' hholds7'
      (liftSlots hI.slots hsame7'_st) hsame7' hke7')
      fun _ h => h.imp_right fun hI' => ⟨off + take, by omega, htakeLe2, hI'⟩
  · -- Buffer is full: b8 → b9 (XOR loop) → b10 (keccak_f) → b11 (pos = 0, b .LUpdate_2)
    have hfull : pos + take = 136 := by omega
    simp only [decide_eq_false hlt136, Bool.false_eq_true, ↓reduceIte] at hpc7''
    have hpc8 : st7'.pc = Host.addrOf (k + Update.b8Offset) := by
      rw [hpc7'', Nat.add_assoc, show Update.b7Offset + Update.b7.length = Update.b8Offset by decide]
    -- Step 4: b8 (mov x8, xzr)
    refine exec_at (infix_of Update.b8_in_code (by decide) hp) upd_b8 (Env.wf_nil _) hpc8
      (match_nil _) fun st8 hm8 hpc8' => ?_
    have hd8 : st8.data.dmem = st7'.data.dmem := hm8.dmem_eq (Env.wf_nil _) rfl
    have hpc9 : st8.pc = Host.addrOf (k + Update.b9Offset) := by
      simp only [PcOk] at hpc8'
      rw [hpc8', Nat.add_assoc, show Update.b8Offset + Update.b8.length = Update.b9Offset by decide]
    have hx8_8 : st8.data.regs.X8.toBitVec = 0#64 := by
      have h' := hm8.regs .X8 _ rfl; sym_simp at h'; exact h'
    have hsav8 := Match.saved (match_nil _) hm8 (Env.wf_nil _) rfl rfl
    -- Step 5: b9 (17-iteration XOR loop)
    refine Eventually.bind (xor_loop_spec hp hpc9 (by rw [hd8]; exact fun j hj => hke7' _ (hmapH j hj))
      hnwH (by rw [show st8.data.regs.X20 = st7'.data.regs.X20 from hsav8.1 .X20 (by decide), hx20_7']) hx8_8)
      fun st10 ⟨hpc10, hcal10_8, hsp10_8, hxored10, hsame10_8, hkept10_8⟩ => ?_
    rw [hd8] at hxored10 hsame10_8 hkept10_8
    have hcal10_7' : ∀ r, calleeSaved r = true → st10.data.regs.getXReg r = st7'.data.regs.getXReg r :=
      fun r hr => (hcal10_8 r hr).trans (hsav8.1 r hr)
    have hsp10 : st10.data.regs.SP.toBitVec = frm := by rw [hsp10_8, hsav8.2.1, hsp7']
    have hx19_10 : st10.data.regs.X19 = m0.regs.X2 := (hcal10_7' .X19 (by decide)).trans hx19_7'
    have hx20_10 : st10.data.regs.X20 = m0.regs.X0 := (hcal10_7' .X20 (by decide)).trans hx20_7'
    have hx21_10 : st10.data.regs.X21 = m0.regs.X1 := (hcal10_7' .X21 (by decide)).trans hx21_7'
    have hx23_10 : st10.data.regs.X23.toBitVec = h + 200#64 := by
      rw [show st10.data.regs.X23 = st7'.data.regs.X23 from hcal10_7' .X23 (by decide), hx23_7']
    have hx24_10 : st10.data.regs.X24.toBitVec = 136#64 := by
      rw [show st10.data.regs.X24 = st7'.data.regs.X24 from hcal10_7' .X24 (by decide), hx24_7']
    have hx25_10 : st10.data.regs.X25.toBitVec = BitVec.ofNat 64 (off + take) := by
      rw [show st10.data.regs.X25 = st7'.data.regs.X25 from hcal10_7' .X25 (by decide), hx25_7']
    have hcal10 : CalHigh m0 st10.data := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact (hcal10_7' _ (by decide)).trans (hcal7' _ (by simp))
    have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hkept10_8 p (hke7' p hp')
    have hsame10_st : SameOutside st.data.dmem st10.data.dmem (LoopChg m0) := fun p hp' => by
      rw [hsame10_8 p (fun h1 => hp' (.inl (by
        unfold NoWrap at hnwH
        rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))), hsame7'_st p hp']
    have hsame10 : SameOutside m0.dmem st10.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) := fun p hp' => by
      rw [hsame10_st p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
        rw [inRange_iff hsbNw192] at hb; rw [inRange_iff hsbNw256]; omega)))), hI.same p hp']
    have hxor200 : EthXmss.Model.Arm.bytesOf st10.data.dmem h 200 =
        xorBlock (Hmid.take 200) ((Hmid.drop 200).take 136) := by
      apply ext_getD (by simp [length_bytesOf, xorBlock, length_stateBytes])
      intro j hj
      rw [length_bytesOf] at hj
      rw [getD_bytesOf _ _ hj, getD_xorBlock _ _ hj]
      have hstGet : (Hmid.take 200).getD j 0 = (st7'.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 := by
        rw [← hHmidEq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
          ← List.getD_eq_getElem?_getD, getD_bytesOf _ _ (by omega)]
      by_cases h136 : j < 136
      · rw [if_pos_eq h136, hstGet]
        have hblkGet : ((Hmid.drop 200).take 136).getD j 0 =
            (st7'.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0 := by
          rw [← hHmidEq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h136,
            List.getElem?_drop, ← List.getD_eq_getElem?_getD, getD_bytesOf _ _ (by omega)]
        rw [hblkGet, hxored10 j h136, Option.getD_some]
      · rw [if_neg_eq h136, hstGet]
        rw [hsame10_8 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    -- Step 6: b10 (mov x0, x20; bl keccak_f)
    refine exec_at (infix_of Update.b10_in_code (by decide) hp) upd_b10 (Env.wf_nil _) hpc10
      (match_nil _) fun st10b hm10b hpc10b => ?_
    have hd10b : st10b.data.dmem = st10.data.dmem := hm10b.dmem_eq (Env.wf_nil _) rfl
    have hsav10b := Match.saved (match_nil _) hm10b (Env.wf_nil _) rfl rfl
    have hsp10b : st10b.data.regs.SP.toBitVec = frm := by rw [hsav10b.2.1, hsp10]
    have hx0_10b : st10b.data.regs.X0.toBitVec = h := by
      have h' := hm10b.regs .X0 _ rfl; sym_simp at h'
      show (st10b.data.regs.getXReg .X0).toBitVec = _
      rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx20_10]
    have hsbKf : stackBelow st10b.data xmssKeccakFStack = sb := by
      unfold stackBelow; rw [hsp10b]; change (m0.regs.SP.toBitVec - 64#64) - 192#64 = m0.regs.SP.toBitVec - 256#64
      rw [BitVec.sub_sub]; rfl
    have hkfPre : XmssKeccakFPre st10b.data := by
      refine ⟨⟨by show st10b.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp10b]; omega,
        by show 192 ≤ st10b.data.regs.SP.toBitVec.toNat; rw [hsp10b]; omega, fun j hj => by
          rw [show st10b.data.regs.SP.toBitVec - BitVec.ofNat 64 xmssKeccakFStack = sb from hsbKf, hd10b]
          exact hke10 _ (hstk.2.2 j (by change j < 192 at hj; show j < 256; omega))⟩,
        ⟨fun j hj => by
          have hrcL : rcBytes.length = 192 := by
            rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
              Native.Keccak.Proof.length_wordsBytes]; rfl
          have hj192 : j < 192 := hrcL ▸ hj
          rw [hd10b, hsame10 _ (by
            rintro (h1 | h2)
            · unfold NoWrap at hnwH hrcNw; unfold Apart at hapRcH
              rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
            · unfold NoWrap at hrcNw; unfold Apart at hrcAp
              change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 256 ≤ xmssRcAddr.toNat at hrcAp
              rw [inRange_iff hsbNw256, add_toNat (by omega)] at h2; omega)]
          exact hrcB j hj, hrcNw, by
            rw [hsbKf]; unfold Apart at hrcAp ⊢
            change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 256 ≤ xmssRcAddr.toNat at hrcAp
            change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 192 ≤ xmssRcAddr.toNat; omega⟩,
        by rw [hx0_10b, hd10b]; exact fun j hj => hke10 _ (hmapH j (by omega)),
        by rw [hx0_10b]; unfold NoWrap at hnwH ⊢; omega,
        by rw [hx0_10b, hsbKf]; unfold Apart at hapH ⊢
           change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 256 ≤ h.toNat at hapH
           change h.toNat + 200 ≤ sb.toNat ∨ sb.toNat + 192 ≤ h.toNat; omega,
        by rw [hx0_10b]; unfold Apart at hapRcH ⊢; omega⟩
    refine call_then hpc10b hkf hkfPre fun st11 hpc11 hkfPost => ?_
    obtain ⟨hkfOut, hsame11_10b, hsav11⟩ := hkfPost
    rw [hx0_10b, hd10b] at hkfOut
    rw [hx0_10b, hsbKf, hd10b] at hsame11_10b
    have hpc11' : st11.pc = Host.addrOf (k + Update.b11Offset) := by
      rw [hpc11, Nat.add_assoc, show Update.b10Offset + Update.b10.length = Update.b11Offset by decide]
    have hcal11_10 : ∀ r, calleeSaved r = true → st11.data.regs.getXReg r = st10.data.regs.getXReg r :=
      fun r hr => (hsav11.1 r hr).trans (hsav10b.1 r hr)
    have hsp11 : st11.data.regs.SP.toBitVec = frm := by rw [hsav11.2.1, hsp10b]
    have hx19_11 : st11.data.regs.X19 = m0.regs.X2 := (hcal11_10 .X19 (by decide)).trans hx19_10
    have hx20_11 : st11.data.regs.X20 = m0.regs.X0 := (hcal11_10 .X20 (by decide)).trans hx20_10
    have hx21_11 : st11.data.regs.X21 = m0.regs.X1 := (hcal11_10 .X21 (by decide)).trans hx21_10
    have hx23_11 : st11.data.regs.X23.toBitVec = h + 200#64 := by
      rw [show st11.data.regs.X23 = st10.data.regs.X23 from hcal11_10 .X23 (by decide), hx23_10]
    have hx24_11 : st11.data.regs.X24.toBitVec = 136#64 := by
      rw [show st11.data.regs.X24 = st10.data.regs.X24 from hcal11_10 .X24 (by decide), hx24_10]
    have hx25_11 : st11.data.regs.X25.toBitVec = BitVec.ofNat 64 (off + take) := by
      rw [show st11.data.regs.X25 = st10.data.regs.X25 from hcal11_10 .X25 (by decide), hx25_10]
    have hcal11 : CalHigh m0 st11.data := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact (hcal11_10 _ (by decide)).trans (hcal10 _ (by simp))
    have hke11 : Kept m0.dmem st11.data.dmem := fun p hp' => hsav11.2.2 p (by rw [hd10b]; exact hke10 p hp')
    have hsame11_st : SameOutside st.data.dmem st11.data.dmem (LoopChg m0) := fun p hp' => by
      rw [hsame11_10b p (by
        rintro (h1 | h2)
        · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
        · exact hp' (.inr h2)), hsame10_st p hp']
    -- Step 7: b11 (mov x8, xzr; str xzr, [x20, #336]; b .LUpdate_2)
    let env11 := Env.ofMachine st11.data [(h, 344)]
    have hwf11 : env11.WF := Env.wf_of ⟨⟨fun j hj => hke11 _ (hmapH j hj), hnwH⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm11 : Match env11 sB11 st11.data :=
      match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
        ⟨show st11.data.regs.X20.toBitVec = h + 0#64 by rw [hx20_11, BitVec.add_zero], trivial⟩
        trivial trivial trivial
    refine exec_at (infix_of Update.b11_in_code (by decide) hp) upd_b11 hwf11 hpc11' hm11
      fun st12 hm12 hpc12 => ?_
    have hb11_0 : env11.regions[0]? = some (h, 344) := rfl
    have hsame12_11 : SameOutside st11.data.dmem st12.data.dmem (InRange (h + 336#64) 8) := fun p hp' =>
      hm12.get?_mem0 hwf11 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
        simp only [env11, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
        dsimp only at h1 h2; apply hp'
        unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    have hsame12_st : SameOutside st.data.dmem st12.data.dmem (LoopChg m0) := fun p hp' => by
      rw [hsame12_11 p (fun h1 => hp' (.inl (by
        unfold NoWrap at hnwH
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
        rw [inRange_iff hnwH]; omega))), hsame11_st p hp']
    have hsame12 : SameOutside m0.dmem st12.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) := fun p hp' => by
      rw [hsame12_st p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
        rw [inRange_iff hsbNw192] at hb; rw [inRange_iff hsbNw256]; omega)))), hI.same p hp']
    have hke12 : Kept m0.dmem st12.data.dmem := fun p hp' => hm12.kept hwf11 p (hke11 p hp')
    have hsp12 : st12.data.regs.SP.toBitVec = frm := by rw [Match.sp_eq hm11 hm12 rfl, hsp11]
    have hx19_12 : st12.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) hm11 hm12 rfl rfl).trans hx19_11
    have hx20_12 : st12.data.regs.X20 = m0.regs.X0 := (Match.reg_eq (r := .X20) hm11 hm12 rfl rfl).trans hx20_11
    have hx21_12 : st12.data.regs.X21 = m0.regs.X1 := (Match.reg_eq (r := .X21) hm11 hm12 rfl rfl).trans hx21_11
    have hx23_12 : st12.data.regs.X23.toBitVec = h + 200#64 := by
      show (st12.data.regs.getXReg .X23).toBitVec = _
      rw [Match.reg_eq (r := .X23) hm11 hm12 rfl rfl]; exact hx23_11
    have hx24_12 : st12.data.regs.X24.toBitVec = 136#64 := by
      show (st12.data.regs.getXReg .X24).toBitVec = _
      rw [Match.reg_eq (r := .X24) hm11 hm12 rfl rfl]; exact hx24_11
    have hx25_12 : st12.data.regs.X25.toBitVec = BitVec.ofNat 64 (off + take) := by
      show (st12.data.regs.getXReg .X25).toBitVec = _
      rw [Match.reg_eq (r := .X25) hm11 hm12 rfl rfl]; exact hx25_11
    have hcal12 : CalHigh m0 st12.data := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact (Match.reg_eq (r := _) hm11 hm12 rfl rfl).trans (hcal11 _ (by simp))
    have hx8_12 : st12.data.regs.X8.toBitVec = BitVec.ofNat 64 ((a.length + (off + take)) % 136) := by
      have h' := hm12.regs .X8 _ rfl; sym_simp at h'
      have hmod12 : (a.length + (off + take)) % 136 = 0 := by omega
      rw [hmod12]; exact h'
    have hpos12W : WordAt st12.data.dmem (h + 336#64) (BitVec.ofNat 64 0) :=
      wordAt_of_eq (wordAt_write hm12 hb11_0 (o := 336) (by decide) rfl) rfl
    have hH12Eq : EthXmss.Model.Arm.bytesOf st12.data.dmem h 344 = (updateStep H (D.drop off)).1 := by
      have hupdEq : (updateStep H (D.drop off)).1 =
          writeAt (writeAt Hmid 0 (absorb (Hmid.take 200) ((Hmid.drop 200).take 136))) 336
            (EthXmss.Protocol.KeccakHash.wordBytes 0) := by
        dsimp only [updateStep, Hmid, take]
        rw [hbufLenH, List.length_drop, hDlen, if_pos_eq hfull]
      rw [hupdEq]
      have habLen : (absorb (Hmid.take 200) ((Hmid.drop 200).take 136)).length = 200 := by
        rw [absorb, keccakF, length_stateBytes]
      have hW1Len : (writeAt Hmid 0 (absorb (Hmid.take 200) ((Hmid.drop 200).take 136))).length = 344 :=
        (length_writeAt (by omega)).trans hHmidLen
      apply ext_getD (by simp [length_bytesOf, length_writeAt, hW1Len, EthXmss.Protocol.KeccakHash.wordBytes])
      intro j hj
      rw [length_bytesOf] at hj
      rw [getD_bytesOf _ _ hj, getD_writeAt _ _ 336 j (by rw [hW1Len]; simp [EthXmss.Protocol.KeccakHash.wordBytes])]
      by_cases h336 : 336 ≤ j ∧ j < 336 + 8
      · rw [if_pos_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
        have hwb := wordAt_of_bytesAt_wordBytes (by decide) hpos12W (j - 336) (by omega)
        rw [addr_add, show 336 + (j - 336) = j by omega] at hwb
        rw [hwb, Option.getD_some]; rfl
      · rw [if_neg_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
        rw [hsame12_11 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega)]
        rw [getD_writeAt Hmid _ 0 j (by omega)]
        by_cases h200 : j < 200
        · rw [if_pos_eq (by omega), Nat.sub_zero]
          have hkfByte := hkfOut j (by rw [keccakF, length_stateBytes]; exact h200)
          rw [hkfByte, Option.getD_some, hxor200]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [habLen]; exact h200),
            Option.getD_some]; rfl
        · rw [if_neg_eq (by omega)]
          rw [hsame11_10b _ (by
            rintro (h1 | h2)
            · unfold NoWrap at hnwH; rw [inRange_iff (by omega), add_toNat (by omega)] at h1; omega
            · change InRange sb 192 _ at h2
              unfold NoWrap at hnwH; unfold Apart at hapH
              change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 256 ≤ h.toNat at hapH
              rw [inRange_iff hsbNw192, add_toNat (by omega)] at h2; omega),
            hsame10_8 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by omega), add_toNat (by omega)]; omega),
            ← hHmidEq, getD_bytesOf _ _ hj]
    have hholds12 : HasherHolds (EthXmss.Model.Arm.bytesOf st12.data.dmem h 344) (a ++ D.take (off + take)) := by
      rw [hH12Eq]; exact hholdsStep
    simp only [PcOk] at hpc12
    exact Eventually.mono (b2_step hp hpre (hpc12.trans (hp.label Update.label_2_at)) htakeLe2
      hsp12 hx19_12 hx20_12 hx21_12 hx23_12 hx24_12 hx25_12 hx8_12 hcal12 hholds12
      (liftSlots hI.slots hsame12_st) hsame12 hke12)
      fun _ h => h.imp_right fun hI' => ⟨off + take, by omega, htakeLe2, hI'⟩

/-- **AArch64 `Hasher::update` meets its full multi-block specification.** -/
theorem update_spec (hp : Placed Update.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) XmssKeccakFPre XmssKeccakFPost)
    {a : List UInt8} :
    Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a) := by
  intro m0 hpre
  obtain ⟨hlenPos, hstk, -, hmapH, hnwH, hapH, -, hholds0, -, -, -, -⟩ := id hpre
  set h := m0.regs.X0.toBitVec
  set len := m0.regs.X2.toNat
  set sb := stackBelow m0 updateStack
  set frm := stackBelow m0 64
  set pos0 := a.length % 136
  have hpos0Lt : pos0 < 136 := Nat.mod_lt _ (by decide)
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp256 : 256 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 256 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 256) (by simpa [UInt64.toNat_toBitVec] using hsp256)
    simpa [sb, stackBelow, updateStack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 64 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 64) (by
      have : 64 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hfrmNw : NoWrap frm 64 := by unfold NoWrap; omega
  have hsbNw256 : NoWrap sb 256 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap : Mapped m0.dmem frm 64 := fun i hi => by
    have := hstk.2.2 (192 + i) (by show 192 + i < 256; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 updateStack + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 256) (m := 64) (by decide)] at this
  rw [hp.label Update.entry_at, show Update.entryOffset = 0 from rfl, Nat.add_zero]
  -- Step 1: b0 (check pos ≤ 135)
  let env0 := Env.ofMachine m0 [(h, 344)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hmapH, hnwH⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨(BitVec.add_zero h).symm, trivial⟩ trivial trivial trivial
  have hposW0 : WordAt m0.dmem (h + 336#64) (BitVec.ofNat 64 pos0) := wordAt_of_holds hmapH hholds0
  have hposLoad0 : env0.load 0 336 8 = BitVec.ofNat 64 pos0 := load_of_wordAt (r := 0) hposW0
  refine exec_at (infix_of Update.b0_in_code (by decide) hp) upd_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hd0 : st0.data.dmem = m0.dmem := hm0'.dmem_eq hwf0 rfl
  have hsp0 : st0.data.regs.SP = m0.regs.SP := Match.sp_eq hm0 hm0' rfl
  have hx0_0 : st0.data.regs.X0 = m0.regs.X0 := Match.reg_eq (r := .X0) hm0 hm0' rfl rfl
  have hx1_0 : st0.data.regs.X1 = m0.regs.X1 := Match.reg_eq (r := .X1) hm0 hm0' rfl rfl
  have hx2_0 : st0.data.regs.X2 = m0.regs.X2 := Match.reg_eq (r := .X2) hm0 hm0' rfl rfl
  have hx30_0 : st0.data.regs.X30 = m0.regs.X30 := Match.reg_eq (r := .X30) hm0 hm0' rfl rfl
  have hx8_0 : st0.data.regs.X8.toBitVec = BitVec.ofNat 64 pos0 := (hm0'.regs .X8 _ rfl).trans hposLoad0
  have hsav0 : Saved m0 st0.data := Match.saved hm0 hm0' hwf0 rfl rfl
  have hpc1 : st0.pc = Host.addrOf (k + Update.b1Offset) := by
    simp only [PcOk] at hpc0; sym_simp at hpc0; rw [hposLoad0] at hpc0
    have hnotHi : (!(BitVec.ofNat 64 pos0).ult 135#64 && !(BitVec.ofNat 64 pos0 == 135#64)) = false := by
      by_cases h135 : pos0 = 135
      · rw [h135]; decide
      · have : (BitVec.ofNat 64 pos0).ult 135#64 = true := by
          simp [BitVec.ult, BitVec.toNat_ofNat]; omega
        simp [this]
    simp only [hnotHi, Bool.false_eq_true, ↓reduceIte] at hpc0
    rw [hpc0, Nat.add_assoc, show Update.b0Offset + Update.b0.length = Update.b1Offset by decide]
  -- Step 2: b1 (save X19..X25, X30 at [frm..frm+64), jump to .LUpdate_3 = b3)
  let env1 := Env.ofMachine st0.data [(frm, 64)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => by
      show (st0.data.dmem.get? (frm + BitVec.ofNat 64 i)).isSome = true
      rw [hd0]; exact hfrmMap i hi, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 sB1 st0.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (show st0.data.regs.SP.toBitVec = frm + BitVec.ofInt 64 64 by
        rw [hsp0]; exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Update.b1_in_code (by decide) hp) upd_b1 hwf1 hpc1 hm1
    fun st1 hm1' hpc1' => ?_
  have hb1 : env1.regions[0]? = some (frm, 64) := rfl
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hm1'.kept hwf1 p (by
    show (st0.data.dmem.get? p).isSome = true; rw [hd0]; exact hp')
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange frm 64) := fun p hp' => by
    rw [same_region hm1' hwf1 hb1 (by decide) p hp', show env1.mem0 = st0.data.dmem from rfl, hd0]
  have hsame1Full : SameOutside m0.dmem st1.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) :=
    fun p hp' => hsame1 p (fun h64 => hp' (.inr (by
      rw [inRange_iff hfrmNw] at h64; rw [inRange_iff hsbNw256]; omega)))
  have hslots1 : SavedSlots m0 st1.data.dmem :=
    ⟨wordAt_of_eq (wordAt_write hm1' hb1 (o := 0) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, Reg64s.getXReg, hx30_0]),
     wordAt_of_eq (wordAt_write hm1' hb1 (o := 8) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X25 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (o := 16) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X24 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (o := 24) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X23 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (o := 32) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X22 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (o := 40) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X21 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (o := 48) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X20 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (o := 56) (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X19 (by decide)]; rfl)⟩
  have hH1 : EthXmss.Model.Arm.bytesOf st1.data.dmem h 344 = EthXmss.Model.Arm.bytesOf m0.dmem h 344 :=
    bytesOf_congr fun j hj => hsame1 _ (by
      unfold NoWrap at hnwH; unfold Apart at hapH
      change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 256 ≤ h.toNat at hapH
      rw [inRange_iff hfrmNw, add_toNat (by omega)]; omega)
  have hI0 : LoopInv m0 a k 0 st1 := ⟨
    by simp only [PcOk] at hpc1'; exact hpc1'.trans (hp.label Update.label_3_at),
    hlenPos,
    (hm1'.sp).trans (BitVec.add_zero _),
    UInt64.toBitVec_inj.mp (by have h' := hm1'.regs .X19 _ rfl; sym_simp at h'; exact h'.trans (by rw [Env.ofMachine_regs, Reg64s.getXReg, hx2_0])),
    UInt64.toBitVec_inj.mp (by have h' := hm1'.regs .X20 _ rfl; sym_simp at h'; exact h'.trans (by rw [Env.ofMachine_regs, Reg64s.getXReg, hx0_0])),
    UInt64.toBitVec_inj.mp (by have h' := hm1'.regs .X21 _ rfl; sym_simp at h'; exact h'.trans (by rw [Env.ofMachine_regs, Reg64s.getXReg, hx1_0])),
    by have h' := hm1'.regs .X23 _ rfl; sym_simp at h'; show (st1.data.regs.getXReg .X23).toBitVec = _; rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx0_0],
    by have h' := hm1'.regs .X24 _ rfl; sym_simp at h'; exact h',
    by have h' := hm1'.regs .X9 _ rfl; sym_simp at h'; exact h',
    by show (st1.data.regs.getXReg .X8).toBitVec = _
       rw [Nat.add_zero, Match.reg_eq (r := .X8) hm1 hm1' rfl rfl]; exact hx8_0,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact (Match.reg_eq (r := _) hm1 hm1' rfl rfl).trans (hsav0.1 _ (by decide)),
    by rw [hH1, List.take_zero, List.append_nil]; exact hholds0,
    hslots1, hsame1Full, hke1⟩
  exact Sym.loop (fun μ st => ∃ off, μ = len - off ∧ LoopInv m0 a k off st)
    (fun _ _ ⟨off, _, hI⟩ => Eventually.mono (loop_step hp hmemcpy hkf hpre hI) fun st' h =>
      h.imp_right fun ⟨off', hgt, _, hI'⟩ => ⟨len - off', by have := hI.lt; omega, off', rfl, hI'⟩)
    ⟨0, rfl, hI0⟩

end

end EthXmss.Proofs.Arm.Update
