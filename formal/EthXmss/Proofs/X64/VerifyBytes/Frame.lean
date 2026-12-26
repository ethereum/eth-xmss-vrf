module

public import EthXmss.Proofs.X64.VerifyBytes.Blocks
public import EthXmss.Proofs.X64.Hash
public import EthXmss.Proofs.Common.XmssModel

/-!
# Shared frame definitions and epilogues for x86-64 `verify_bytes`
-/

namespace EthXmss.Proofs.X64.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.X64 EthXmss.Model.X64.Sym
open EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.X64.Update EthXmss.Proofs.X64.Finalize EthXmss.Proofs.X64.Hash
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes EthXmss.Proofs.Common.XmssModel

@[expose] public section

/-- Stack bytes below entry RSP used by x86-64 `verify_bytes`:
48 saved regs + 2776 local + 8 callee ret + 720 `hash` = 3552 bytes. -/
abbrev verifyBytesStack : Nat := 3552

/-- Local frame size of `verify_bytes` below entry RSP (48 saved + 2776 local). -/
abbrev vbFrameSize : Nat := 2824

/-- Precondition for x86-64 `verify_bytes(out, pk, msg, sig)`. -/
def VerifyBytesPre [Labels] (pkB msgB sigB : List UInt8) (m : MachineData) : Prop :=
  let out := m.regs.get64 .rdi
  let pk  := m.regs.get64 .rsi
  let msg := m.regs.get64 .rdx
  let sig := m.regs.get64 .rcx
  let sb  := stackBelow m verifyBytesStack
  pkB.length = 40 ∧ msgB.length = 40 ∧ sigB.length = 2264 ∧
  StackOk m verifyBytesStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 sb (verifyBytesStack + 8) ∧ Apart xmssRcAddr 192 out 8) ∧
  GotAt m verifyBytesStack [(out, 8)] ["memcpy", "memset", "memcmp"] ∧
  Mapped m.dmem out 8 ∧ NoWrap out 8 ∧
  Apart out 8 sb (verifyBytesStack + 8) ∧
  BytesAt m.dmem pk pkB ∧ NoWrap pk 40 ∧
  Apart pk 40 sb (verifyBytesStack + 8) ∧ Apart pk 40 out 8 ∧
  BytesAt m.dmem msg msgB ∧ NoWrap msg 40 ∧
  Apart msg 40 sb (verifyBytesStack + 8) ∧ Apart msg 40 out 8 ∧
  BytesAt m.dmem sig sigB ∧ NoWrap sig 2264 ∧
  Apart sig 2264 sb (verifyBytesStack + 8) ∧ Apart sig 2264 out 8

/-- Postcondition for x86-64 `verify_bytes(out, pk, msg, sig)`. -/
def VerifyBytesPost (pkB msgB sigB : List UInt8) (m m' : MachineData) : Prop :=
  let out := m.regs.get64 .rdi
  m'.dmem.get? out = some (if xmssVerifyBytes pkB msgB sigB then 0xff else 6) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange out 8 p ∨ InRange (stackBelow m verifyBytesStack) verifyBytesStack p) ∧
  Saved m m'

/-- The 6 saved callee-saved registers + return address bytes + `out` pointer held in `verify_bytes`'s frame. -/
def FrameSaved (m0 : MachineData) (d : DataMem) : Prop :=
  let frm := stackBelow m0 vbFrameSize
  WordAt d (frm + 2776#64) (m0.regs.get64 .rbx) ∧
  WordAt d (frm + 2784#64) (m0.regs.get64 .r12) ∧
  WordAt d (frm + 2792#64) (m0.regs.get64 .r13) ∧
  WordAt d (frm + 2800#64) (m0.regs.get64 .r14) ∧
  WordAt d (frm + 2808#64) (m0.regs.get64 .r15) ∧
  WordAt d (frm + 2816#64) (m0.regs.get64 .rbp) ∧
  (∀ j < 8, d.get? (frm + BitVec.ofNat 64 (2824 + j)) =
    m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
  WordAt d (frm + 192#64) (m0.regs.get64 .rdi)

end

public section

/-- Frame arithmetic facts derived from `StackOk m0 verifyBytesStack`. -/
theorem frame_arith {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack) :
    let sb := stackBelow m0 verifyBytesStack
    let frm := stackBelow m0 vbFrameSize
    let frmM8 := stackBelow m0 (vbFrameSize + 8)
    sb.toNat = (rspOf m0).toNat - 3552 ∧
    frm.toNat = (rspOf m0).toNat - 2824 ∧
    frmM8.toNat = (rspOf m0).toNat - 2832 ∧
    NoWrap sb 3560 ∧ NoWrap frm 2832 ∧ NoWrap frmM8 2840 ∧
    frm = frmM8 + 8#64 ∧
    rspOf m0 = frmM8 + 2832#64 ∧
    rspOf m0 = frm + 2824#64 := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hsbN : (stackBelow m0 verifyBytesStack).toNat = (rspOf m0).toNat - 3552 :=
    sub_toNat (by show 3552 ≤ (rspOf m0).toNat; omega)
  have hfrmN : (stackBelow m0 vbFrameSize).toNat = (rspOf m0).toNat - 2824 :=
    sub_toNat (by show 2824 ≤ (rspOf m0).toNat; omega)
  have hfrmM8N : (stackBelow m0 (vbFrameSize + 8)).toNat = (rspOf m0).toNat - 2832 :=
    sub_toNat (by show 2832 ≤ (rspOf m0).toNat; omega)
  refine ⟨hsbN, hfrmN, hfrmM8N, by unfold NoWrap; omega, by unfold NoWrap; omega,
    by unfold NoWrap; omega, ?_, ?_, ?_⟩
  · exact (frame_sub_eq _ (n := 2832) (m := 2824) (by decide)).symm
  · exact (BitVec.sub_add_cancel _ _).symm
  · exact (BitVec.sub_add_cancel _ _).symm

/-- `[frmM8, frmM8 + 2840)` is mapped in `m0.dmem`. -/
theorem mapped_frmM8 {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack) :
    Mapped m0.dmem (stackBelow m0 (vbFrameSize + 8)) 2840 := fun i hi => by
  have h := hstk.2.2 (720 + i) (by show 720 + i < 3552 + 8; omega)
  have heq : rspOf m0 - BitVec.ofNat 64 verifyBytesStack + BitVec.ofNat 64 (720 + i) =
      stackBelow m0 (vbFrameSize + 8) + BitVec.ofNat 64 i := by
    rw [← addr_add]
    exact congrArg (· + BitVec.ofNat 64 i) (frame_sub_eq _ (n := 3552) (m := 2832) (by decide))
  rwa [heq] at h

/-- `[frm, frm + 2832)` is mapped in `m0.dmem`. -/
theorem mapped_frm {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack) :
    Mapped m0.dmem (stackBelow m0 vbFrameSize) 2832 := fun i hi => by
  have ha := (frame_arith hstk).2.2.2.2.2.2.1
  rw [ha, addr_add]
  exact mapped_frmM8 hstk (8 + i) (by omega)

/-- Lift a `WordAt` across `SameOutside` disjoint from `[a, a + 8)`. -/
theorem lift_wordAt {d1 d2 : DataMem} {a : BitVec 64} {v : BitVec 64} {P : BitVec 64 → Prop}
    (hsame : SameOutside d1 d2 P) (hdisj : ∀ j < 8, ¬ P (a + BitVec.ofNat 64 j))
    (hw : WordAt d1 a v) : WordAt d2 a v := fun j hj => by
  simp only [List.length_map, List.length_range] at hj
  rw [hsame _ (hdisj j hj)]; exact hw j (by simp [hj])

/-- Lift `FrameSaved` when memory outside `P` is unchanged and `P` avoids
`[frm+2776..frm+2832)` and `[frm+192..frm+200)`. -/
theorem lift_frameSaved {m0 : MachineData} {d1 d2 : DataMem} {P : BitVec 64 → Prop}
    (hsame : SameOutside d1 d2 P)
    (h1 : ∀ o, o ∈ [2776, 2784, 2792, 2800, 2808, 2816, 2824, 192] →
      ∀ j < 8, ¬ P (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (o + j)))
    (hs : FrameSaved m0 d1) : FrameSaved m0 d2 := by
  have go : ∀ o, o ∈ [2776, 2784, 2792, 2800, 2808, 2816, 192] →
      ∀ v, WordAt d1 (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) v →
           WordAt d2 (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) v := fun o ho v hw =>
    lift_wordAt hsame (fun j hj => by
      rw [addr_add]; exact h1 o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢; tauto) j hj) hw
  exact ⟨go 2776 (by simp) _ hs.1, go 2784 (by simp) _ hs.2.1, go 2792 (by simp) _ hs.2.2.1,
    go 2800 (by simp) _ hs.2.2.2.1, go 2808 (by simp) _ hs.2.2.2.2.1,
    go 2816 (by simp) _ hs.2.2.2.2.2.1,
    fun j hj => by rw [hsame _ (h1 2824 (by simp) j hj)]; exact hs.2.2.2.2.2.2.1 j hj,
    go 192 (by simp) _ hs.2.2.2.2.2.2.2⟩

/-- Lift `GotAt` from `m0` across `SameOutside m0.dmem m'.dmem (InRange sb verifyBytesStack)` to a
callee running with stack below `frm = stackBelow m0 vbFrameSize` (with `s + 8 ≤ 728`). -/
theorem gotAt_callee [Labels] {m0 m' : MachineData} {s : Nat}
    (hstk : StackOk m0 verifyBytesStack)
    (hsame : SameOutside m0.dmem m'.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hgot : GotAt m0 verifyBytesStack [(m0.regs.get64 .rdi, 8)] ["memcpy", "memset", "memcmp"])
    (hrsp : rspOf m' = stackBelow m0 (vbFrameSize + 8)) (hsLe : s ≤ 720)
    {extra' : List (BitVec 64 × Nat)} {syms' : List Label}
    (hsub : syms'.Sublist ["memcpy", "memset", "memcmp"])
    (hex : ∀ l ∈ syms', ∀ p ∈ extra', Apart (gotAddr l) 8 p.1 p.2) :
    GotAt m' s extra' syms' := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have ⟨hsbN, _, hfrmM8N, hsbNw, _, _, _, _, _⟩ := frame_arith hstk
  have hsubN : (rspOf m' - BitVec.ofNat 64 s).toNat = (rspOf m0).toNat - (2832 + s) := by
    rw [hrsp, sub_toNat (by omega), hfrmM8N]; omega
  refine ⟨fun l hl => ?_, hgot.2.sublist hsub⟩
  obtain ⟨hB, hNw, hApS, _⟩ := hgot.1 l (hsub.subset hl)
  refine ⟨fun j hj => ?_, hNw, ?_, fun p hp => hex l hl p hp⟩
  · have hj8 : j < 8 := by simpa [Int.toBytes_length] using hj
    have hsp8 := hstk.2.1
    rw [hsame _ (by
      unfold NoWrap at hNw hsbNw; unfold Apart at hApS
      change (gotAddr l).toNat + 8 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
        (stackBelow m0 verifyBytesStack).toNat + (3552 + 8) ≤ (gotAddr l).toNat at hApS
      change ¬ InRange (stackBelow m0 verifyBytesStack) 3552 (gotAddr l + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact hB j hj
  · unfold Apart at hApS ⊢
    change (gotAddr l).toNat + 8 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
      (stackBelow m0 verifyBytesStack).toNat + (3552 + 8) ≤ (gotAddr l).toNat at hApS
    rw [hsubN]; omega

/-- Extract 1-byte `get?` from a `BytesAt` fact. -/
theorem get?_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (hb : BytesAt d a bs) {j : Nat} (hj : j < bs.length) :
    d.get? (a + BitVec.ofNat 64 j) = some (bs.getD j 0) := by
  rw [hb j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- `BytesAt` from pointwise `get?` equalities. -/
theorem bytesAt_of_get? {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ j < bs.length, d.get? (a + BitVec.ofNat 64 j) = some (bs.getD j 0)) :
    BytesAt d a bs := fun j hj => by
  rw [h j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- `BytesAt` for `bs1 ++ bs2`. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {bs1 bs2 : List UInt8}
    (h1 : BytesAt d a bs1) (h2 : BytesAt d (a + BitVec.ofNat 64 bs1.length) bs2) :
    BytesAt d a (bs1 ++ bs2) := fun j hj => by
  rw [List.length_append] at hj
  by_cases hlt : j < bs1.length
  · rw [List.getElem_append_left hlt]; exact h1 j hlt
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - bs1.length) (by omega)
    rwa [addr_add, show bs1.length + (j - bs1.length) = j by omega] at this

/-- `BytesAt` for `bs.take n` and `bs.drop n`. -/
theorem bytesAt_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (n : Nat)
    (h : BytesAt d a bs) : BytesAt d a (bs.take n) := fun j hj => by
  have hj1 : j < bs.length := by simp at hj; omega
  rw [List.getElem_take]; exact h j hj1

theorem bytesAt_drop {d : DataMem} {a : BitVec 64} {bs : List UInt8} (n : Nat)
    (h : BytesAt d a bs) : BytesAt d (a + BitVec.ofNat 64 n) (bs.drop n) := fun j hj => by
  rw [List.length_drop] at hj
  rw [addr_add, List.getElem_drop]; exact h (n + j) (by omega)

/-- Extract byte `k` from an `n`-byte little-endian load of `BytesAt`. -/
theorem byteOf_load_bytesAt {env : Env} {r off n k : Nat} {a : BitVec 64} {sz : Nat} {bs : List UInt8}
    (hr : env.regions[r]? = some (a, sz)) (hb : BytesAt env.mem0 a bs)
    (hn : n ≤ 8) (hk : k < n) (hlen : off + n ≤ bs.length) :
    byteOf (env.load r off n) k = bs.getD (off + k) 0 := by
  have h := EthXmss.Model.X64.Sym.byteOf_load (env := env) (r := r) (off := off) (n := n) (t := k) hk hn
  rw [show env.base r = a by simp [Env.base, hr],
    get?_of_bytesAt hb (by omega), Option.getD_some] at h
  exact h

/-- 1-byte `load` equals `BitVec.ofNat 64 ((mem0.get? (base + off)).getD 0).toNat`. -/
theorem load1_eq (env : Env) {r off : Nat} {a : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (a, sz)) :
    env.load r off 1 = BitVec.ofNat 64 ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat := by
  unfold Env.load
  simp only [Env.base, hr, Option.map_some, Option.getD_some, List.range_succ, List.range_zero,
    List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, Int.ofBytes, List.foldr]
  apply BitVec.eq_of_toNat_eq
  have hlt := ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat_lt
  simp only [Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega

/-- 4-byte `load` of `BytesAt` equals `BitVec.ofNat 64 (b0 + 256*(b1 + 256*(b2 + 256*b3)))`. -/
theorem load4_eq (env : Env) {r off : Nat} {a : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (a, sz)) :
    env.load r off 4 = BitVec.ofNat 64 (
      ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat + 256 * (
      ((env.mem0.get? (a + BitVec.ofNat 64 (off + 1))).getD 0).toNat + 256 * (
      ((env.mem0.get? (a + BitVec.ofNat 64 (off + 2))).getD 0).toNat + 256 *
      ((env.mem0.get? (a + BitVec.ofNat 64 (off + 3))).getD 0).toNat))) := by
  have h0 := ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat_lt
  have h1 := ((env.mem0.get? (a + BitVec.ofNat 64 (off + 1))).getD 0).toNat_lt
  have h2 := ((env.mem0.get? (a + BitVec.ofNat 64 (off + 2))).getD 0).toNat_lt
  have h3 := ((env.mem0.get? (a + BitVec.ofNat 64 (off + 3))).getD 0).toNat_lt
  unfold Env.load
  simp only [Env.base, hr, Option.map_some, Option.getD_some,
    show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, Nat.add_zero,
    Int.ofBytes, List.foldr]
  apply BitVec.eq_of_toNat_eq
  simp only [Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega

variable [Host] {k : Nat}

/-- Run the shared epilogue `b32` (`.LVerifyBytes_13`: `addq $2776, %rsp`, 6 pops, `retq`). -/
theorem epilogue_spec (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB : List UInt8} {m0 : MachineData} {st : MachineState} {resByte : UInt8}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b32Offset))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hfs : FrameSaved m0 st.data.dmem)
    (hout : st.data.dmem.get? (m0.regs.get64 .rdi) = some resByte)
    (hres : resByte = if xmssVerifyBytes pkB msgB sigB then 0xff else 6)
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange (m0.regs.get64 .rdi) 8 p ∨ InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p))
    (hke : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      VerifyBytesPost pkB msgB sigB m0 st'.data) st := by
  have hstk := hpre.2.2.2.1
  have ⟨_, _, _, _, hfrmNw, _, _, _, hspEq⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  let env := Env.ofMachine st.data [(frm, 2832)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frm hstk j hj), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sB32 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp.trans (BitVec.add_zero frm).symm, trivial⟩ trivial trivial trivial
  have hlB  : env.load 0 2776 8 = m0.regs.get64 .rbx := load_of_wordAt (r := 0) hfs.1
  have hl12 : env.load 0 2784 8 = m0.regs.get64 .r12 := load_of_wordAt (r := 0) hfs.2.1
  have hl13 : env.load 0 2792 8 = m0.regs.get64 .r13 := load_of_wordAt (r := 0) hfs.2.2.1
  have hl14 : env.load 0 2800 8 = m0.regs.get64 .r14 := load_of_wordAt (r := 0) hfs.2.2.2.1
  have hl15 : env.load 0 2808 8 = m0.regs.get64 .r15 := load_of_wordAt (r := 0) hfs.2.2.2.2.1
  have hlBp : env.load 0 2816 8 = m0.regs.get64 .rbp := load_of_wordAt (r := 0) hfs.2.2.2.2.2.1
  have hlRt : env.load 0 2824 8 = (retOf m0).toBitVec := by
    have hget : ∀ t < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t)).getD 0) := fun t ht => by
      have hmt := mapped_frm hstk (2824 + t) (by omega)
      rw [show frm + BitVec.ofNat 64 (2824 + t) = rspOf m0 + BitVec.ofNat 64 t by
        rw [← addr_add, ← hspEq]] at hmt
      revert hmt; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) <;> simp
    have hretDef : (retOf m0).toBitVec = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
      simp [retOf]
    rw [hretDef, loadInt_of_get? m0.dmem (rspOf m0) 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    show (st.data.dmem.get? (frm + BitVec.ofNat 64 (2824 + j))).getD 0 = _
    rw [hfs.2.2.2.2.2.2.1 j hj]
  refine exec_at (infix_of VerifyBytes.b32_in_code (by decide) hp) vb_b32 hwf nofun hpc hm
    fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc'; rw [hpc', hlRt, Int64.ofBitVec_toBitVec]
  · have h' := hm'.regs .rsp _ rfl
    change rspOf st'.data = frm + BitVec.ofInt 64 2832 at h'
    rw [h', show BitVec.ofInt 64 2832 = 2824#64 + 8#64 from rfl, ← BitVec.add_assoc, ← hspEq]
  · rw [hm'.dmem_eq hwf (by decide)]; show st.data.dmem.get? _ = _; rw [hout, hres]
  · intro p hp'; rw [hm'.dmem_eq hwf (by decide)]; exact hsame p hp'
  · refine ⟨fun r hr => ?_, fun p hp' => hm'.kept hwf p (hke p hp')⟩
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact (hm'.regs .rbx _ rfl).trans hlB
    · exact (hm'.regs .rbp _ rfl).trans hlBp
    · exact (hm'.regs .r12 _ rfl).trans hl12
    · exact (hm'.regs .r13 _ rfl).trans hl13
    · exact (hm'.regs .r14 _ rfl).trans hl14
    · exact (hm'.regs .r15 _ rfl).trans hl15

/-- Run error exit `.LVerifyBytes_11` (`b31` + `b32`): writes `6` at `[out]`, `leafIdx` at `[out+4]`,
and returns via `epilogue_spec`. -/
theorem epilogue_err_spec (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB : List UInt8} {m0 : MachineData} {st : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hfalse : xmssVerifyBytes pkB msgB sigB = false)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b31Offset))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hfs : FrameSaved m0 st.data.dmem)
    (hsame : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      VerifyBytesPost pkB msgB sigB m0 st'.data) st := by
  have hstk := hpre.2.2.2.1
  obtain ⟨_, _, _, _, _, _, hmapO, hnwO, hapO, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set out := m0.regs.get64 .rdi
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  have hapFmO : Apart frmM8 2840 out 8 := by
    unfold Apart at hapO ⊢
    change out.toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ out.toNat at hapO; omega
  let env := Env.ofMachine st.data [(frmM8, 2840), (out, 8)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩,
     ⟨fun j hj => hke _ (hmapO j hj), hnwO⟩, trivial⟩
    (List.pairwise_pair.mpr hapFmO)
  have hm : Match env sB31 st.data := by
    have hm0 := match_ofMachine (m := st.data) (regions := [(frmM8, 2840), (out, 8)])
      (vars := fun _ => 0) (ret := 0#64) (sregions := [2840, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [])
      ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
    apply hm0.withKnownBytes (r := 0) (off := 200) (n := 8) (v := .ptr 1 0)
    intro j hj
    show st.data.dmem.get? (frmM8 + BitVec.ofNat 64 (200 + j)) = some (byteOf (out + BitVec.ofInt 64 0) j)
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      show frmM8 + BitVec.ofNat 64 (200 + j) = frm + 192#64 + BitVec.ofNat 64 j by
        rw [hfrmEq, addr_add, addr_add, show 8 + (192 + j) = 200 + j by omega]]
    have hw := hfs.2.2.2.2.2.2.2 j (by simp [hj])
    simpa [List.getElem_map, List.getElem_range] using hw
  refine exec_at (infix_of VerifyBytes.b31_in_code (by decide) hp) vb_b31 hwf nofun hpc hm
    fun st1 hm1 hpc1 => ?_
  have hsame1_0 : SameOutside st.data.dmem st1.data.dmem (InRange out 8) :=
    same_region hm1 hwf (r := 1) (lim := 8) rfl (by decide) (by decide)
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hm1.kept hwf p (hke p hp')
  have hout1 : st1.data.dmem.get? out = some 6 := by
    have := hm1.mem 1 out 8 rfl 0 (by decide)
    rw [BitVec.add_zero] at this; rw [this]
    change some (byteOf (Sym.eval env (.lit 6)) 0) = some 6
    sym_simp; rfl
  have hfs1 : FrameSaved m0 st1.data.dmem :=
    lift_frameSaved hsame1_0 (fun o ho j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      have hoLt : o + j < 2832 := by rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hsp8 := hstk.2.1
      change ¬ InRange out 8 (frm + BitVec.ofNat 64 (o + j))
      unfold Apart at hapO
      change out.toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ out.toNat at hapO
      rw [inRange_iff hnwO, add_toNat (by omega)]; omega) hfs
  refine epilogue_spec hp hpre
    (by simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc,
      show VerifyBytes.b31Offset + VerifyBytes.b31.length = VerifyBytes.b32Offset by decide])
    ((hm1.regs .rsp _ rfl).trans hfrmEq.symm)
    hfs1 hout1 (by simp [hfalse])
    (fun p hp' => by rw [hsame1_0 p (fun h1 => hp' (.inl h1)), hsame p (fun h2 => hp' (.inr h2))]) hke1

/-- Run valid exit `.LVerifyBytes_12` (`b33` + `b32`): writes `0xff` at `[out]`, and returns via `epilogue_spec`. -/
theorem epilogue_ok_spec (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB : List UInt8} {m0 : MachineData} {st : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (htrue : xmssVerifyBytes pkB msgB sigB = true)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b33Offset))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hfs : FrameSaved m0 st.data.dmem)
    (hsame : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      VerifyBytesPost pkB msgB sigB m0 st'.data) st := by
  have hstk := hpre.2.2.2.1
  obtain ⟨_, _, _, _, _, _, hmapO, hnwO, hapO, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set out := m0.regs.get64 .rdi
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  have hapFmO : Apart frmM8 2840 out 8 := by
    unfold Apart at hapO ⊢
    change out.toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ out.toNat at hapO; omega
  let env := Env.ofMachine st.data [(frmM8, 2840), (out, 8)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩,
     ⟨fun j hj => hke _ (hmapO j hj), hnwO⟩, trivial⟩
    (List.pairwise_pair.mpr hapFmO)
  have hm : Match env sB33 st.data := by
    have hm0 := match_ofMachine (m := st.data) (regions := [(frmM8, 2840), (out, 8)])
      (vars := fun _ => 0) (ret := 0#64) (sregions := [2840, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [])
      ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
    apply hm0.withKnownBytes (r := 0) (off := 200) (n := 8) (v := .ptr 1 0)
    intro j hj
    show st.data.dmem.get? (frmM8 + BitVec.ofNat 64 (200 + j)) = some (byteOf (out + BitVec.ofInt 64 0) j)
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      show frmM8 + BitVec.ofNat 64 (200 + j) = frm + 192#64 + BitVec.ofNat 64 j by
        rw [hfrmEq, addr_add, addr_add, show 8 + (192 + j) = 200 + j by omega]]
    have hw := hfs.2.2.2.2.2.2.2 j (by simp [hj])
    simpa [List.getElem_map, List.getElem_range] using hw
  refine exec_at (infix_of VerifyBytes.b33_in_code (by decide) hp) vb_b33 hwf nofun hpc hm
    fun st1 hm1 hpc1 => ?_
  have hsame1_0 : SameOutside st.data.dmem st1.data.dmem (InRange out 8) :=
    same_region hm1 hwf (r := 1) (lim := 8) rfl (by decide) (by decide)
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hm1.kept hwf p (hke p hp')
  have hout1 : st1.data.dmem.get? out = some 0xff := by
    have := hm1.mem 1 out 8 rfl 0 (by decide)
    rw [BitVec.add_zero] at this; rw [this]
    simp only [memByte, findWrite, Nat.zero_le, show (0 : Nat) < 0 + 1 by decide, and_self,
      ↓reduceIte, Nat.sub_zero]
    sym_simp; rfl
  have hfs1 : FrameSaved m0 st1.data.dmem :=
    lift_frameSaved hsame1_0 (fun o ho j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      have hoLt : o + j < 2832 := by rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hsp8 := hstk.2.1
      change ¬ InRange out 8 (frm + BitVec.ofNat 64 (o + j))
      unfold Apart at hapO
      change out.toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ out.toNat at hapO
      rw [inRange_iff hnwO, add_toNat (by omega)]; omega) hfs
  refine epilogue_spec hp hpre
    (by simp only [PcOk] at hpc1; exact hpc1.trans (hp.label VerifyBytes.label_13_at))
    ((hm1.regs .rsp _ rfl).trans hfrmEq.symm)
    hfs1 hout1 (by simp [htrue])
    (fun p hp' => by rw [hsame1_0 p (fun h1 => hp' (.inl h1)), hsame p (fun h2 => hp' (.inr h2))]) hke1

end

end EthXmss.Proofs.X64.VerifyBytes
