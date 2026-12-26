module

public import EthXmss.Model.X64

/-!
# Proof contracts and label-resolution lemmas for x86-64 `Host`
-/

namespace EthXmss.Model.X64

@[expose] public section

/-- **A function's contract**: from `entry`, in any state `m` satisfying `P`, the machine
inevitably reaches the return address `retOf m`, with RSP 8 above its value in `m`, in a state
`m'` with `Q m m'`. -/
def Spec [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

end

public section

/-- The return address `ret` reads, from the 8 bytes at RSP. -/
theorem retOf_of_loadInt {m : MachineData} {x : BitVec 64}
    (h : Mem.loadInt m.dmem (rspOf m) 8 = some (x.toNat : Int)) : retOf m = Int64.ofBitVec x := by
  rw [retOf, h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host]

/-- A call site: the machine at the callee's entry, in a state satisfying the callee's
precondition, inevitably reaches the return address at its RSP, with RSP 8 above, in a state the
callee's postcondition relates to it. -/
theorem Spec.apply {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- Sequencing: what inevitably reaches `p`, from where each state of `p` inevitably reaches `q`,
inevitably reaches `q`. -/
theorem Eventually.bind {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) p s)
    (k : ∀ s', p s' → Eventually (step1 Host.exe) q s') :
    Eventually (step1 Host.exe) q s :=
  eventually_trans _ p q s h k

/-- Weakening the goal. -/
theorem Eventually.mono {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) p s) (k : ∀ s', p s' → q s') :
    Eventually (step1 Host.exe) q s :=
  eventually_weaken _ p q s k h

/-! ## Labels -/

theorem withAddresses_directive (i : Nat) :
    (Host.exe.withAddresses[i]?).map (·.directive) = Host.prog[i]? := by
  rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?]
  cases Host.prog[i]? <;> rfl

omit [Host] in
private theorem findSome?_label {l : Label} :
    ∀ (L : List (Kraken.Addressable (Kraken.Directive Instr ConstExpr))) (k : Nat),
      L.findIdx? (·.directive = .label l) = some k →
      L.findSome? (fun x ↦ if x.directive = .label l then some x.addr else none) =
        (L[k]?).map (·.addr)
  | [], k, h => by simp at h
  | x :: L, k, h => by
    rw [List.findIdx?_cons] at h
    by_cases hx : x.directive = .label l
    · simp only [hx, decide_true] at h
      cases h
      simp [hx]
    · simp only [hx, decide_false] at h
      cases hj : L.findIdx? (·.directive = .label l) with
      | none => simp [hj] at h
      | some j =>
        simp only [hj, Option.map_some, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp [hx, findSome?_label L j hj]

/-- **A label's address**: the address of the first `.label l` directive. -/
theorem label_eq_addrOf {l : Label} {k : Nat}
    (h : Host.prog.findIdx? (· = .label l) = some k) :
    label l = Host.addrOf k := by
  have hlen : Host.exe.withAddresses.length = Host.prog.length := by
    have := congrArg List.length
      (Kraken.Executable.withAddresses_map_snd Host.exe.program Host.exe.startAddr)
    simpa [Host.exe, Kraken.Layout.apply] using this
  have hidx : Host.exe.withAddresses.findIdx? (·.directive = .label l) = some k := by
    rw [List.findIdx?_eq_some_iff_getElem] at h ⊢
    obtain ⟨hk, hkl, hpre⟩ := h
    refine ⟨hlen ▸ hk, ?_, fun j hj ↦ ?_⟩
    · have := withAddresses_directive k
      rw [List.getElem?_eq_getElem (hlen ▸ hk), List.getElem?_eq_getElem hk] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simpa [this] using hkl
    · have := withAddresses_directive j
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simpa [this] using hpre j hj
  show (Host.exe.withAddresses.findSome?
    (fun x ↦ if x.directive = .label l then some x.addr else none)).getD (-1) = _
  have := findSome?_label Host.exe.withAddresses k hidx
  rw [this, Kraken.Executable.getElem?_withAddresses_eq]
  have hk : k < Host.exe.program.length := by
    rw [List.findIdx?_eq_some_iff_getElem] at hidx
    have := hidx.1
    rw [hlen] at this
    simpa [Host.exe, Kraken.Layout.apply] using this
  rw [List.getElem?_eq_getElem hk]
  rfl

/-- A label of a placed function is at its directive's address. -/
theorem Placed.label {F : List Directive} {k : Nat} (h : Placed F k) {j : Nat} {l : Label}
    (hj : F[j]? = some (.label l)) : label l = Host.addrOf (k + j) := by
  obtain ⟨hjl, hF⟩ := List.getElem?_eq_some_iff.mp hj
  have := h.2 j hjl
  rw [hF] at this
  exact label_eq_addrOf this

end

end EthXmss.Model.X64
