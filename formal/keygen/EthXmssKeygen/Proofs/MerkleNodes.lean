module

public import EthXmssKeygen.Statements.Kernels
public import EthXmssKeygen.Proofs.Lanes

/-!
# The fused Merkle kernel

`xmss_merkle_nodes` hashes a level of the tree in batches of `W` nodes. Each lane of a batch holds
the whole one-block message of a node, built by shifts of the words of its parts.
-/

public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

private theorem exists_bytes20 {l : Spec.Bytes} (h : l.length = 20) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19,
      l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19] :=
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19], _ =>
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩

/-- The lanes of `xmss_merkle_nodes` hold the block `P ‖ address ‖ left ‖ right ‖ padding`. -/
private theorem merkle_lanes {P L R : Spec.Bytes} {p0 p1 p2 l0 l1 l2 r0 r1 r2 lv level j : ℕ}
    (hP : IsDigest P p0 p1 p2) (hL : IsDigest L l0 l1 l2) (hR : IsDigest R r0 r1 r2)
    {b0 b1 b2 b3 j0 j1 j2 j3 : UInt8}
    (hlevel : Spec.be 4 level = [b0, b1, b2, b3]) (hj : Spec.be 4 j = [j0, j1, j2, j3])
    (hlv : lv = b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 24 + b2.toNat * 2 ^ 32 + b3.toNat * 2 ^ 40)
    (v : ℕ → ℕ) (h0 : v 0 = p0) (h1 : v 1 = p1) (h2 : v 2 = p2) (h3 : v 3 = 2 * 2 ^ 40)
    (h4 : v 4 = lv ||| (j0.toNat <<< 48) % 2 ^ 64 ||| (j1.toNat <<< 56) % 2 ^ 64)
    (h5 : v 5 = j2.toNat ||| (j3.toNat <<< 8) % 2 ^ 64 ||| (l0 <<< 16) % 2 ^ 64)
    (h6 : v 6 = l0 >>> 48 ||| (l1 <<< 16) % 2 ^ 64)
    (h7 : v 7 = l1 >>> 48 ||| (l2 <<< 16) % 2 ^ 64 ||| (r0 <<< 48) % 2 ^ 64)
    (h8 : v 8 = r0 >>> 16 ||| (r1 <<< 48) % 2 ^ 64)
    (h9 : v 9 = r1 >>> 16 ||| (r2 <<< 48) % 2 ^ 64)
    (h10 : v 10 = r2 >>> 16 ||| (1 <<< 16) % 2 ^ 64) (h16 : v 16 = 128 * 2 ^ 56)
    (hz : ∀ i, 11 ≤ i → i < 25 → i ≠ 16 → v i = 0) (i : ℕ) (hi : i < 25) :
    v i = blockLane (P ++ Spec.adrs Spec.TREE 0 level j ++ (L ++ R)) i := by
  obtain ⟨hP, rfl, rfl, rfl⟩ := hP
  obtain ⟨hL, rfl, rfl, rfl⟩ := hL
  obtain ⟨hR, rfl, rfl, rfl⟩ := hR
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
    rfl⟩ := exists_bytes20 hP
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
    rfl⟩ := exists_bytes20 hL
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
    rfl⟩ := exists_bytes20 hR
  have hA : Spec.adrs Spec.TREE 0 level j =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, b0, b1, b2, b3, j0, j1, j2, j3] := by
    rw [Spec.adrs, hlevel, hj]; rfl
  rw [hA, blockLane, padBlock_eq _ _ (by simp)]
  clear hA hlevel hj hP hL hR
  have hb : ∀ b : UInt8, b.toNat < 256 := fun b => b.toNat_lt
  have hor : ∀ (a b k : ℕ), a < 2 ^ k → k ≤ 64 →
      a ||| (b <<< k) % 2 ^ 64 = a + 2 ^ k * (b % 2 ^ (64 - k)) := fun _ b _ => or_shiftLeft_mod b
  interval_cases i
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]
    change leNat [p16, p17, p18, p19] = leNat [p16, p17, p18, p19, 0, 0, 0, 0]
    simp
  · rw [h3]
    change _ = leNat [0, 0, 0, 0, 0, 2, 0, 0]
    simp
  · rw [h4, hlv]
    change _ = leNat [0, 0, b0, b1, b2, b3, j0, j1]
    have := hb b0; have := hb b1; have := hb b2; have := hb b3; have := hb j0
    have := hb j1
    simp only [leNat_cons, leNat_nil, UInt8.toNat_zero]
    rw [hor _ _ 48 (by omega) (by omega)]
    rw [hor _ _ 56 (by omega) (by omega)]
    omega
  · rw [h5]
    change _ ||| _ |||
      (leNat [l0, l1, l2, l3, l4, l5, l6, l7] <<< 16) % 2 ^ 64 =
      leNat [j2, j3, l0, l1, l2, l3, l4, l5]
    have := hb j2; have := hb j3; have := hb l0; have := hb l1; have := hb l2
    have := hb l3; have := hb l4; have := hb l5; have := hb l6; have := hb l7
    simp only [leNat_cons, leNat_nil]
    rw [hor _ _ 8 (by omega) (by omega)]
    rw [hor _ _ 16 (by omega) (by omega)]
    omega
  · rw [h6]
    change leNat [l0, l1, l2, l3, l4, l5, l6, l7] >>> 48 |||
      (leNat [l8, l9, l10, l11, l12, l13, l14, l15] <<< 16) % 2 ^ 64 =
      leNat [l6, l7, l8, l9, l10, l11, l12, l13]
    have := hb l0; have := hb l1; have := hb l10; have := hb l11; have := hb l12
    have := hb l13; have := hb l14; have := hb l15; have := hb l2; have := hb l3
    have := hb l4; have := hb l5; have := hb l6; have := hb l7; have := hb l8
    have := hb l9
    simp only [leNat_cons, leNat_nil]
    rw [hor _ _ 16 (by omega) (by omega)]
    omega
  · rw [h7]
    change leNat [l8, l9, l10, l11, l12, l13, l14, l15] >>> 48 |||
      (leNat [l16, l17, l18, l19] <<< 16) % 2 ^ 64 |||
      (leNat [r0, r1, r2, r3, r4, r5, r6, r7] <<< 48) % 2 ^ 64 =
      leNat [l14, l15, l16, l17, l18, l19, r0, r1]
    have := hb l10; have := hb l11; have := hb l12; have := hb l13; have := hb l14
    have := hb l15; have := hb l16; have := hb l17; have := hb l18; have := hb l19
    have := hb l8; have := hb l9; have := hb r0; have := hb r1; have := hb r2
    have := hb r3; have := hb r4; have := hb r5; have := hb r6; have := hb r7
    simp only [leNat_cons, leNat_nil]
    rw [hor _ _ 16 (by omega) (by omega)]
    rw [hor _ _ 48 (by omega) (by omega)]
    omega
  · rw [h8]
    change leNat [r0, r1, r2, r3, r4, r5, r6, r7] >>> 16 |||
      (leNat [r8, r9, r10, r11, r12, r13, r14, r15] <<< 48) % 2 ^ 64 =
      leNat [r2, r3, r4, r5, r6, r7, r8, r9]
    have := hb r0; have := hb r1; have := hb r10; have := hb r11; have := hb r12
    have := hb r13; have := hb r14; have := hb r15; have := hb r2; have := hb r3
    have := hb r4; have := hb r5; have := hb r6; have := hb r7; have := hb r8
    have := hb r9
    simp only [leNat_cons, leNat_nil]
    rw [hor _ _ 48 (by omega) (by omega)]
    omega
  · rw [h9]
    change leNat [r8, r9, r10, r11, r12, r13, r14, r15] >>> 16 |||
      (leNat [r16, r17, r18, r19] <<< 48) % 2 ^ 64 =
      leNat [r10, r11, r12, r13, r14, r15, r16, r17]
    have := hb r10; have := hb r11; have := hb r12; have := hb r13; have := hb r14
    have := hb r15; have := hb r16; have := hb r17; have := hb r18; have := hb r19
    have := hb r8; have := hb r9
    simp only [leNat_cons, leNat_nil]
    rw [hor _ _ 48 (by omega) (by omega)]
    omega
  · rw [h10]
    change leNat [r16, r17, r18, r19] >>> 16 ||| (1 <<< 16) % 2 ^ 64 =
      leNat [r18, r19, 1, 0, 0, 0, 0, 0]
    have := hb r16; have := hb r17; have := hb r18; have := hb r19
    simp only [leNat_cons, leNat_nil, UInt8.toNat_zero, UInt8.toNat_one]
    rw [hor _ _ 16 (by omega) (by omega)]
    omega
  · rw [hz 11 (by omega) hi (by omega)]; rfl
  · rw [hz 12 (by omega) hi (by omega)]; rfl
  · rw [hz 13 (by omega) hi (by omega)]; rfl
  · rw [hz 14 (by omega) hi (by omega)]; rfl
  · rw [hz 15 (by omega) hi (by omega)]; rfl
  · rw [h16]
    change _ = leNat [0, 0, 0, 0, 0, 0, 0, 128]
    simp
  · rw [hz 17 (by omega) hi (by omega)]; rfl
  · rw [hz 18 (by omega) hi (by omega)]; rfl
  · rw [hz 19 (by omega) hi (by omega)]; rfl
  · rw [hz 20 (by omega) hi (by omega)]; rfl
  · rw [hz 21 (by omega) hi (by omega)]; rfl
  · rw [hz 22 (by omega) hi (by omega)]; rfl
  · rw [hz 23 (by omega) hi (by omega)]; rfl
  · rw [hz 24 (by omega) hi (by omega)]; rfl

/-- The bytes of entry `k` of a buffer of digests. -/
private abbrev entry (l : List (Array Std.U8 20#usize)) (k : ℕ) : Spec.Bytes :=
  (digests l).getD k []

private theorem entry_eq {l : List (Array Std.U8 20#usize)} {k : ℕ} (h : k < l.length) :
    entry l k = bytes l[k].val := by
  simp [entry, digests, List.getD_eq_getElem?_getD, h]

private theorem entry_set (l : List (Array Std.U8 20#usize)) (n k : ℕ) (x : Array Std.U8 20#usize)
    (h : n < l.length) : entry (l.set n x) k = if k = n then bytes x.val else entry l k := by
  by_cases hk : k = n
  · subst hk
    rw [ite_eq_left rfl, entry_eq (by simpa using h), List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp [entry, digests, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

/-- The message of node `first + k` of the level, without the padding. -/
private abbrev nodeBlock (P : Spec.Bytes) (level first : ℕ)
    (children : List (Array Std.U8 20#usize)) (k : ℕ) : Spec.Bytes :=
  P ++ Spec.adrs Spec.TREE 0 level (first + k) ++
    (entry children (2 * k) ++ entry children (2 * k + 1))

/-- The word that holds the level in lane 4. -/
private def IsLevelWord (level lv : ℕ) : Prop :=
  ∃ b0 b1 b2 b3 : UInt8, Spec.be 4 level = [b0, b1, b2, b3] ∧
    lv = b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 24 + b2.toNat * 2 ^ 32 + b3.toNat * 2 ^ 40

private theorem bytes4 {a : Array Std.U8 4#usize} {l : Spec.Bytes} (h : bytes a.val = l) :
    l = [UInt8.ofBitVec a.val[0].bv, UInt8.ofBitVec a.val[1].bv, UInt8.ofBitVec a.val[2].bv,
      UInt8.ofBitVec a.val[3].bv] := by
  rw [← h]
  apply List.ext_getElem (by simp [bytes])
  intro n h1 h2
  simp only [List.length_cons, List.length_nil] at h2
  interval_cases n <;> simp [bytes]

/-- The twelve lanes that the kernel writes, and the ones it leaves. -/
private theorem written_lanes (l : List Std.U64) (hl : l.length = 25)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 : Std.U64) (m : List Std.U64)
    (hm : m = (((((((((((l.set 0 x0).set 1 x1).set 2 x2).set 3 x3).set 4 x4).set 5 x5).set 6
      x6).set 7 x7).set 8 x8).set 9 x9).set 10 x10).set 16 x16) :
    m[0]! = x0 ∧ m[1]! = x1 ∧ m[2]! = x2 ∧ m[3]! = x3 ∧ m[4]! = x4 ∧ m[5]! = x5 ∧ m[6]! = x6 ∧
      m[7]! = x7 ∧ m[8]! = x8 ∧ m[9]! = x9 ∧ m[10]! = x10 ∧ m[16]! = x16 ∧
      ∀ i, 11 ≤ i → i < 25 → i ≠ 16 → m[i]! = l[i]! := by
  subst hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h1 h2 h3 => ?_⟩
  on_goal 13 =>
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  all_goals simp [hl]

/-- The words that the kernel computes are the lanes of the message of its node. -/
private theorem written_block {P L R : Spec.Bytes} {level j : ℕ} {m : List Std.U64}
    {p0 p1 p2 l0 l1 l2 r0 r1 r2 lv i4 i7 i11 i17 i19 i21 i22 i24 i25 i27 i29 i30 i32 i33 i35 i37
      i39 : Std.U64} {x0 x1 x2 x3 i13 : Std.U8} {b0 b1 b2 b3 : UInt8}
    (hP : IsDigest P p0.val p1.val p2.val) (hL : IsDigest L l0.val l1.val l2.val)
    (hR : IsDigest R r0.val r1.val r2.val) (hlevel : Spec.be 4 level = [b0, b1, b2, b3])
    (hj : Spec.be 4 j = [UInt8.ofBitVec x0.bv, UInt8.ofBitVec x1.bv, UInt8.ofBitVec x2.bv,
      UInt8.ofBitVec x3.bv])
    (hlv : lv.val = b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 24 + b2.toNat * 2 ^ 32 + b3.toNat * 2 ^ 40)
    (e0 : m[0]! = p0) (e1 : m[1]! = p1) (e2 : m[2]! = p2) (e3 : m[3]! = i4)
    (e4 : m[4]! = lv ||| i7 ||| i11)
    (e5 : m[5]! = core.convert.num.FromU64U8.from i13 ||| i17 ||| i19) (e6 : m[6]! = i21 ||| i22)
    (e7 : m[7]! = i24 ||| i25 ||| i27) (e8 : m[8]! = i29 ||| i30) (e9 : m[9]! = i32 ||| i33)
    (e10 : m[10]! = i35 ||| i37) (e16 : m[16]! = i39)
    (ez : ∀ i, 11 ≤ i → i < 25 → i ≠ 16 → (m[i]!).val = 0)
    (h4 : i4.val = (UScalar.cast .U64 xmss.primitives.ADRS_TREE).val <<< 40 % U64.size)
    (h7 : i7.val = (core.convert.num.FromU64U8.from x0).val <<< 48 % U64.size)
    (h11 : i11.val = (core.convert.num.FromU64U8.from x1).val <<< 56 % U64.size)
    (h13 : i13 = x2)
    (h17 : i17.val = (core.convert.num.FromU64U8.from x3).val <<< 8 % U64.size)
    (h19 : i19.val = l0.val <<< 16 % U64.size) (h21 : i21.val = l0.val >>> 48)
    (h22 : i22.val = l1.val <<< 16 % U64.size) (h24 : i24.val = l1.val >>> 48)
    (h25 : i25.val = l2.val <<< 16 % U64.size) (h27 : i27.val = r0.val <<< 48 % U64.size)
    (h29 : i29.val = r0.val >>> 16) (h30 : i30.val = r1.val <<< 48 % U64.size)
    (h32 : i32.val = r1.val >>> 16) (h33 : i33.val = r2.val <<< 48 % U64.size)
    (h35 : i35.val = r2.val >>> 16)
    (h37 : i37.val = (core.convert.num.FromU64U8.from keccak.simd.KECCAK_PAD).val <<< 16 % U64.size)
    (h39 : i39.val = (UScalar.cast .U64 keccak.simd.PAD_LAST).val <<< 56 % U64.size)
    (i : ℕ) (hi : i < 25) :
    (m[i]!).val = blockLane (P ++ Spec.adrs Spec.TREE 0 level j ++ (L ++ R)) i := by
  have hs : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hu : ∀ x : Std.U8, (UInt8.ofBitVec x.bv).toNat = x.val := fun _ => rfl
  rw [hs] at h4 h7 h11 h17 h19 h22 h25 h27 h30 h33 h37 h39
  rw [core.convert.num.FromU64U8.from_val_eq] at h7 h11 h17 h37
  subst h13
  exact merkle_lanes hP hL hR hlevel hj hlv (fun k => (m[k]!).val)
    (by simp only [e0]) (by simp only [e1]) (by simp only [e2])
    (by simp only [e3, h4]; simp [xmss.primitives.ADRS_TREE])
    (by simp only [e4, UScalar.val_or, h7, h11, hu])
    (by simp only [e5, UScalar.val_or, h17, h19, hu, core.convert.num.FromU64U8.from_val_eq])
    (by simp only [e6, UScalar.val_or, h21, h22])
    (by simp only [e7, UScalar.val_or, h24, h25, h27])
    (by simp only [e8, UScalar.val_or, h29, h30])
    (by simp only [e9, UScalar.val_or, h32, h33])
    (by simp only [e10, UScalar.val_or, h35, h37]; simp [keccak.simd.KECCAK_PAD])
    (by simp only [e16, h39]; simp [keccak.simd.PAD_LAST])
    ez i hi

/-- The fill loop writes the padded message of each remaining node in its lane. -/
private theorem fill_loop_spec {W : Std.Usize} {P : Spec.Bytes} {level : ℕ}
    (r : core.ops.range.Range Std.Usize) (first : Std.U32)
    (children : Slice (Array Std.U8 20#usize)) (states : Array (Array Std.U64 25#usize) W)
    (p0 p1 p2 lv : Std.U64) (base : Std.Usize) (hP : IsDigest P p0.val p1.val p2.val)
    (hlv : IsLevelWord level lv.val) (hr : r.end.val ≤ W.val)
    (hb : first.val + base.val + r.end.val ≤ 2 ^ 32)
    (hc : 2 * (base.val + r.end.val) ≤ children.val.length)
    (hz : ∀ i, r.start.val ≤ i → i < r.end.val → ∀ k, k < 25 → ((states.val[i]!).val[k]!).val = 0) :
    WP.spec (xmss.fused.xmss_merkle_nodes_with_loop0_loop0 r first children states p0 p1 p2 lv base)
      fun s' => ∀ i, i < r.end.val → if r.start.val ≤ i then ∀ k, k < 25 →
          ((s'.val[i]!).val[k]!).val =
            blockLane (nodeBlock P level first.val children.val (base.val + i)) k
        else s'.val[i]! = states.val[i]! := by
  unfold xmss.fused.xmss_merkle_nodes_with_loop0_loop0
  by_cases hlt : r.start.val < r.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec r hlt)
    rintro ⟨o, r'⟩ ⟨rfl, h1, h2⟩
    dsimp only
    have hlr : r.start.val < W.val := by omega
    have hsl : states.val.length = W.val := by simp
    step as ⟨idx, hidx⟩
    step as ⟨i, hi⟩
    have hi' : i.val = idx.val := by
      rw [hi]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    step as ⟨jw, hjw⟩
    step as ⟨jb, hjb⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, ha⟩
    have ⟨l0, l1, l2, hl, hl'⟩ := read_digest20_spec a
    rw [hl, Std.bind_ok]
    step as ⟨i3, hi3⟩
    step as ⟨a1, ha1⟩
    have ⟨r0, r1, r2, hr0, hr'⟩ := read_digest20_spec a1
    rw [hr0, Std.bind_ok]
    unfold xmss.fused.ADRS_TREE_LANE3 keccak.simd.PAD_LAST_LANE
    simp only [lift, Std.bind_ok]
    step*
    case hz =>
      intro k hk1 hk2
      rw [index_mut_back_post, Array.set_val_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
      exact hz k (by omega) (by rw [h2] at hk2; exact hk2)
    have hstl : st.val.length = 25 := by simp
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e16, ez⟩ :=
      written_lanes st.val hstl _ _ _ _ _ _ _ _ _ _ _ _ a2.val (by
        rw [a2_post, st11_post, st10_post, st9_post, st8_post, st7_post, st6_post, st5_post,
          st4_post, st3_post, st2_post, st1_post]
        simp only [Array.set_val_eq]
        rfl)
    obtain ⟨b0, b1, b2, b3, hbl, hlv⟩ := hlv
    have hj4 := bytes4 (a := jb) (l := Spec.be 4 jw.val) (by
      rw [← bytes_to_be_bytes, hjb]; simp [core.num.U32.to_be_bytes])
    have hzst : ∀ k, k < 25 → (st.val[k]!).val = 0 := by
      have := hz r.start.val le_rfl hlt
      rwa [getElem!_pos states.val r.start.val (by omega), ← st_post] at this
    have hlanes := written_block hP hl' hr' hbl hj4 hlv e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e16
      (fun k hk1 hk2 hk3 => by rw [ez k hk1 hk2 hk3, hzst k hk2])
      i4_post (i5_post ▸ i7_post) (i9_post ▸ i11_post) i13_post (i15_post ▸ i17_post) i19_post
      i21_post i22_post i24_post i25_post i27_post i29_post i30_post i32_post i33_post i35_post
      i37_post i39_post
    have hk := s'_post i (by rw [h2]; exact i_post)
    rw [index_mut_back_post, Array.set_val_eq, List.getElem!_eq_getElem?_getD (l := List.set _ _ _)]
      at hk
    by_cases hir : r.start.val = i
    · subst hir
      rw [ite_eq_right (by omega), List.getElem?_set_self (by omega), Option.getD_some] at hk
      rw [ite_eq_left le_rfl, hk]
      intro k hk25
      rw [hlanes k hk25, nodeBlock, entry_eq (by omega), entry_eq (by omega)]
      simp only [ha, ha1, hi3, hi2, hidx, hjw, hi']
    · rw [List.getElem?_set_ne hir, ← List.getElem!_eq_getElem?_getD] at hk
      by_cases h3 : r.start.val ≤ i
      · rw [ite_eq_left (by omega)] at hk
        rwa [ite_eq_left h3]
      · rw [ite_eq_right (by omega)] at hk
        rwa [ite_eq_right h3]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
    rintro ⟨o, r'⟩ ⟨rfl, rfl⟩
    refine (WP.spec_ok _).mpr fun i hi => ?_
    rw [ite_eq_right (by omega)]
termination_by r.end.val - r.start.val
decreasing_by rw [h1, h2]; omega

/-- The write loop puts the first 20 bytes of each remaining lane in its entry of the output. -/
private theorem write_loop_spec {W : Std.Usize} (D : ℕ → Spec.Bytes)
    (r : core.ops.range.Range Std.Usize) (out : Slice (Array Std.U8 20#usize))
    (states : Array (Array Std.U64 25#usize) W) (base : Std.Usize) (hr : r.end.val ≤ W.val)
    (ho : base.val + r.end.val ≤ out.val.length)
    (hD : ∀ i, i < r.end.val → IsDigest (D (base.val + i)) ((states.val[i]!).val[0]!).val
      ((states.val[i]!).val[1]!).val (((states.val[i]!).val[2]!).val % 2 ^ 32)) :
    WP.spec (xmss.fused.xmss_merkle_nodes_with_loop0_loop1 r out states base) fun out' =>
      out'.val.length = out.val.length ∧ ∀ i, entry out'.val i =
        if base.val + r.start.val ≤ i ∧ i < base.val + r.end.val then D i else entry out.val i := by
  unfold xmss.fused.xmss_merkle_nodes_with_loop0_loop1
  by_cases hlt : r.start.val < r.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec r hlt)
    rintro ⟨o, r'⟩ ⟨rfl, h1, h2⟩
    dsimp only
    have hlr : r.start.val < W.val := by omega
    have hsl : states.val.length = W.val := by simp
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    step as ⟨a1, back, ha1, hback⟩
    obtain ⟨d, hd, hd'⟩ := write_digest20_spec a a1
    rw [hd, Std.bind_ok, hback]
    have hdD : bytes d.val = D (base.val + r.start.val) := by
      refine hd'.unique ?_
      have := hD r.start.val hlt
      rwa [getElem!_pos states.val r.start.val (by omega), ← ha] at this
    have hi' : i.val < out.val.length := by omega
    have hset : (out.set i d).val = out.val.set i.val d := by simp
    apply WP.spec_mono (write_loop_spec D r' (out.set i d) states base (by rw [h2]; exact hr)
      (by rw [h2, hset, List.length_set]; exact ho) (by rw [h2]; exact hD))
    intro out' ⟨g1, g2⟩
    refine ⟨by rw [g1, hset, List.length_set], fun k => ?_⟩
    rw [g2 k, h1, h2, hset, entry_set _ _ _ _ hi', hdD]
    by_cases hk : k = i.val
    · rw [ite_eq_right (by omega), ite_eq_left hk, ite_eq_left (by omega), hk, hi]
    · rw [ite_eq_right hk]
      by_cases hk2 : base.val + r.start.val ≤ k ∧ k < base.val + r.end.val
      · rw [ite_eq_left hk2, ite_eq_left (by omega)]
      · rw [ite_eq_right hk2, ite_eq_right (by omega)]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
    rintro ⟨o, r'⟩ ⟨rfl, rfl⟩
    refine (WP.spec_ok _).mpr ⟨rfl, fun i => ?_⟩
    rw [ite_eq_right (by omega)]
termination_by r.end.val - r.start.val
decreasing_by rw [h1, h2]; omega

private theorem clone_zero :
    WP.spec ((core.clone.CloneArray 25#usize core.clone.CloneU64).clone
      (Array.repeat 25#usize 0#u64)) fun v => v = Array.repeat 25#usize 0#u64 := by
  step*

/-- The batches fill every entry of the output from `base` on. -/
private theorem batch_loop_spec {π : Oracle} (hπ : π.IsKeccak) (h : KeccakF) {W : Std.Usize}
    (hW : 1 ≤ W.val) {P : Spec.Bytes} {level : ℕ} (hPl : P.length = 20) (first : Std.U32)
    (children out : Slice (Array Std.U8 20#usize)) (states : Array (Array Std.U64 25#usize) W)
    (width p0 p1 p2 lv : _) (base : Std.Usize) (hw : width = W)
    (hP : IsDigest P p0.val p1.val p2.val) (hlv : IsLevelWord level lv.val)
    (hc : children.val.length = 2 * out.val.length) (hf : first.val + out.val.length ≤ 2 ^ 32)
    (hb : base.val ≤ out.val.length) :
    WP.spec (xmss.fused.xmss_merkle_nodes_with_loop0 first children out states width p0 p1 p2 lv
      base) fun out' => out'.val.length = out.val.length ∧ ∀ i, i < out.val.length →
        entry out'.val i = if base.val ≤ i then run π (Spec.treeNode P level (first.val + i)
          (entry children.val (2 * i) ++ entry children.val (2 * i + 1))) else entry out.val i := by
  unfold xmss.fused.xmss_merkle_nodes_with_loop0
  have hlen : (Slice.len out).val = out.val.length := by simp
  by_cases hlt : base.val < out.val.length
  · rw [ite_eq_left (by scalar_tac)]
    step as ⟨i2, hi2⟩
    step as ⟨batch, hbatch⟩
    step as ⟨s, back, hs, hback⟩
    apply WP.spec_bind (core.slice.Slice.fill.spec _ s _ clone_zero)
    intro s1 ⟨hs1, hs1'⟩
    have hbv : batch.val = min (out.val.length - base.val) W.val := by
      rw [hbatch, hw]
      simp only [core.cmp.impls.OrdUsize.min]
      split <;> scalar_tac
    have hsl : s.length = W.val := by simp [Slice.length, hs]
    have hst : (back s1).val = List.replicate W.val (Array.repeat 25#usize 0#u64) := by
      rw [hback, ← hsl, ← hs1']
      exact Array.from_slice_val _ _ (by rw [hs1', List.length_replicate, hsl])
    have hr : (base.val + batch.val ≤ out.val.length) := by omega
    apply WP.spec_bind (fill_loop_spec { start := 0#usize, «end» := batch } first children _ p0 p1
      p2 lv base hP hlv (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (fun i _ hi k hk => by
        have hi : i < W.val := by dsimp only at hi; omega
        rw [hst, getElem!_pos (List.replicate W.val (Array.repeat 25#usize 0#u64)) i
          (by simpa using hi), List.getElem_replicate]
        have h25 : (Array.repeat 25#usize 0#u64).val = List.replicate 25 0#u64 := by
          simp [Array.repeat]
        rw [h25, getElem!_pos _ _ (by simpa using hk), List.getElem_replicate]
        rfl))
    intro st2 hst2
    obtain ⟨st3, h3, hst3⟩ := par_f1600_spec h st2
    rw [h3, Std.bind_ok]
    apply WP.spec_bind (write_loop_spec (fun k => run π (Spec.treeNode P level (first.val + k)
      (entry children.val (2 * k) ++ entry children.val (2 * k + 1))))
      { start := 0#usize, «end» := batch } out st3 base (by dsimp only; omega)
      (by dsimp only; omega) (fun i hi => by
        have hi : i < batch.val := hi
        have hb2 := hst2 i hi
        rw [ite_eq_left (by simp)] at hb2
        refine th_of_blockLane hπ _ _ _ ?_ _ _ hb2 (hst3 i (by omega))
        have ha : (Spec.adrs Spec.TREE 0 level (first.val + (base.val + i))).length = 22 := by
          simp [Spec.adrs, Spec.be]
        rw [entry_eq (by omega), entry_eq (by omega)]
        simp only [List.length_append, hPl, ha, bytes_length, Array.property]
        decide))
    intro out1 ⟨ho1, ho2⟩
    step as ⟨base1, hbase1⟩
    apply WP.spec_mono (batch_loop_spec hπ h hW hPl first children out1 st3 width p0 p1 p2 lv base1
      hw hP hlv (by rw [ho1]; exact hc) (by rw [ho1]; exact hf) (by omega))
    intro out' ⟨g1, g2⟩
    refine ⟨g1.trans ho1, fun i hi => ?_⟩
    rw [g2 i (by omega), ho2 i]
    dsimp only
    by_cases hi1 : base.val ≤ i
    · rw [ite_eq_left hi1]
      by_cases hi2 : base1.val ≤ i
      · rw [ite_eq_left hi2]
      · rw [ite_eq_right hi2, ite_eq_left (by simp; omega)]
    · rw [ite_eq_right hi1, ite_eq_right (by omega), ite_eq_right (by simp; omega)]
  · rw [ite_eq_right (by scalar_tac)]
    refine (WP.spec_ok _).mpr ⟨rfl, fun i hi => ?_⟩
    rw [ite_eq_right (by omega)]
termination_by out.val.length - base.val
decreasing_by rw [ho1]; omega

/-- The shifts of the bytes of the level assemble its part of lane 4. -/
private theorem level_word {level : ℕ} {x0 x1 x2 x3 : Std.U8} {i2 i5 i9 i13 : Std.U64}
    (h : Spec.be 4 level = [UInt8.ofBitVec x0.bv, UInt8.ofBitVec x1.bv, UInt8.ofBitVec x2.bv,
      UInt8.ofBitVec x3.bv])
    (h2 : i2.val = (core.convert.num.FromU64U8.from x0).val <<< 16 % U64.size)
    (h5 : i5.val = (core.convert.num.FromU64U8.from x1).val <<< 24 % U64.size)
    (h9 : i9.val = (core.convert.num.FromU64U8.from x2).val <<< 32 % U64.size)
    (h13 : i13.val = (core.convert.num.FromU64U8.from x3).val <<< 40 % U64.size) :
    IsLevelWord level (i2 ||| i5 ||| i9 ||| i13).val := by
  refine ⟨_, _, _, _, h, ?_⟩
  have hs : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hu : ∀ x : Std.U8, (UInt8.ofBitVec x.bv).toNat = x.val := fun _ => rfl
  have hb : ∀ x : Std.U8, x.val < 256 := fun x => x.bv.isLt
  have := hb x0; have := hb x1; have := hb x2; have := hb x3
  rw [hs, core.convert.num.FromU64U8.from_val_eq] at h2 h5 h9 h13
  simp only [UScalar.val_or, h2, h5, h9, h13, hu]
  rw [or_shiftLeft_mod (k := 24) _ (by omega) (by omega),
    or_shiftLeft_mod (k := 32) _ (by omega) (by omega),
    or_shiftLeft_mod (k := 40) _ (by omega) (by omega)]
  omega

/-- `xmss_merkle_nodes` computes the nodes of a level from their children. -/
theorem merkleNodes {π : Oracle} (hπ : π.IsKeccak) (h : KeccakF) : MerkleNodes π := by
  intro W P level first children out hW hc hf
  apply exists_of_spec
  have hlen : (Slice.len out).val = out.val.length := by simp
  have hclen : (Slice.len children).val = children.val.length := by simp
  have hext : ∀ out' : Slice (Array Std.U8 20#usize), out'.val.length = out.val.length →
      (∀ i, i < out.val.length → entry out'.val i = run π (Spec.treeNode (bytes P.val) level.val
        (first.val + i) (entry children.val (2 * i) ++ entry children.val (2 * i + 1)))) →
      digests out'.val = (List.range out.val.length).map fun i =>
        run π (Spec.treeNode (bytes P.val) level.val (first.val + i)
          (entry children.val (2 * i) ++ entry children.val (2 * i + 1))) := by
    intro out' h1 h2
    apply List.ext_getElem (by simp [digests, h1])
    intro i hi1 hi2
    have hi : i < out.val.length := by simpa using hi2
    rw [List.getElem_map, List.getElem_range, ← h2 i hi, entry_eq (by omega)]
    simp [digests]
  unfold xmss.fused.xmss_merkle_nodes
  step as ⟨n, hn⟩
  step
  step as ⟨b, hb⟩
  split
  · rename_i hbt
    have h0 : out.val.length = 0 := by
      rw [hb] at hbt
      simpa [core.slice.Slice.is_empty] using hbt
    exact (WP.spec_ok _).mpr (hext out rfl fun i hi => by omega)
  · unfold xmss.fused.xmss_merkle_nodes_with
    obtain ⟨p0, p1, p2, hp, hP⟩ := unpack_pp_spec P
    simp only [lift, Std.bind_ok, hp]
    step*
    have hlv := level_word (bytes4 (bytes_to_be_bytes level)) (i_post ▸ i2_post)
      (i3_post ▸ i5_post) (i7_post ▸ i9_post) (i11_post ▸ i13_post)
    apply WP.spec_mono (batch_loop_spec hπ h hW (by simp [bytes]) first children out _ _ p0 p1 p2 _
      0#usize (by scalar_tac) hP hlv hc hf (by simp))
    intro out' ⟨g1, g2⟩
    refine hext out' g1 fun i hi => ?_
    rw [g2 i hi, ite_eq_left (by simp)]

end EthXmssKeygen
