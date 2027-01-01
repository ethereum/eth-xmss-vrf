module

public import EthXmssKeygen.Proofs.WotsLeavesPush

/-!
# The first states of a batch

The kernel writes the message of SHAKE256, and the start of the public key's message, straight into
the lanes of two zero states.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen.Wots

variable {W : Std.Usize}

/-- `unpack_seed` returns the four words of the seed. -/
theorem unpack_seed_spec (S : Array Std.U8 32#usize) :
    ∃ s, xmss.fused.unpack_seed S = ok s ∧ leNat (bytes S.val) =
      (s.val[0]!).val + 2 ^ 64 * (s.val[1]!).val + 2 ^ 128 * (s.val[2]!).val +
        2 ^ 192 * (s.val[3]!).val := by
  obtain ⟨s0, a0, h0, k0, v0⟩ := index_try_from S 0#usize 8#usize 8#usize (by simp) (by simp)
  obtain ⟨s1, a1, h1, k1, v1⟩ := index_try_from S 8#usize 16#usize 8#usize (by simp) (by simp)
  obtain ⟨s2, a2, h2, k2, v2⟩ := index_try_from S 16#usize 24#usize 8#usize (by simp) (by simp)
  obtain ⟨s3, a3, h3, k3, v3⟩ := index_try_from S 24#usize 32#usize 8#usize (by simp) (by simp)
  refine ⟨_, by
    simp only [xmss.fused.unpack_seed, h0, k0, h1, k1, h2, k2, h3, k3, core.result.Result.unwrap,
      Std.bind_ok, lift]
    rfl, ?_⟩
  have hl := leNat_lt (bytes S.val)
  rw [bytes_length, show S.val.length = 32 by simp] at hl
  have e0 := U64_from_le_val a0
  have e1 := U64_from_le_val a1
  have e2 := U64_from_le_val a2
  have e3 := U64_from_le_val a3
  rw [v0, leNat_part] at e0
  rw [v1, leNat_part] at e1
  rw [v2, leNat_part] at e2
  rw [v3, leNat_part] at e3
  change _ = (core.num.U64.from_le_bytes a0).val + 2 ^ 64 * (core.num.U64.from_le_bytes a1).val +
    2 ^ 128 * (core.num.U64.from_le_bytes a2).val + 2 ^ 192 * (core.num.U64.from_le_bytes a3).val
  rw [e0, e1, e2, e3]
  simp only [UScalar.ofNatCore_val_eq]
  omega

/-! ### The address words -/

private theorem to_be_bytes_get (e : Std.U32) (k : ℕ) (hk : k < 4) :
    ((core.num.U32.to_be_bytes e).val[k]!).val = e.val / 2 ^ (8 * (3 - k)) % 256 := by
  have h := bytes_to_be_bytes e
  have hl : (core.num.U32.to_be_bytes e).val.length = 4 := by simp
  have h1 : ((bytes (core.num.U32.to_be_bytes e).val).getD k 0).toNat =
      ((core.num.U32.to_be_bytes e).val[k]!).val := by
    rw [getElem!_pos _ _ (by omega), List.getD_eq_getElem _ _ (by rw [bytes_length]; omega)]
    simp only [bytes, List.getElem_map]
    rfl
  rw [← h1, h, be_four]
  interval_cases k <;> simp

/-- The bytes 24 to 31 of a message, without the type. -/
private def l3w (e : Std.U32) : Std.U64 :=
  shl (core.convert.num.FromU64U8.from ((core.num.U32.to_be_bytes e).val[0]!)) 48 |||
    shl (core.convert.num.FromU64U8.from ((core.num.U32.to_be_bytes e).val[1]!)) 56

/-- The bytes 32 to 39 of a message, without the chain. -/
private def l4w (e : Std.U32) : Std.U64 :=
  core.convert.num.FromU64U8.from ((core.num.U32.to_be_bytes e).val[2]!) |||
    shl (core.convert.num.FromU64U8.from ((core.num.U32.to_be_bytes e).val[3]!)) 8

theorem fromU64U8_val (b : Std.U8) : (core.convert.num.FromU64U8.from b).val = b.val := by simp

private theorem l3w_val (e : Std.U32) : (l3w e).val = rev e.val % 2 ^ 16 * 2 ^ 48 := by
  have h0 : _ = e.val / 2 ^ 24 % 256 := to_be_bytes_get e 0 (by omega)
  have h1 : _ = e.val / 2 ^ 16 % 256 := to_be_bytes_get e 1 (by omega)
  rw [l3w, or_val, shl_val, shl_val, fromU64U8_val, fromU64U8_val, h0, h1,
    or_add (k := 56) (by omega) (by omega), rev_eq]
  have g0 := Nat.mod_lt (e.val / 2 ^ 24) (show 256 > 0 by omega)
  have g1 := Nat.mod_lt (e.val / 2 ^ 16) (show 256 > 0 by omega)
  have g2 := Nat.mod_lt (e.val / 2 ^ 8) (show 256 > 0 by omega)
  have g3 := Nat.mod_lt e.val (show 256 > 0 by omega)
  generalize e.val / 2 ^ 24 % 256 = b0 at *
  generalize e.val / 2 ^ 16 % 256 = b1 at *
  generalize e.val / 2 ^ 8 % 256 = b2 at *
  generalize e.val % 256 = b3 at *
  omega

private theorem l4w_val (e : Std.U32) : (l4w e).val = rev e.val / 2 ^ 16 := by
  have h2 : _ = e.val / 2 ^ 8 % 256 := to_be_bytes_get e 2 (by omega)
  have h3 : _ = e.val % 256 := (to_be_bytes_get e 3 (by omega)).trans (by simp)
  rw [l4w, or_val, shl_val, fromU64U8_val, fromU64U8_val, h2, h3,
    or_add (k := 8) (by omega) (by omega), rev_eq]
  have g0 := Nat.mod_lt (e.val / 2 ^ 24) (show 256 > 0 by omega)
  have g1 := Nat.mod_lt (e.val / 2 ^ 16) (show 256 > 0 by omega)
  have g2 := Nat.mod_lt (e.val / 2 ^ 8) (show 256 > 0 by omega)
  have g3 := Nat.mod_lt e.val (show 256 > 0 by omega)
  generalize e.val / 2 ^ 24 % 256 = b0 at *
  generalize e.val / 2 ^ 16 % 256 = b1 at *
  generalize e.val / 2 ^ 8 % 256 = b2 at *
  generalize e.val % 256 = b3 at *
  omega

/-! ### The words of the two messages -/

/-- A state that holds the words of a message is the zero state with the message XORed in. -/
private theorem lanes_of_words (st : St) (x : Spec.Bytes)
    (h : ∀ k, k < 25 → (st.val[k]!).val = word x k) :
    lanes st = xorWords (Vector.replicate 25 0) x := by
  apply state_ext; intro j hj
  apply UInt64.toNat_inj.1
  have hw : word x j < 2 ^ 64 := by rw [word_eq]; exact Nat.mod_lt _ (by norm_num)
  rw [lane_lanes_toNat _ _ hj, h j hj, xorWords, lane_ofFn, dite_eq_left hj, lane_zero j hj,
    UInt64.zero_xor, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw]

/-- The padded message of SHAKE256. -/
def shakeMsg (P S : Spec.Bytes) (e : ℕ) : Spec.Bytes :=
  P ++ Spec.adrs Spec.WOTS_PRF e ++ S ++ padding Keccak.shakePadFirst 74

private theorem shakeMsg_word {P S : Spec.Bytes} {p0 p1 p2 s0 s1 s2 s3 : ℕ} (e : ℕ)
    (hP : IsDigest P p0 p1 p2) (hS : S.length = 32) (h0 : s0 < 2 ^ 64) (h1 : s1 < 2 ^ 64)
    (h2 : s2 < 2 ^ 64) (h3 : s3 < 2 ^ 64)
    (hs : leNat S = s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3) (k : ℕ) (hk : k < 25) :
    word (shakeMsg P S e) k =
      if k = 16 then 2 ^ 63 else if k = 9 then s3 / 2 ^ 48 + 31 * 2 ^ 16 else
      if k = 8 then s2 / 2 ^ 48 + s3 * 2 ^ 16 % 2 ^ 64 else
      if k = 7 then s1 / 2 ^ 48 + s2 * 2 ^ 16 % 2 ^ 64 else
      if k = 6 then s0 / 2 ^ 48 + s1 * 2 ^ 16 % 2 ^ 64 else
      if k = 5 then s0 * 2 ^ 16 % 2 ^ 64 else if k = 4 then rev e / 2 ^ 16 else
      if k = 3 then 5 * 2 ^ 40 + rev e % 2 ^ 16 * 2 ^ 48 else
      if k = 2 then p2 else if k = 1 then p1 else if k = 0 then p0 else 0 := by
  obtain ⟨hPl, hp0, hp1, hp2, hPn⟩ := isDigest_iff.1 hP
  have hre := rev_lt e
  have hr0 : rev 0 = 0 := by simp [rev_eq]
  have hN : leNat (shakeMsg P S e) = p0 + 2 ^ 64 * p1 + 2 ^ 128 * p2 + 2 ^ 232 * 5 +
      2 ^ 240 * rev e + 2 ^ 336 * s0 + 2 ^ 400 * s1 + 2 ^ 464 * s2 + 2 ^ 528 * s3 +
        2 ^ 592 * 31 + 2 ^ 1087 := by
    rw [shakeMsg, leNat_append, leNat_append, leNat_append,
      leNat_adrs _ _ _ _ (by norm_num [Spec.WOTS_PRF]), leNat_padding _ _ (by norm_num), hPn, hs,
      hr0]
    simp only [List.length_append, hPl, adrs_length, hS, Spec.WOTS_PRF, Keccak.shakePadFirst,
      UInt8.toNat_ofNat]
    omega
  rw [word_eq, hN]
  generalize rev e = r at *
  interval_cases k <;> simp +decide only [↓reduceIte] <;> omega

/-- The start of the message of the public key. -/
private theorem pkMsg_word {P : Spec.Bytes} {p0 p1 p2 : ℕ} (e : ℕ)
    (hP : IsDigest P p0 p1 p2) (k : ℕ) (hk : k < 25) :
    word (P ++ Spec.adrs Spec.WOTS_PK e) k =
      if k = 4 then rev e / 2 ^ 16 else
      if k = 3 then 2 ^ 40 + rev e % 2 ^ 16 * 2 ^ 48 else
      if k = 2 then p2 else if k = 1 then p1 else if k = 0 then p0 else 0 := by
  obtain ⟨hPl, hp0, hp1, hp2, hPn⟩ := isDigest_iff.1 hP
  have hre := rev_lt e
  have hr0 : rev 0 = 0 := by simp [rev_eq]
  have hN : leNat (P ++ Spec.adrs Spec.WOTS_PK e) = p0 + 2 ^ 64 * p1 + 2 ^ 128 * p2 + 2 ^ 232 +
      2 ^ 240 * rev e := by
    rw [leNat_append, leNat_adrs _ _ _ _ (by norm_num [Spec.WOTS_PK]), hPn, hPl, hr0]
    simp only [Spec.WOTS_PK]
    omega
  rw [word_eq, hN]
  generalize rev e = r at *
  interval_cases k <;> simp +decide only [↓reduceIte] <;> omega

/-! ### The loop over the lanes -/

/-- The zero state. -/
def zeroSt : St := Array.repeat 25#usize 0#u64

/-- The state that the kernel fills for SHAKE256. -/
private def shakeSt (p0 p1 p2 l3 l4 a5 a6 a7 a8 a9 : Std.U64) : St :=
  ((((((((((zeroSt.set 0#usize p0).set 1#usize p1).set 2#usize p2).set 3#usize l3).set
    4#usize l4).set 5#usize a5).set 6#usize a6).set 7#usize a7).set 8#usize a8).set
      9#usize a9).set 16#usize 9223372036854775808#u64

/-- The state that the kernel fills for the public key. -/
private def pkSt (p0 p1 p2 l3 l4 : Std.U64) : St :=
  (((zeroSt.set 0#usize p0).set 1#usize p1).set 2#usize p2).set 3#usize l3 |>.set 4#usize l4

private theorem shakeSt_val (p0 p1 p2 l3 l4 a5 a6 a7 a8 a9 : Std.U64) (k : ℕ) :
    ((shakeSt p0 p1 p2 l3 l4 a5 a6 a7 a8 a9).val[k]!).val =
      if k = 16 then 2 ^ 63 else if k = 9 then a9.val else if k = 8 then a8.val else
      if k = 7 then a7.val else if k = 6 then a6.val else if k = 5 then a5.val else
      if k = 4 then l4.val else if k = 3 then l3.val else if k = 2 then p2.val else
      if k = 1 then p1.val else if k = 0 then p0.val else 0 := by
  rw [shakeSt, set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp),
    set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp),
    set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp),
    set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp)]
  simp only [apply_ite UScalar.val, zeroSt, zero_get]
  rfl

private theorem pkSt_val (p0 p1 p2 l3 l4 : Std.U64) (k : ℕ) :
    ((pkSt p0 p1 p2 l3 l4).val[k]!).val =
      if k = 4 then l4.val else if k = 3 then l3.val else if k = 2 then p2.val else
      if k = 1 then p1.val else if k = 0 then p0.val else 0 := by
  rw [pkSt, set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp),
    set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp)]
  simp only [apply_ite UScalar.val, zeroSt, zero_get]
  rfl

/-- The five words that hold the seed and the first padding byte of SHAKE256. -/
def IsPrf (S : Spec.Bytes) (pl : Array Std.U64 5#usize) : Prop :=
  ∃ s0 s1 s2 s3 : ℕ, s0 < 2 ^ 64 ∧ s1 < 2 ^ 64 ∧ s2 < 2 ^ 64 ∧ s3 < 2 ^ 64 ∧
    leNat S = s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 ∧
    (pl.val[0]!).val = s0 * 2 ^ 16 % 2 ^ 64 ∧
    (pl.val[1]!).val = s0 / 2 ^ 48 + s1 * 2 ^ 16 % 2 ^ 64 ∧
    (pl.val[2]!).val = s1 / 2 ^ 48 + s2 * 2 ^ 16 % 2 ^ 64 ∧
    (pl.val[3]!).val = s2 / 2 ^ 48 + s3 * 2 ^ 16 % 2 ^ 64 ∧
    (pl.val[4]!).val = s3 / 2 ^ 48 + 31 * 2 ^ 16

/-- The states and the address words of one lane, for the one-time key at index `e`. -/
def LaneOk (P S : Spec.Bytes) (e : ℕ) (a c : St) (l3 l4 : Std.U64) : Prop :=
  lanes a = xorWords (Vector.replicate 25 0) (shakeMsg P S e) ∧
    lanes c = xorWords (Vector.replicate 25 0) (P ++ Spec.adrs Spec.WOTS_PK e) ∧
    l3.val = rev e % 2 ^ 16 * 2 ^ 48 ∧ l4.val = rev e / 2 ^ 16

private theorem laneOk_fill {P S : Spec.Bytes} {p0 p1 p2 : Std.U64} {pl : Array Std.U64 5#usize}
    (hP : IsDigest P p0.val p1.val p2.val) (hS : S.length = 32) (hpl : IsPrf S pl) (e : Std.U32) :
    LaneOk P S e.val (shakeSt p0 p1 p2 (5497558138880#u64 ||| l3w e) (l4w e) (pl.val[0]!)
      (pl.val[1]!) (pl.val[2]!) (pl.val[3]!) (pl.val[4]!))
      (pkSt p0 p1 p2 (1099511627776#u64 ||| l3w e) (l4w e)) (l3w e) (l4w e) := by
  obtain ⟨s0, s1, s2, s3, h0, h1, h2, h3, hs, e0, e1, e2, e3, e4⟩ := hpl
  have hre := rev_lt e.val
  have v5 : (5497558138880#u64 ||| l3w e).val = 5 * 2 ^ 40 + rev e.val % 2 ^ 16 * 2 ^ 48 := by
    rw [or_val, l3w_val, or_add (k := 48) (by simp) (by omega)]; simp
  have v1 : (1099511627776#u64 ||| l3w e).val = 2 ^ 40 + rev e.val % 2 ^ 16 * 2 ^ 48 := by
    rw [or_val, l3w_val, or_add (k := 48) (by simp) (by omega)]; simp
  refine ⟨lanes_of_words _ _ fun k hk => ?_, lanes_of_words _ _ fun k hk => ?_, l3w_val e,
    l4w_val e⟩
  · rw [shakeSt_val, shakeMsg_word e.val hP hS h0 h1 h2 h3 hs k hk, v5, l4w_val, e0, e1, e2, e3, e4]
  · rw [pkSt_val, pkMsg_word e.val hP k hk, v1, l4w_val]

private theorem index_usize_entries (v : Array Std.U8 4#usize) (w : Array Std.U64 5#usize) :
    v.index_usize 0#usize = ok (v.val[0]!) ∧ v.index_usize 1#usize = ok (v.val[1]!) ∧
    v.index_usize 2#usize = ok (v.val[2]!) ∧ v.index_usize 3#usize = ok (v.val[3]!) ∧
    w.index_usize 0#usize = ok (w.val[0]!) ∧ w.index_usize 1#usize = ok (w.val[1]!) ∧
    w.index_usize 2#usize = ok (w.val[2]!) ∧ w.index_usize 3#usize = ok (w.val[3]!) ∧
    w.index_usize 4#usize = ok (w.val[4]!) :=
  ⟨index_eq v _ (by simp), index_eq v _ (by simp), index_eq v _ (by simp), index_eq v _ (by simp),
    index_eq w _ (by simp), index_eq w _ (by simp), index_eq w _ (by simp), index_eq w _ (by simp),
    index_eq w _ (by simp)⟩

/-- The first loop of a batch fills the two states of each lane. -/
theorem init_spec {P S : Spec.Bytes} {p0 p1 p2 : Std.U64} {pl : Array Std.U64 5#usize}
    (hP : IsDigest P p0.val p1.val p2.val) (hS : S.length = 32) (hpl : IsPrf S pl)
    (first : Std.U32) (base b : Std.Usize) (hW : b.val ≤ W.val) (h8 : b.val ≤ 8)
    (hb : first.val + base.val + b.val ≤ 2 ^ 32) (hm : base.val + b.val ≤ Std.Usize.max)
    (sh pk : Array St W) (l3 l4 : Regs)
    (hz : ∀ l, l < b.val → sh.val[l]! = zeroSt ∧ pk.val[l]! = zeroSt) :
    ∃ r, xmss.fused.wots_leaves_with_loop0_loop0 ⟨0#usize, b⟩ first sh pk p0 p1 p2 pl l3 l4 base =
        ok r ∧
      ∀ l, l < b.val → LaneOk P S (first.val + base.val + l) (r.1.val[l]!) (r.2.1.val[l]!)
        (r.2.2.1.val[l]!) (r.2.2.2.val[l]!) := by
  refine range_loop (fun it (x : Array St W × Array St W × Regs × Regs) =>
    xmss.fused.wots_leaves_with_loop0_loop0 it first x.1 x.2.1 p0 p1 p2 pl x.2.2.1 x.2.2.2 base) b
    (fun j r => (∀ l, l < j → LaneOk P S (first.val + base.val + l) (r.1.val[l]!) (r.2.1.val[l]!)
        (r.2.2.1.val[l]!) (r.2.2.2.val[l]!)) ∧
      ∀ l, j ≤ l → l < b.val → r.1.val[l]! = zeroSt ∧ r.2.1.val[l]! = zeroSt) _
    (fun i x hi h => ⟨x, ?_, h.1⟩) (fun i x hi h => ?_) _ (sh, pk, l3, l4) (by simp)
    ⟨fun l hl => absurd hl (by simp), fun l _ hl => hz l hl⟩
  · rw [xmss.fused.wots_leaves_with_loop0_loop0, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have hi8 : i.val < 8 := by omega
    have hiW : i.val < W.val := by omega
    obtain ⟨z1, z2⟩ := h.2 i.val le_rfl hi
    obtain ⟨z, hz, hzv⟩ := add_eq base i (by omega)
    have hc : (UScalar.cast .U32 z).val = base.val + i.val := by
      rw [UScalar.cast_val_eq, hzv]; exact Nat.mod_eq_of_lt (by simp; omega)
    obtain ⟨e, he, hev⟩ := exists_of_spec (U32.add_spec (x := first) (y := UScalar.cast .U32 z)
      (by rw [hc]; scalar_tac))
    rw [hc, ← Nat.add_assoc] at hev
    have hfill := laneOk_fill hP hS hpl e
    obtain ⟨b0, b1, b2, b3, q0, q1, q2, q3, q4⟩ :=
      index_usize_entries (core.num.U32.to_be_bytes e) pl
    refine ⟨(x.1.set i (shakeSt p0 p1 p2 (5497558138880#u64 ||| l3w e) (l4w e) (pl.val[0]!)
      (pl.val[1]!) (pl.val[2]!) (pl.val[3]!) (pl.val[4]!)),
      x.2.1.set i (pkSt p0 p1 p2 (1099511627776#u64 ||| l3w e) (l4w e)),
      x.2.2.1.set i (l3w e), x.2.2.2.set i (l4w e)), ⟨fun l hl => ?_, fun l hl hlb => ?_⟩,
      i', hi', ?_⟩
    · simp only
      rw [set_get _ _ _ _ hiW, set_get _ _ _ _ hiW, set_get _ _ _ _ (by simpa using hi8),
        set_get _ _ _ _ (by simpa using hi8)]
      by_cases hli : l = i.val
      · subst hli; simpa only [↓reduceIte, hev] using hfill
      · simpa only [hli, ↓reduceIte] using h.1 l (by omega)
    · simp only
      rw [set_get _ _ _ _ hiW, set_get _ _ _ _ hiW, ite_eq_right (by omega), ite_eq_right
        (by omega)]
      exact h.2 l (by omega) hlb
    · rw [xmss.fused.wots_leaves_with_loop0_loop0, hn]
      simp only [bind_ok, uncurry_apply_pair, lift, hz, he, b0, b1, b2, b3, q0, q1, q2, q3, q4,
        shl_48, shl_56, shl_8, update8 _ i _ hi8, index_mut_eq _ i hiW, z1, z2, lane3Prf_eq,
        lane3Pk_eq, padLast_eq, l3w, l4w, shakeSt, pkSt,
        update25 _ 0#usize _ (by simp), update25 _ 1#usize _ (by simp),
        update25 _ 2#usize _ (by simp), update25 _ 3#usize _ (by simp),
        update25 _ 4#usize _ (by simp), update25 _ 5#usize _ (by simp),
        update25 _ 6#usize _ (by simp), update25 _ 7#usize _ (by simp),
        update25 _ 8#usize _ (by simp), update25 _ 9#usize _ (by simp),
        update25 _ 16#usize _ (by simp)]

end EthXmssKeygen.Wots
