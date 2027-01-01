module

public import EthXmssKeygen.Proofs.WotsLeavesPull

/-!
# Walking the chains

`walk_chain` hashes the value of each lane three times, one block a hash.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen.Wots

variable {W : Std.Usize}

/-- The words of a chain hash's block. -/
private theorem chain_block {P x : Spec.Bytes} {p0 p1 p2 d0 d1 d2 : ℕ} (e i s : ℕ)
    (hP : IsDigest P p0 p1 p2) (hx : IsDigest x d0 d1 d2) (hi : i < 256) (hs : s < 256) (k : ℕ) :
    blockLane (P ++ Spec.adrs Spec.CHAIN e i s ++ x) k =
      match k with
      | 0 => p0
      | 1 => p1
      | 2 => p2
      | 3 => rev e % 2 ^ 16 * 2 ^ 48
      | 4 => rev e / 2 ^ 16 + i * 2 ^ 40
      | 5 => s * 2 ^ 8 + d0 * 2 ^ 16 % 2 ^ 64
      | 6 => d0 / 2 ^ 48 + d1 * 2 ^ 16 % 2 ^ 64
      | 7 => d1 / 2 ^ 48 + d2 * 2 ^ 16 + 2 ^ 48
      | 16 => 2 ^ 63
      | _ => 0 := by
  obtain ⟨hPl, hp0, hp1, hp2, hPn⟩ := isDigest_iff.1 hP
  obtain ⟨hxl, hd0, hd1, hd2, hxn⟩ := isDigest_iff.1 hx
  have hl : (P ++ Spec.adrs Spec.CHAIN e i s ++ x).length = 62 := by simp [hPl, hxl, adrs_length]
  have hri : rev i = 2 ^ 24 * i := by rw [rev_eq]; omega
  have hrs : rev s = 2 ^ 24 * s := by rw [rev_eq]; omega
  have hre := rev_lt e
  have hN : leNat (Keccak.padBlock Keccak.padFirst (P ++ Spec.adrs Spec.CHAIN e i s ++ x)) =
      p0 + 2 ^ 64 * p1 + 2 ^ 128 * p2 + 2 ^ 240 * rev e + 2 ^ 296 * i + 2 ^ 328 * s +
        2 ^ 336 * d0 + 2 ^ 400 * d1 + 2 ^ 464 * d2 + 2 ^ 496 + 2 ^ 1087 := by
    rw [padBlock_eq _ _ (by omega), hl, leNat_append, hl, leNat_append, leNat_append,
      leNat_adrs _ _ _ _ (by norm_num [Spec.CHAIN]), leNat_padding _ _ (by norm_num), hPn, hxn,
      hPl, List.length_append, hPl, adrs_length, hri, hrs]
    simp only [Spec.CHAIN, Keccak.padFirst, UInt8.toNat_ofNat]
    omega
  unfold blockLane
  split
  · rename_i hk
    rw [← word, word_eq, hN]
    generalize rev e = r at *
    interval_cases k <;> simp only <;> omega
  · split <;> omega

/-- The state that `walk_chain` fills for one lane. -/
private def chainSt (p0 p1 p2 l3 l4 iw sw d0 d1 d2 : Std.U64) : St :=
  (((((((((Array.repeat 25#usize 0#u64).set 0#usize p0).set 1#usize p1).set 2#usize p2).set
    3#usize l3).set 4#usize (l4 ||| iw)).set 5#usize (sw ||| shl d0 16)).set
    6#usize (shr d0 48 ||| shl d1 16)).set
    7#usize (shr d1 48 ||| shl d2 16 ||| shl (core.convert.num.FromU64U8.from 1#u8) 48)).set
    16#usize 9223372036854775808#u64

theorem zero_get (i : ℕ) : (Array.repeat 25#usize 0#u64).val[i]!.val = 0 := by
  rw [Array.repeat_val]
  by_cases h : i < 25
  · rw [getElem!_pos _ _ (by simpa using h), List.getElem_replicate]; rfl
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl

private theorem sets_val (a0 a1 a2 a3 a4 a5 a6 a7 a16 : Std.U64) (k : ℕ) :
    (((((((((((Array.repeat 25#usize 0#u64).set 0#usize a0).set 1#usize a1).set 2#usize a2).set
      3#usize a3).set 4#usize a4).set 5#usize a5).set 6#usize a6).set 7#usize a7).set
      16#usize a16).val[k]!).val =
      if k = 16 then a16.val else if k = 7 then a7.val else if k = 6 then a6.val else
      if k = 5 then a5.val else if k = 4 then a4.val else if k = 3 then a3.val else
      if k = 2 then a2.val else if k = 1 then a1.val else if k = 0 then a0.val else 0 := by
  rw [set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp),
    set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp),
    set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp), set_get _ _ _ _ (by simp)]
  simp only [apply_ite UScalar.val, zero_get]
  rfl

private theorem chainSt_val (p0 p1 p2 l3 l4 iw sw d0 d1 d2 : Std.U64) (r i s : ℕ) (hr : r < 2 ^ 32)
    (hs : s < 256) (h3 : l3.val = r % 2 ^ 16 * 2 ^ 48) (h4 : l4.val = r / 2 ^ 16)
    (hiw : iw.val = i * 2 ^ 40) (hsw : sw.val = s * 2 ^ 8) (hd2 : d2.val < 2 ^ 32) (k : ℕ) :
    ((chainSt p0 p1 p2 l3 l4 iw sw d0 d1 d2).val[k]!).val =
      match k with
      | 0 => p0.val
      | 1 => p1.val
      | 2 => p2.val
      | 3 => r % 2 ^ 16 * 2 ^ 48
      | 4 => r / 2 ^ 16 + i * 2 ^ 40
      | 5 => s * 2 ^ 8 + d0.val * 2 ^ 16 % 2 ^ 64
      | 6 => d0.val / 2 ^ 48 + d1.val * 2 ^ 16 % 2 ^ 64
      | 7 => d1.val / 2 ^ 48 + d2.val * 2 ^ 16 + 2 ^ 48
      | 16 => 2 ^ 63
      | _ => 0 := by
  have b0 : d0.val < 2 ^ 64 := d0.hBounds
  have b1 : d1.val < 2 ^ 64 := d1.hBounds
  have v4 : (l4 ||| iw).val = r / 2 ^ 16 + i * 2 ^ 40 := by
    rw [or_val, h4, hiw, or_add (k := 40) (by omega) (by omega)]
  have v5 : (sw ||| shl d0 16).val = s * 2 ^ 8 + d0.val * 2 ^ 16 % 2 ^ 64 := by
    rw [or_val, shl_val, hsw, or_add (k := 16) (by omega) (by omega)]
  have v6 : (shr d0 48 ||| shl d1 16).val = d0.val / 2 ^ 48 + d1.val * 2 ^ 16 % 2 ^ 64 := by
    rw [or_val, shl_val, shr_val, or_add (k := 16) (by omega) (by omega)]
  have c : (core.convert.num.FromU64U8.from 1#u8).val = 1 := by rfl
  have v7 : (shr d1 48 ||| shl d2 16 ||| shl (core.convert.num.FromU64U8.from 1#u8) 48).val =
      d1.val / 2 ^ 48 + d2.val * 2 ^ 16 + 2 ^ 48 := by
    have e : (shr d1 48 ||| shl d2 16).val = d1.val / 2 ^ 48 + d2.val * 2 ^ 16 := by
      rw [or_val, shl_val, shr_val, or_add (k := 16) (by omega) (by omega)]; omega
    rw [or_val, e, shl_val, c, or_add (k := 48) (by omega) (by omega)]; omega
  rw [chainSt, sets_val, v4, v5, v6, v7, h3]
  clear v4 v5 v6 v7
  iterate 9
    split
    · rename_i e; subst e; rfl
  split <;> first | contradiction | rfl

private theorem loop00_spec (l3 l4 : Regs) (st : Array St W) (b : Std.Usize)
    (hW : b.val ≤ W.val) (h8 : b.val ≤ 8) (d0 d1 d2 : Regs) (p0 p1 p2 iw sw : Std.U64) :
    ∃ r, xmss.fused.walk_chain_loop0_loop0 ⟨0#usize, b⟩ l3 l4 st d0 d1 d2 p0 p1 p2 iw sw = ok r ∧
      Filled (fun l => chainSt p0 p1 p2 (l3.val[l]!) (l4.val[l]!) iw sw (d0.val[l]!) (d1.val[l]!)
        (d2.val[l]!)) st b.val r := by
  refine range_loop (fun it x =>
    xmss.fused.walk_chain_loop0_loop0 it l3 l4 x d0 d1 d2 p0 p1 p2 iw sw) b (Filled _ st) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.walk_chain_loop0_loop0, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have hi8 : i.val < 8 := by omega
    refine ⟨_, h.set (by omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.walk_chain_loop0_loop0, hn]
    simp only [bind_ok, uncurry_apply_pair, index8 _ i hi8, lift, shl_16, shr_48, shl_48,
      padLast_eq, keccak.simd.KECCAK_PAD, chainSt,
      update25 _ 0#usize _ (by simp), update25 _ 1#usize _ (by simp),
      update25 _ 2#usize _ (by simp), update25 _ 3#usize _ (by simp),
      update25 _ 4#usize _ (by simp), update25 _ 5#usize _ (by simp),
      update25 _ 6#usize _ (by simp), update25 _ 7#usize _ (by simp),
      update25 _ 16#usize _ (by simp), update_eq _ i _ (show i.val < W.val by omega)]

private theorem loop01_spec (st : Array St W) (b : Std.Usize)
    (hW : b.val ≤ W.val) (h8 : b.val ≤ 8) (d0 d1 d2 : Regs) :
    ∃ r, xmss.fused.walk_chain_loop0_loop1 ⟨0#usize, b⟩ st d0 d1 d2 = ok r ∧
      Filled (fun l => (st.val[l]!).val[0]!) d0 b.val r.1 ∧
      Filled (fun l => (st.val[l]!).val[1]!) d1 b.val r.2.1 ∧
      Filled (fun l => (st.val[l]!).val[2]! &&& 4294967295#u64) d2 b.val r.2.2 := by
  refine range_loop (fun it (x : Regs × Regs × Regs) =>
    xmss.fused.walk_chain_loop0_loop1 it st x.1 x.2.1 x.2.2) b
    (fun j r => Filled (fun l => (st.val[l]!).val[0]!) d0 j r.1 ∧
      Filled (fun l => (st.val[l]!).val[1]!) d1 j r.2.1 ∧
      Filled (fun l => (st.val[l]!).val[2]! &&& 4294967295#u64) d2 j r.2.2) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ (d0, d1, d2) (by simp)
    ⟨filled_zero _ _, filled_zero _ _, filled_zero _ _⟩
  · rw [xmss.fused.walk_chain_loop0_loop1, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have hi8 : i.val < 8 := by omega
    refine ⟨(_, _, _), ⟨h.1.set (by simp; omega) rfl, h.2.1.set (by simp; omega) rfl,
      h.2.2.set (by simp; omega) rfl⟩, i', hi', ?_⟩
    rw [xmss.fused.walk_chain_loop0_loop1, hn]
    simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega), lift,
      index25 _ 0#usize (by simp), index25 _ 1#usize (by simp), index25 _ 2#usize (by simp),
      update8 _ i _ hi8]
    rfl

private theorem next_some_u64 (i e : Std.U64) (h : i.val < e.val) :
    ∃ i' : Std.U64, i'.val = i.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepU64 ⟨i, e⟩ =
        ok (some i, ⟨i', e⟩) := by
  obtain ⟨⟨o, ⟨i', e'⟩⟩, heq, h1, h2, h3⟩ :=
    exists_of_spec (core.iter.range.IteratorRange.next_U64_some_spec ⟨i, e⟩ h)
  simp only at h1 h2 h3
  subst h1 h3
  exact ⟨i', h2, heq⟩

private theorem next_none_u64 (i e : Std.U64) (h : ¬ i.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU64 ⟨i, e⟩ = ok (none, ⟨i, e⟩) := by
  obtain ⟨⟨o, r⟩, heq, h1, h2⟩ :=
    exists_of_spec (core.iter.range.IteratorRange.next_U64_none_spec ⟨i, e⟩ (by simpa using h))
  subst h1 h2
  exact heq

/-- The registers hold one digest a lane. -/
def Holds (b : ℕ) (x : ℕ → Spec.Bytes) (d0 d1 d2 : Regs) : Prop :=
  ∀ l, l < b → IsDigest (x l) (d0.val[l]!).val (d1.val[l]!).val (d2.val[l]!).val

/-- The registers hold the address of each lane, without its type and chain. -/
def Addr (b : ℕ) (e : ℕ → ℕ) (l3 l4 : Regs) : Prop :=
  ∀ l, l < b → (l3.val[l]!).val = rev (e l) % 2 ^ 16 * 2 ^ 48 ∧
    (l4.val[l]!).val = rev (e l) / 2 ^ 16

/-- One step of `walk_chain` hashes the value of each lane once. -/
private theorem walk_step (h : KeccakF) {π : Oracle} (hπ : π.IsKeccak) (P : Spec.Bytes)
    (e : ℕ → ℕ) (x : ℕ → Spec.Bytes) (i s : ℕ) (hi : i < 256) (hs : s < 256) (b : Std.Usize)
    (hW : b.val ≤ W.val) (h8 : b.val ≤ 8) (st : Array St W) (l3 l4 d0 d1 d2 : Regs)
    (p0 p1 p2 iw sw : Std.U64) (hP : IsDigest P p0.val p1.val p2.val)
    (ha : Addr b.val e l3 l4) (hx : Holds b.val x d0 d1 d2)
    (hiw : iw.val = i * 2 ^ 40) (hsw : sw.val = s * 2 ^ 8) :
    ∃ st1 st2 r, xmss.fused.walk_chain_loop0_loop0 ⟨0#usize, b⟩ l3 l4 st d0 d1 d2 p0 p1 p2 iw sw =
        ok st1 ∧ keccak.simd.par_f1600 st1 = ok st2 ∧
      xmss.fused.walk_chain_loop0_loop1 ⟨0#usize, b⟩ st2 d0 d1 d2 = ok r ∧
      Holds b.val (fun l => run π (Spec.th P (Spec.adrs Spec.CHAIN (e l) i s) (x l)))
        r.1 r.2.1 r.2.2 := by
  obtain ⟨st1, e1, f1⟩ := loop00_spec l3 l4 st b hW h8 d0 d1 d2 p0 p1 p2 iw sw
  obtain ⟨st2, e2, f2⟩ := par_f1600_spec h st1
  obtain ⟨r, e3, g0, g1, g2⟩ := loop01_spec st2 b hW h8 d0 d1 d2
  refine ⟨st1, st2, r, e1, e2, e3, fun l hl => ?_⟩
  have hxl := hx l hl
  have hlen : (P ++ Spec.adrs Spec.CHAIN (e l) i s ++ x l).length < 136 := by
    simp [hP.1, hxl.1, adrs_length]
  rw [g0 l, g1 l, g2 l]
  simp only [hl, ↓reduceIte, mask_val]
  refine th_of_blockLane hπ P _ _ hlen (st1.val[l]!) _ (fun k _ => ?_) (f2 l (by omega))
  rw [f1 l, chain_block _ _ _ hP hxl hi hs]
  simp only [hl, ↓reduceIte]
  exact chainSt_val _ _ _ _ _ _ _ _ _ _ _ _ _ (rev_lt _) hs (ha l hl).1 (ha l hl).2 hiw hsw
    (isDigest_iff.1 hxl).2.2.2.1 k

/-- `walk_chain` takes the start of chain `i` of each lane to its end. -/
theorem walk_chain_spec (h : KeccakF) {π : Oracle} (hπ : π.IsKeccak) (P : Spec.Bytes)
    (e : ℕ → ℕ) (x : ℕ → Spec.Bytes) (i b : Std.Usize) (hi : i.val < 80)
    (hW : b.val ≤ W.val) (h8 : b.val ≤ 8) (st : Array St W) (l3 l4 d0 d1 d2 : Regs)
    (p0 p1 p2 : Std.U64) (hP : IsDigest P p0.val p1.val p2.val)
    (ha : Addr b.val e l3 l4) (hx : Holds b.val x d0 d1 d2) :
    ∃ r, xmss.fused.walk_chain i b (p0, p1, p2) l3 l4 st d0 d1 d2 = ok r ∧
      Holds b.val (fun l => chainAt π P (e l) i.val (x l) 3) r.2.1 r.2.2.1 r.2.2.2 := by
  obtain ⟨z, hz, hz'⟩ := exists_of_spec (Usize.sub_spec (x := 4#usize) (y := 1#usize) (by simp))
  have hz3 : z = 3#usize := UScalar.eq_of_val_eq (by rw [hz'.1]; rfl)
  subst hz3
  have h3 : (UScalar.cast .U64 3#usize) = 3#u64 := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
  have hiw : (shl (UScalar.cast .U64 i) 40).val = i.val * 2 ^ 40 := by
    rw [shl_val, UScalar.cast_val_eq]; simp; omega
  unfold xmss.fused.walk_chain
  simp only [lift, bind_ok, shl_40, chainLen_eq, hz, h3]
  refine range_loop (fun it (y : Array St W × Regs × Regs × Regs) =>
    xmss.fused.walk_chain_loop0 it b l3 l4 y.1 y.2.1 y.2.2.1 y.2.2.2 p0 p1 p2 _) 3#u64
    (fun j y => Holds b.val (fun l => chainAt π P (e l) i.val (x l) j) y.2.1 y.2.2.1 y.2.2.2) _
    (fun s y hs hy => ⟨y, ?_, hy⟩) (fun s y hs hy => ?_) _ (st, d0, d1, d2) (by simp) hx
  · rw [xmss.fused.walk_chain_loop0, next_none_u64 s _ hs]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨s', hs', hn⟩ := next_some_u64 s _ hs
    have hs3 : s.val < 3 := hs
    obtain ⟨st1, st2, r, e1, e2, e3, e4⟩ := walk_step h hπ P e _ i.val s.val (by omega) (by omega) b
      hW h8 y.1 l3 l4 _ _ _ p0 p1 p2 _ (shl s 8) hP ha hy hiw (by rw [shl_val]; omega)
    refine ⟨(st2, r), ?_, s', hs', ?_⟩
    · simpa only [chainAt_succ] using e4
    · rw [xmss.fused.walk_chain_loop0, hn]
      simp only [bind_ok, shl_8, e1, e2, e3, uncurry]

end EthXmssKeygen.Wots
