module

public import EthXmssKeygen.Statements.Kernels
public import EthXmssKeygen.Proofs.WotsLeavesChains

/-!
# The one-time public keys

The fused kernel computes the one-time public key of each leaf index, one a lane.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen.Wots

variable {W : Std.Usize}

/-- `fill` resets every state of a batch to zero. -/
private theorem fill_spec (a : Array St W) :
    ∃ s, core.slice.Slice.fill (core.clone.CloneArray 25#usize core.clone.CloneU64) a.to_slice
        (Array.repeat 25#usize 0#u64) = ok s ∧
      ∀ l, l < W.val → (Array.from_slice a s).val[l]! = zeroSt := by
  obtain ⟨s, e, _, hs⟩ := exists_of_spec (core.slice.Slice.fill.spec
    (core.clone.CloneArray 25#usize core.clone.CloneU64) a.to_slice (Array.repeat 25#usize 0#u64)
    (WP.spec_mono (core.array.CloneArray.clone_spec _ _ (fun _ _ => rfl)) fun _ h => h.symm))
  have hl : a.to_slice.length = W.val := by simp [Array.to_slice, Slice.length]
  refine ⟨s, e, fun l h => ?_⟩
  rw [Array.from_slice_val _ _ (by rw [hs]; simp), hs,
    getElem!_pos _ _ (by simp only [List.length_replicate]; omega), List.getElem_replicate]
  rfl

private theorem slice_index_mut (o : Slice (Array Std.U8 20#usize)) (i : Std.Usize)
    (h : i.val < o.val.length) : o.index_mut_usize i = ok (o.val[i.val]!, o.set i) := by
  obtain ⟨⟨x, f⟩, e, h1, h2⟩ := exists_of_spec (Slice.index_mut_usize_spec o i h)
  rw [e, h1, h2, getElem!_pos o.val i.val h]

/-- The last loop of a batch writes the digest of each lane. -/
private theorem write_spec (o : Slice (Array Std.U8 20#usize)) (pk : Array St W)
    (base b : Std.Usize)
    (hW : b.val ≤ W.val) (hb : base.val + b.val ≤ o.val.length) :
    ∃ r, xmss.fused.wots_leaves_with_loop0_loop3 ⟨0#usize, b⟩ o pk base = ok r ∧
      r.val.length = o.val.length ∧
      (∀ k, k < base.val → r.val[k]! = o.val[k]!) ∧
      ∀ l, l < b.val → IsDigest (bytes (r.val[base.val + l]!).val) ((pk.val[l]!).val[0]!).val
        ((pk.val[l]!).val[1]!).val (((pk.val[l]!).val[2]!).val % 2 ^ 32) := by
  refine range_loop (fun it x => xmss.fused.wots_leaves_with_loop0_loop3 it x pk base) b
    (fun j r => r.val.length = o.val.length ∧
      (∀ k, k < base.val → r.val[k]! = o.val[k]!) ∧
      ∀ l, l < j → IsDigest (bytes (r.val[base.val + l]!).val) ((pk.val[l]!).val[0]!).val
        ((pk.val[l]!).val[1]!).val (((pk.val[l]!).val[2]!).val % 2 ^ 32)) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ o (by simp)
    ⟨rfl, fun _ _ => rfl, fun l hl => absurd hl (by simp)⟩
  · rw [xmss.fused.wots_leaves_with_loop0_loop3, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    obtain ⟨hl, h1, h2⟩ := h
    have hcap := o.property
    obtain ⟨z, hz, hzv⟩ := add_eq base i (by scalar_tac)
    have hzl : z.val < x.val.length := by omega
    obtain ⟨d, hd, hd'⟩ := write_digest20_spec (pk.val[i.val]!) (x.val[z.val]!)
    have hget : ∀ k, (x.set z d).val[k]! = if k = z.val then d else x.val[k]! := by
      intro k
      rw [Slice.set_val_eq]
      split
      · rename_i e; subst e; rw [getElem!_pos _ _ (by simpa using hzl)]; simp
      · rename_i e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    refine ⟨x.set z d, ⟨by rw [Slice.set_val_eq]; simpa using hl, fun k hk => ?_, fun l hl' => ?_⟩,
      i', hi', ?_⟩
    · rw [hget, ite_eq_right (by omega)]; exact h1 k hk
    · rw [hget]
      by_cases e : l = i.val
      · subst e; rw [ite_eq_left hzv.symm]; exact hd'
      · rw [ite_eq_right (by omega)]; exact h2 l (by omega)
    · rw [xmss.fused.wots_leaves_with_loop0_loop3, hn]
      simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega), hz,
        slice_index_mut x z hzl, hd]

/-- The state of a lane after its last permutation, from its state after the padding. -/
private theorem padded_lanes {π : Oracle} {P S : Spec.Bytes} (e : ℕ) (a : St)
    (h : lanes a = pkAfter π P S e 80) :
    Keccak.keccakF1600 (lanes (xorWord (xorWord a 1#usize
        (shl (core.convert.num.FromU64U8.from 1#u8) 16)) 16#usize 9223372036854775808#u64)) =
      absorbFrom 1642 (pkAfter π P S e 80) (padding Keccak.padFirst 10) := by
  have h1 : (shl (core.convert.num.FromU64U8.from 1#u8) 16).val = 2 ^ 16 := by
    rw [shl_val, fromU64U8_val]; rfl
  rw [lanes_xorWord _ _ _ (by simp), lanes_xorWord _ _ _ (by simp), h, h1, absorb_padding]
  rfl

/-- One batch writes the public keys of its lanes, and changes no earlier entry. -/
private theorem batch_spec (h : KeccakF) {π : Oracle} (hπ : π.IsKeccak) {P S : Spec.Bytes}
    (hS : S.length = 32) {p0 p1 p2 : Std.U64} (hP : IsDigest P p0.val p1.val p2.val)
    {pl : Array Std.U64 5#usize} (hpl : IsPrf S pl) (first : Std.U32) (base b : Std.Usize)
    (hW : b.val ≤ W.val) (h8 : b.val ≤ 8) (o : Slice (Array Std.U8 20#usize))
    (hb : base.val + b.val ≤ o.val.length) (hf : first.val + o.val.length ≤ 2 ^ 32)
    (sh ch pk : Array St W) (l3 l4 d0 d1 d2 : Regs)
    (hz : ∀ l, l < W.val → sh.val[l]! = zeroSt) (hz' : ∀ l, l < W.val → pk.val[l]! = zeroSt) :
    ∃ r1 sh2 r2 pk2 pk3 o', xmss.fused.wots_leaves_with_loop0_loop0 ⟨0#usize, b⟩ first sh pk
        p0 p1 p2 pl l3 l4 base = ok r1 ∧
      keccak.simd.par_f1600 r1.1 = ok sh2 ∧
      xmss.fused.wots_leaves_with_loop0_loop1 ⟨0#usize, 80#usize⟩ sh2 ch r1.2.1 p0 p1 p2
        r1.2.2.1 r1.2.2.2 d0 d1 d2 b 0#usize 5#usize = ok r2 ∧
      r2.2.2.2.2.2.2 = 1#usize ∧
      xmss.fused.wots_leaves_with_loop0_loop2 ⟨0#usize, b⟩ r2.2.2.1 = ok pk2 ∧
      keccak.simd.par_f1600 pk2 = ok pk3 ∧
      xmss.fused.wots_leaves_with_loop0_loop3 ⟨0#usize, b⟩ o pk3 base = ok o' ∧
      o'.val.length = o.val.length ∧ (∀ k, k < base.val → o'.val[k]! = o.val[k]!) ∧
      ∀ l, l < b.val → bytes (o'.val[base.val + l]!).val =
        run π (Spec.wotsPk P S (first.val + (base.val + l))) := by
  have hcap := o.property
  obtain ⟨r1, e1, v1⟩ := init_spec hP hS hpl first base b hW h8 (by omega) (by scalar_tac) sh pk
    l3 l4 fun l hl => ⟨hz l (by omega), hz' l (by omega)⟩
  obtain ⟨sh2, e2, v2⟩ := par_f1600_spec h r1.1
  have hm : ∀ e, (shakeMsg P S e).length = 136 := fun e => by
    simp [shakeMsg, hP.1, hS, adrs_length, padding]
  obtain ⟨r2, e3, v3⟩ := chains_spec h hπ hS (fun l => first.val + base.val + l) b hW h8 sh2 ch
    r1.2.1 p0 p1 p2 hP r1.2.2.1 r1.2.2.2 d0 d1 d2 0#usize 5#usize
    (fun l hl => ⟨(v1 l hl).2.2.1, (v1 l hl).2.2.2⟩)
    ⟨by simp, fun l hl => by
      rw [v2 l (by omega), (v1 l hl).1, ← absorbFrom_block _ _ (hm _)]; rfl⟩
    ⟨by simp, fun l hl => by
      simp only [pkAfter, pkStream]
      rw [(v1 l hl).2.1, absorbFrom_lt]
      · simp
      · simp [hP.1, adrs_length]⟩
  obtain ⟨pk2, e4, v4⟩ := pad_spec b hW r2.2.2.1
  obtain ⟨pk3, e5, v5⟩ := par_f1600_spec h pk2
  obtain ⟨o', e6, hlen, hold, hnew⟩ := write_spec o pk3 base b hW hb
  refine ⟨r1, sh2, r2, pk2, pk3, o', e1, e2, e3, UScalar.eq_of_val_eq (by rw [v3.1]; rfl), e4, e5,
    e6, hlen, hold, fun l hl => ?_⟩
  refine (hnew l hl).unique ?_
  rw [← Nat.add_assoc]
  refine final_spec hπ hP.1 _ _ ?_
  rw [v5 l (by omega), v4 l, ite_eq_left hl]
  exact padded_lanes _ _ (v3.2 l hl)

/-- The loop over the batches writes every public key from `base` on. -/
private theorem batches_spec (h : KeccakF) {π : Oracle} (hπ : π.IsKeccak) {P S : Spec.Bytes}
    (hS : S.length = 32) {p0 p1 p2 : Std.U64} (hP : IsDigest P p0.val p1.val p2.val)
    {pl : Array Std.U64 5#usize} (hpl : IsPrf S pl) (first : Std.U32) (aw : Std.Usize)
    (haw : 1 ≤ aw.val) (hW : aw.val ≤ W.val) (h8 : aw.val ≤ 8) (n : ℕ) :
    ∀ (base : Std.Usize) (o : Slice (Array Std.U8 20#usize)) (sh ch pk : Array St W)
      (l3 l4 d0 d1 d2 : Regs), o.val.length - base.val ≤ n → base.val ≤ o.val.length →
      first.val + o.val.length ≤ 2 ^ 32 →
      (∀ k, k < base.val → bytes (o.val[k]!).val = run π (Spec.wotsPk P S (first.val + k))) →
      ∃ o', xmss.fused.wots_leaves_with_loop0 first o sh ch pk aw p0 p1 p2 pl l3 l4 d0 d1 d2 base =
          ok o' ∧ o'.val.length = o.val.length ∧
        ∀ k, k < o.val.length →
          bytes (o'.val[k]!).val = run π (Spec.wotsPk P S (first.val + k)) := by
  induction n with
  | zero =>
    intro base o sh ch pk l3 l4 d0 d1 d2 hn hb _ ho
    have : ¬ base < Slice.len o := by rw [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    refine ⟨o, ?_, rfl, fun k hk => ho k (by omega)⟩
    rw [xmss.fused.wots_leaves_with_loop0]
    simp only [this, ↓reduceIte]
  | succ n ih =>
    intro base o sh ch pk l3 l4 d0 d1 d2 hn hb hf ho
    have hlv : (Slice.len o).val = o.val.length := Slice.len_val o
    by_cases hlt : base.val < o.val.length
    · have hc : base < Slice.len o := by rw [UScalar.lt_equiv, hlv]; exact hlt
      obtain ⟨z, hz, hzv, _⟩ := exists_of_spec (Usize.sub_spec (x := Slice.len o) (y := base)
        (by rw [hlv]; omega))
      rw [hlv] at hzv
      have hbv : (core.cmp.impls.OrdUsize.min z aw).val = min z.val aw.val := by simp
      generalize hbt : core.cmp.impls.OrdUsize.min z aw = b at hbv
      obtain ⟨s1, f1, g1⟩ := fill_spec sh
      obtain ⟨s2, f2, g2⟩ := fill_spec pk
      obtain ⟨r1, sh2, r2, pk2, pk3, o', e1, e2, e3, hp, e4, e5, e6, hl, hold, hnew⟩ :=
        batch_spec h hπ hS hP hpl first base b (by omega) (by omega) o (by omega) hf
          (Array.from_slice sh s1) ch (Array.from_slice pk s2) l3 l4 d0 d1 d2 g1 g2
      have hcap := o.property
      obtain ⟨base', hb', hbv'⟩ := add_eq base b (by scalar_tac)
      obtain ⟨o'', e7, hl', hfin⟩ := ih base' o' r2.1 r2.2.1 pk3 r1.2.2.1 r1.2.2.2 r2.2.2.2.1
        r2.2.2.2.2.1 r2.2.2.2.2.2.1 (by omega) (by omega) (by omega) fun k hk => by
          by_cases hkb : k < base.val
          · rw [hold k hkb]; exact ho k hkb
          · have := hnew (k - base.val) (by omega)
            rwa [show base.val + (k - base.val) = k by omega] at this
      refine ⟨o'', ?_, by omega, fun k hk => hfin k (by omega)⟩
      rw [xmss.fused.wots_leaves_with_loop0]
      simp only [hc, ↓reduceIte, hz, bind_ok, lift, hbt, Array.to_slice_mut, uncurry, f1, f2, e1,
        e2,
        v_eq, e3, hp, massert_True, e4, e5, e6, hb', e7]
    · exact ⟨o, by
        have : ¬ base < Slice.len o := by rw [UScalar.lt_equiv, hlv]; exact hlt
        rw [xmss.fused.wots_leaves_with_loop0]
        simp only [this, ↓reduceIte], rfl, fun k hk => ho k (by omega)⟩

/-- `wots_leaves_with` writes the public key of every leaf index. -/
private theorem wots_leaves_with_spec (h : KeccakF) {π : Oracle} (hπ : π.IsKeccak) (W : Std.Usize)
    (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize) (first : Std.U32)
    (o : Slice (Array Std.U8 20#usize)) (hW : 1 ≤ W.val)
    (hf : first.val + o.val.length ≤ 2 ^ 32) :
    ∃ o', xmss.fused.wots_leaves_with W P S first o = ok o' ∧ o'.val.length = o.val.length ∧
      ∀ k, k < o.val.length → bytes (o'.val[k]!).val =
        run π (Spec.wotsPk (bytes P.val) (bytes S.val) (first.val + k)) := by
  obtain ⟨p0, p1, p2, e1, hP⟩ := unpack_pp_spec P
  obtain ⟨s, e2, hs⟩ := unpack_seed_spec S
  have hi : ∀ i : Std.Usize, i.val < 4 → s.index_usize i = ok (s.val[i.val]!) :=
    fun i hi => index_eq s i hi
  have hb : ∀ i : ℕ, (s.val[i]!).val < 2 ^ 64 := fun i => (s.val[i]!).hBounds
  have hlen : (Slice.len (Array.repeat W (Array.repeat 25#usize 0#u64)).to_slice).val = W.val := by
    rw [Slice.len_val]; simp [Array.to_slice, Slice.length]
  have hmv : (core.cmp.impls.OrdUsize.min
      (Slice.len (Array.repeat W (Array.repeat 25#usize 0#u64)).to_slice)
      keccak.simd.MAX_PAR_WIDTH).val = min W.val 8 := by
    rw [core.cmp.impls.OrdUsize.min_val, hlen, keccak.simd.MAX_PAR_WIDTH]; rfl
  have hv : ∀ a b : Std.U64, (shr a 48 ||| shl b 16).val =
      a.val / 2 ^ 48 + b.val * 2 ^ 16 % 2 ^ 64 := fun a b => by
    have : a.val < 2 ^ 64 := a.hBounds
    rw [or_val, shl_val, shr_val, or_add (k := 16) (by omega) (by omega)]
  have hpl : IsPrf (bytes S.val) (Array.make 5#usize [shl (s.val[0]!) 16,
      shr (s.val[0]!) 48 ||| shl (s.val[1]!) 16, shr (s.val[1]!) 48 ||| shl (s.val[2]!) 16,
      shr (s.val[2]!) 48 ||| shl (s.val[3]!) 16,
      shr (s.val[3]!) 48 ||| shl (core.convert.num.FromU64U8.from 31#u8) 16]) :=
    ⟨_, _, _, _, hb 0, hb 1, hb 2, hb 3, hs, shl_val _ _, hv _ _, hv _ _, hv _ _,
      (hv _ _).trans (by rw [fromU64U8_val]; rfl)⟩
  obtain ⟨o', e, hl, hk⟩ := batches_spec (W := W) h hπ (by simp [bytes]) hP hpl first _
    (by rw [hmv]; omega) (by rw [hmv]; omega) (by rw [hmv]; omega) o.val.length 0#usize o
    (Array.repeat W (Array.repeat 25#usize 0#u64)) (Array.repeat W (Array.repeat 25#usize 0#u64))
    (Array.repeat W (Array.repeat 25#usize 0#u64)) (Array.repeat 8#usize 0#u64)
    (Array.repeat 8#usize 0#u64) (Array.repeat 8#usize 0#u64) (Array.repeat 8#usize 0#u64)
    (Array.repeat 8#usize 0#u64) (by omega) (by simp) hf fun k hk => absurd hk (by simp)
  refine ⟨o', ?_, hl, hk⟩
  rw [xmss.fused.wots_leaves_with]
  simp only [lift, bind_ok, e1, e2, uncurry, hi 0#usize (by simp), hi 1#usize (by simp),
    hi 2#usize (by simp), hi 3#usize (by simp), shl_16, shr_48, keccak.simd.SHAKE_PAD]
  exact e

end EthXmssKeygen.Wots

namespace EthXmssKeygen

/-- The fused kernel computes the one-time public key of every leaf index. -/
theorem wotsLeaves {π : Oracle} (hπ : π.IsKeccak) (h : KeccakF) : WotsLeaves π := by
  intro W P S first out hW hf
  have hfin : ∀ o' : Slice (Array Std.U8 20#usize), o'.val.length = out.val.length →
      (∀ k, k < out.val.length → bytes (o'.val[k]!).val =
        run π (Spec.wotsPk (bytes P.val) (bytes S.val) (first.val + k))) →
      digests o'.val = (List.range out.val.length).map fun i =>
        run π (Spec.wotsPk (bytes P.val) (bytes S.val) (first.val + i)) := by
    intro o' hl hk
    apply List.ext_getElem (by simp [digests, hl])
    intro k h1 h2
    have hk' : k < out.val.length := by simpa using h2
    have := hk k hk'
    rw [getElem!_pos _ _ (by omega)] at this
    simpa [digests] using this
  rw [xmss.fused.wots_leaves_fused, core.slice.Slice.is_empty]
  by_cases he : out.val.length = 0
  · refine ⟨out, ?_, hfin out rfl fun k hk => by omega⟩
    simp [Slice.length, he]
  · obtain ⟨o', e, hl, hk⟩ := Wots.wots_leaves_with_spec h hπ W P S first out hW hf
    refine ⟨o', ?_, hfin o' hl hk⟩
    simp only [bind_ok, Slice.length, he, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact e

end EthXmssKeygen
