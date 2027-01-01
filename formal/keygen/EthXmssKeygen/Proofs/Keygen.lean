module

public import EthXmssKeygen.Statements.Keygen
public import EthXmssKeygen.Proofs.Tree
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# Key generation

`from_seed` against the specification's key generation.
-/

@[expose] public section

open Aeneas Aeneas.Std Result WP eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

variable {π : Oracle}

private theorem cached_level : xmss.keygen.CACHED_LEVEL.val = 13 := by
  rw [xmss.keygen.CACHED_LEVEL]; rfl

private theorem log_lifetime_val : xmss.LOG_LIFETIME.val = 32 := by
  rw [xmss.LOG_LIFETIME]; rfl

/-- `cached_nodes` is the number of nodes of level `13` below leaf index `2^b`. -/
theorem cached_nodes_spec (b : Std.U32) (hb : b.val ≤ 32) :
    xmss.keygen.cached_nodes b ⦃ n => n.val = 2 ^ (b.val - 13) ⦄ := by
  rw [xmss.keygen.cached_nodes]
  simp only [lift, bind_ok]
  have h : (core.num.Usize.saturating_sub (UScalar.cast .Usize b)
      xmss.keygen.CACHED_LEVEL).val = b.val - 13 := by
    rw [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat,
      cached_level, U32.cast_Usize_val_eq, Nat.zero_max, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le (show b.val - 13 < 2 ^ 32 by omega)
      (Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits)
  have hpow : 2 ^ (b.val - 13) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := shl_one (i := core.num.Usize.saturating_sub (UScalar.cast .Usize b)
    xmss.keygen.CACHED_LEVEL) (by omega) (by rw [h]; exact small_usize (by omega))
  rwa [h] at this

/-- The range of leaf indices of a key. -/
theorem leaf_range_some (b : Std.U32) (hb : b.val ≤ 32) :
    xmss.keygen.leaf_range b ⦃ o => ∃ r, o = some r ∧ r.start.val = 0 ∧
      r.«end».val = 2 ^ b.val - 1 ⦄ := by
  have hpow : 2 ^ b.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hb
  have hpos : 0 < 2 ^ b.val := by positivity
  have hle : b ≤ UScalar.cast .U32 xmss.LOG_LIFETIME := by
    rw [UScalar.le_equiv, cast_u32 (by rw [log_lifetime_val]; norm_num), log_lifetime_val]
    exact hb
  rw [xmss.keygen.leaf_range]
  simp only [lift, bind_ok, hle, decide_true, core.bool.Bool.then, ite_true,
    xmss.keygen.leaf_range.closure.Insts.CoreOpsFunctionFnOnceTupleRangeInclusiveU32.call_once]
  have h64 : 2 ^ 32 < U64.size := by simp [U64.size, U64.numBits]
  refine spec_bind (Pₘ := fun r : core.ops.range.RangeInclusive Std.U32 => r.start.val = 0 ∧
    r.«end».val = 2 ^ b.val - 1) ?_ fun r hr => by simpa using hr
  refine spec_bind (U64.ShiftLeft_spec 1#u64 b (by omega)) ?_
  rintro i ⟨hi, -⟩
  rw [Nat.shiftLeft_eq, show (1#u64).val = 1 from rfl, one_mul, Nat.mod_eq_of_lt (by omega)] at hi
  step as ⟨i1, hi1⟩
  simp only [core.ops.range.RangeInclusive.new, spec_ok]
  refine ⟨rfl, ?_⟩
  rw [UScalar.cast_val_eq, hi1, hi]
  exact Nat.mod_eq_of_lt (by simp; omega)

private theorem leaf_range_none (b : Std.U32) (hb : 32 < b.val) :
    xmss.keygen.leaf_range b = ok none := by
  have hle : ¬ b ≤ UScalar.cast .U32 xmss.LOG_LIFETIME := by
    rw [UScalar.le_equiv, cast_u32 (by rw [log_lifetime_val]; norm_num), log_lifetime_val]
    omega
  rw [xmss.keygen.leaf_range]
  simp only [lift, bind_ok, hle, decide_false, core.bool.Bool.then, Bool.false_eq_true, ite_false]

/-- For every `b > 32`, `from_seed` returns the error that names `b`. -/
theorem fromSeedRejects : FromSeedRejects := by
  intro W S b hb
  simp [xmss.keygen.SecretKey.from_seed, leaf_range_none b hb]

/-- The root of a cached subtree is the key's node of level `13`. -/
private theorem cached_root_step (hl : WotsLeaves π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) {W : Std.Usize} (hW : 1 ≤ W.val) (P : Array Std.U8 20#usize)
    (S : Array Std.U8 32#usize) (b first : Std.U32) (j : ℕ) (hb : b.val ≤ 32)
    (hj : j < 2 ^ (b.val - 13)) (hfirst : first.val = j * 2 ^ 13) :
    xmss.keygen.cached_subtree_root W P S b first ⦃ d =>
      bytes d.val = keyNode π (bytes P.val) (bytes S.val) b.val 13 j ⦄ := by
  have hlt : first.val < 2 ^ b.val := by
    by_cases h13 : 13 ≤ b.val
    · rw [hfirst, show b.val = b.val - 13 + 13 by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hj (by positivity)
    · rw [show b.val - 13 = 0 by omega, pow_zero] at hj
      rw [hfirst, show j = 0 by omega, zero_mul]; positivity
  refine spec_mono (spec_of_exists (cachedSubtreeRoot hl hm hs hn W P S b first hW hb hlt
    ⟨j, by rw [hfirst, mul_comm]⟩)) fun d hd => ?_
  rw [hd]
  split_ifs with h13
  · rw [fullLevels_getD ⟨j, by rw [hfirst, mul_comm]⟩ le_rfl, hfirst]
    simp [keyNode, h13]
  · rw [show b.val - 13 = 0 by omega, pow_zero] at hj
    obtain rfl : j = 0 := by omega
    rw [keyNode_spine (by omega), spineNodes_eq, realRoot_eq]
    simp [List.getD_eq_getElem?_getD]

/-- The loop writes the nodes of level `13` one after the other. -/
private theorem build_loop_spec (hl : WotsLeaves π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) {W : Std.Usize} (hW : 1 ≤ W.val) (P : Array Std.U8 20#usize)
    (S : Array Std.U8 32#usize) (b : Std.U32) (hb : b.val ≤ 32) :
    ∀ (n i : ℕ) (iter : core.ops.range.Range Std.Usize) (cached : Level),
      i + n = 2 ^ (b.val - 13) → iter.start.val = i → iter.«end».val = 2 ^ (b.val - 13) →
      cached.val.length = 2 ^ (b.val - 13) →
      digests (cached.val.take i) =
        (List.range i).map (keyNode π (bytes P.val) (bytes S.val) b.val 13) →
      xmss.keygen.Tree.build_loop W iter P S b cached ⦃ v =>
        digests v.val = (List.range (2 ^ (b.val - 13))).map
          (keyNode π (bytes P.val) (bytes S.val) b.val 13) ⦄ := by
  have hpow : 2 ^ (b.val - 13) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
  intro n
  induction n with
  | zero =>
    intro i iter cached hi hstart hend hlen hd
    rw [xmss.keygen.Tree.build_loop]
    step as ⟨o, iter1, h, h'⟩
    rw [ite_eq_right (by omega)] at h
    obtain ⟨rfl, -⟩ := h
    obtain rfl : i = 2 ^ (b.val - 13) := by omega
    rw [← hd, ← hlen, List.take_length]
    simp
  | succ n ih =>
    intro i iter cached hi hstart hend hlen hd
    rw [xmss.keygen.Tree.build_loop]
    step as ⟨o, iter1, h, h'⟩
    rw [ite_eq_left (by omega)] at h
    obtain ⟨rfl, h1⟩ := h
    simp only [lift, bind_ok]
    have hc : (UScalar.cast .U32 iter.start).val = i := by rw [cast_u32 (by omega), hstart]
    refine spec_bind (shl_13 (by rw [hc]; omega)) fun first hfirst => ?_
    rw [hc] at hfirst
    refine spec_bind (cached_root_step hl hm hs hn hW P S b first i hb (by omega) hfirst)
      fun a ha => ?_
    step as ⟨x, back, hx, hback⟩
    refine ih (i + 1) iter1 _ (by omega) (by omega) (by rw [h']; exact hend) ?_ ?_
    · rw [hback]; simpa using hlen
    · rw [hback, List.range_succ, List.map_append, ← hd, alloc.vec.Vec.set_val_eq, hstart,
        List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (le_refl i)]
      simp [digests, ha]

/-- `build` makes a tree whose levels hold the key's nodes. -/
private theorem build_spec (hl : WotsLeaves π) (hm : MerkleNodes π) (hs : Surrogate π) (hn : Node π)
    {W : Std.Usize} (hW : 1 ≤ W.val) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize)
    (b : Std.U32) (hb : b.val ≤ 32) :
    xmss.keygen.Tree.build W P S b ⦃ t => t.log_lifetime = b ∧ t.upper.val.length = 20 ∧
      ∀ i, i < 20 → (levelsOf t.upper).getD i [] = (List.range (2 ^ (b.val - (13 + i)))).map
        (keyNode π (bytes P.val) (bytes S.val) b.val (13 + i)) ⦄ := by
  rw [xmss.keygen.Tree.build]
  refine spec_bind (cached_nodes_spec b hb) fun count hcount => ?_
  step with alloc.vec.from_elem_global_spec _ _ _ (clone_digest _) as ⟨ps, hps, hps'⟩
  refine spec_bind (build_loop_spec hl hm hs hn hW P S b hb _ 0 _ ps (zero_add _) rfl hcount
    (hps'.trans hcount) (by simp [digests])) fun cached hcached => ?_
  have hlen : cached.val.length = 2 ^ (b.val - 13) := by
    rw [← digests_length, hcached]; simp
  refine spec_mono (spec_of_exists (from_cached_level_spec hm hs hn hW P S b cached hb hlen))
    fun t ht => ?_
  obtain ⟨h1, h2, h3, h4⟩ := ht
  refine ⟨h1, h3, fun i => ?_⟩
  induction i with
  | zero =>
    intro _
    rw [← hcached]
    rw [List.head?_eq_getElem?] at h2
    simp [levelsOf, List.getD_eq_getElem?_getD, h2]
  | succ i ih =>
    intro hi
    have h := h4 (13 + i) (by omega) (by omega)
    rw [show 13 + i + 1 - 13 = i + 1 by omega, show 13 + i - 13 = i by omega,
      ih (by omega)] at h
    rw [h, ← add_assoc]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    by_cases hib : 13 + i < b.val
    · have hp : 2 ^ (b.val - (13 + i)) = 2 * 2 ^ (b.val - (13 + i + 1)) := by
        rw [← pow_succ']; congr 1; omega
      have e1 : 2 * j < 2 ^ (b.val - (13 + i)) := by omega
      have e2 : 2 * j + 1 < 2 ^ (b.val - (13 + i)) := by omega
      simp [childrenAt, hib, List.getD_eq_getElem?_getD, e1, e2, keyNode, hib.le,
        Nat.succ_le_of_lt hib, nodeAt]
    · rw [show b.val - (13 + i + 1) = 0 by omega, pow_zero] at hj
      obtain rfl : j = 0 := by omega
      rw [keyNode_spine (by omega), show 13 + i + 1 - b.val = (13 + i - b.val) + 1 by omega,
        spineNode, show b.val + (13 + i - b.val) = 13 + i by omega]
      simp [childrenAt, hib, List.getD_eq_getElem?_getD,
        keyNode_spine (show b.val ≤ 13 + i by omega)]

/-- A public key is its public parameter, then its root. -/
private theorem public_key_to_bytes (pk : xmss.verify.PublicKey) :
    xmss.verify.PublicKey.to_bytes pk ⦃ out =>
      out.val = pk.public_param.val ++ pk.merkle_root.val ⦄ := by
  have hN : xmss.N.val = 20 := by rw [xmss.N]; rfl
  rw [xmss.verify.PublicKey.to_bytes]
  step*
  have h1 : pk.public_param.val.length = 20 := by simp
  have h2 : pk.merkle_root.val.length = 20 := by simp
  have h3 : (Array.repeat 40#usize 0#u8).val = List.replicate 40 0#u8 := rfl
  rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post, hN, h3]
  simp [List.setSlice!, List.take_of_length_le h1.le, List.take_of_length_le h2.le]

/-- For every seed, every `b ≤ 32` and every width, `from_seed` returns the specification's key. -/
theorem fromSeed (hk : KeyValues π) (hl : WotsLeaves π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) : FromSeed π := by
  intro W S b hW hb
  obtain ⟨leaves, hleaves, hstart, hend⟩ : ∃ r, xmss.keygen.leaf_range b = ok (some r) ∧
      r.start.val = 0 ∧ r.«end».val = 2 ^ b.val - 1 := by
    obtain ⟨_, h, r, rfl, h'⟩ := exists_of_spec (leaf_range_some b hb)
    exact ⟨r, h, h'⟩
  obtain ⟨P, prf, hkey, hP⟩ := hk S leaves
  obtain ⟨t, ht, hlog, hlen, hlev⟩ := exists_of_spec (build_spec hl hm hs hn hW P S b hb)
  have h19 := hlev 19 (by norm_num)
  rw [show b.val - (13 + 19) = 0 by omega] at h19
  obtain ⟨top, htop⟩ : ∃ v, t.upper.val[19]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have h19' : digests top.val = [keyNode π (bytes P.val) (bytes S.val) b.val 32 0] := by
    simpa [levelsOf, List.getD_eq_getElem?_getD, htop] using h19
  obtain ⟨root, hroot⟩ : ∃ d, top.val = [d] := by
    rw [← List.length_eq_one_iff, ← digests_length, h19']; rfl
  have hrootv : bytes root.val = keyNode π (bytes P.val) (bytes S.val) b.val 32 0 := by
    simpa [hroot, digests] using h19'
  have hr : xmss.keygen.Tree.root t = ok root := by
    obtain ⟨d, hd, rfl⟩ : ∃ d, xmss.keygen.Tree.root t = ok d ∧ d = root := by
      apply exists_of_spec
      rw [xmss.keygen.Tree.root]
      have h13 := cached_level
      have h32 := log_lifetime_val
      step as ⟨i, hi⟩
      have hi19 : i.val = 19 := by omega
      step as ⟨v, hv⟩
      have : v = top := by
        rw [← Option.some_inj, ← htop, hv, ← hi19, ← List.getElem?_eq_getElem]
      subst this
      step as ⟨d, hd⟩
      simp [hd, hroot]
    exact hd
  rw [hstart, hend] at hP
  refine ⟨⟨S, prf, ⟨P, root⟩, t⟩, ?_, ?_⟩
  · simp [xmss.keygen.SecretKey.from_seed, hleaves, hkey, ht, xmss.keygen.SecretKey.from_tree, hr]
  rw [run_keygen (bytes S.val) b.val _ (bytes P.val) (bytes prf.val) (by simp [bytes]) hP,
    keyLevels_root hb]
  refine ⟨?_, rfl, rfl, rfl, hrootv, congrArg _ hlog, ?_⟩
  · obtain ⟨out, ho, ho'⟩ := exists_of_spec (public_key_to_bytes ⟨P, root⟩)
    exact ⟨out, ho, by rw [ho', ← hrootv]; simp [bytes]⟩
  · change levelsOf t.upper = _
    refine List.ext_getElem (by simp [levelsOf, hlen]) fun i hi hi' => ?_
    have hmin : min Spec.CACHED b.val + (13 + i - min Spec.CACHED b.val) = 13 + i := by
      have : Spec.CACHED = 10 := rfl
      omega
    have hi20 : i < 20 := by simpa [levelsOf, hlen] using hi
    have h := hlev i hi20
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    rw [h, ← keyLevels_take hb (by omega)]
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hmin]

end EthXmssKeygen
