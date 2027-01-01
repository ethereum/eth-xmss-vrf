module

public import EthXmssKeygen.Statements.Cache
public import EthXmssKeygen.Proofs.Keygen
public import EthXmssKeygen.Proofs.Lanes
import all Init.Data.Nat.Power2.Basic

/-!
# The cache of a key

`from_cache_bytes` accepts exactly the bytes that list the leaf range and level `13` of a key with
the given seed and public key. The statements on the cache follow.
-/

@[expose] public section

open Aeneas Aeneas.Std Result WP eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

variable {π : Oracle}

/-! ### Lists of bytes and digests -/

private theorem bytes_injective : Function.Injective bytes := by
  refine List.map_injective_iff.2 fun a b h => UScalar.eq_of_val_eq ?_
  exact congrArg UInt8.toNat h

private theorem digests_injective : Function.Injective digests :=
  List.map_injective_iff.2 fun _ _ h => Std.Array.ext _ _ (bytes_injective h)

private theorem flatMap_val_injective : ∀ {l l' : List (Array Std.U8 20#usize)},
    l.flatMap (·.val) = l'.flatMap (·.val) → l = l'
  | [], [], _ => rfl
  | [], a :: l, h => by have := congrArg List.length h; simp at this
  | a :: l, [], h => by have := congrArg List.length h; simp at this
  | a :: l, b :: l', h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [Std.Array.ext _ _ h1, flatMap_val_injective h2]

private theorem to_le_bytes_val (x : Std.U32) :
    leNat (bytes (core.num.U32.to_le_bytes x).val) = x.val := by
  have h : (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp [core.num.U32.to_le_bytes]
  rw [h]
  exact leNat_toLEBytes 4 x.bv

private theorem bytes_to_le_bytes (x : Std.U32) :
    bytes (core.num.U32.to_le_bytes x).val = (Spec.be 4 x.val).reverse := by
  rw [← bytes_to_be_bytes]
  simp [core.num.U32.to_le_bytes, core.num.U32.to_be_bytes, BitVec.toBEBytes, bytes]

private theorem from_to_le_bytes (x : Std.U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x :=
  UScalar.eq_of_val_eq (by rw [U32_from_le_val, to_le_bytes_val])

private theorem to_from_le_bytes (a : Array Std.U8 4#usize) :
    core.num.U32.to_le_bytes (core.num.U32.from_le_bytes a) = a :=
  Std.Array.ext _ _ (bytes_injective (leNat_inj (by simp [bytes])
    (by rw [to_le_bytes_val, U32_from_le_val])))

private theorem array_eq_spec {N : Std.Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r = decide (a = b) ⦄ := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
    (fun x y => by simp [core.cmp.impls.PartialEqU8.ne])
  have h' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [h']
  refine spec_mono h fun r hr => ?_
  rw [Slice.eq_iff, Array.val_to_slice, Array.val_to_slice, ← Array.eq_iff] at hr
  rw [Bool.eq_iff_iff, hr, decide_eq_true_iff]

private theorem array_ne_spec {N : Std.Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ r => r = decide (a ≠ b) ⦄ := by
  rw [core.array.equality.PartialEqArray.ne]
  refine spec_bind (array_eq_spec a b) fun r hr => ?_
  simp [hr]

private theorem public_key_eq_spec (p q : xmss.verify.PublicKey) :
    xmss.verify.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq p q ⦃ r => r = true ↔ p = q ⦄ := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  rw [xmss.verify.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq]
  refine spec_bind (array_eq_spec _ _) fun r hr => ?_
  by_cases h : p1 = q1
  · simp only [hr, h, decide_true, ite_true]
    refine spec_mono (array_eq_spec _ _) fun r hr => ?_
    simp [hr]
  · simp [hr, h]

private theorem isPowerOfTwo_iff (n : ℕ) : n.isPowerOfTwo ↔ ∃ k, n = 2 ^ k := Iff.rfl

/-! ### The cached tree of a key -/

/-- The levels of `t`, from `13` to `32`, are those of a tree pruned at `b`: each one hashes the
level below it. -/
private structure IsCachedTree (π : Oracle) (P S : Spec.Bytes) (b : Std.U32)
    (t : xmss.keygen.Tree) :
    Prop where
  log_lifetime : t.log_lifetime = b
  length : t.upper.val.length = 20
  base : ((levelsOf t.upper).getD 0 []).length = 2 ^ (b.val - 13)
  step : ∀ z, 13 ≤ z → z < 32 → (levelsOf t.upper).getD (z + 1 - 13) [] =
    (List.range (2 ^ (b.val - (z + 1)))).map fun j => run π (Spec.treeNode P (z + 1) j
      (childrenAt π P S b.val z ((levelsOf t.upper).getD (z - 13) []) j))

private theorem getD_zero_of_head {v : alloc.vec.Vec Level} {l : Level}
    (h : v.val.head? = some l) : (levelsOf v).getD 0 [] = digests l.val := by
  rw [List.head?_eq_getElem?] at h
  simp [levelsOf, List.getD_eq_getElem?_getD, h]

private theorem from_cached_level_isCachedTree (hm : MerkleNodes π) (hs : Surrogate π) (hn : Node π)
    {W : Std.Usize} (hW : 1 ≤ W.val) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize)
    (b : Std.U32) (cached : Level) (hb : b.val ≤ 32)
    (hc : cached.val.length = 2 ^ (b.val - 13)) :
    xmss.keygen.Tree.from_cached_level W P S b cached ⦃ t =>
      IsCachedTree π (bytes P.val) (bytes S.val) b t ∧ t.upper.val.head? = some cached ⦄ := by
  refine spec_mono (spec_of_exists (from_cached_level_spec hm hs hn hW P S b cached hb hc)) ?_
  rintro t ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h1, h3, by rw [getD_zero_of_head h2, digests_length, hc], h4⟩, h2⟩

namespace IsCachedTree

variable {P S : Spec.Bytes} {b : Std.U32} {t t' : xmss.keygen.Tree}

private theorem level_length (h : IsCachedTree π P S b t) {i : ℕ} (hi : i < 20) :
    ((levelsOf t.upper).getD i []).length = 2 ^ (b.val - (13 + i)) := by
  cases i with
  | zero => exact h.base
  | succ i =>
    have := h.step (13 + i) (by omega) (by omega)
    rw [show 13 + i + 1 - 13 = i + 1 by omega] at this
    rw [this]; simp [add_assoc]

/-- Each level of a cached tree is determined by the one below it. -/
private theorem step_congr (h : IsCachedTree π P S b t) (h' : IsCachedTree π P S b t')
    (h0 : (levelsOf t.upper).getD 0 [] = (levelsOf t'.upper).getD 0 []) :
    ∀ i, i < 20 → (levelsOf t.upper).getD i [] = (levelsOf t'.upper).getD i []
  | 0, _ => h0
  | i + 1, hi => by
    have e := h.step (13 + i) (by omega) (by omega)
    have e' := h'.step (13 + i) (by omega) (by omega)
    rw [show 13 + i + 1 - 13 = i + 1 by omega, show 13 + i - 13 = i by omega] at e e'
    rw [e, e', step_congr h h' h0 i (by omega)]

/-- Level `13` determines a cached tree. -/
private theorem eq_of_base (h : IsCachedTree π P S b t) (h' : IsCachedTree π P S b t')
    (h0 : (levelsOf t.upper).getD 0 [] = (levelsOf t'.upper).getD 0 []) : t = t' := by
  have hl : levelsOf t.upper = levelsOf t'.upper := by
    refine List.ext_getElem (by simp [levelsOf, h.length, h'.length]) fun i hi hi' => ?_
    have := h.step_congr h' h0 i (by simpa [levelsOf, h.length] using hi)
    simpa [List.getD_eq_getElem?_getD, hi, hi'] using this
  have hu : t.upper = t'.upper := by
    refine alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun x y hxy => ?_) hl)
    exact alloc.vec.Vec.ext _ _ (digests_injective hxy)
  obtain ⟨b1, u⟩ := t
  obtain ⟨b2, u'⟩ := t'
  simp only at hu
  rw [hu, show b1 = b2 from h.log_lifetime.trans h'.log_lifetime.symm]

private theorem root_spec (h : IsCachedTree π P S b t) (hb : b.val ≤ 32) :
    xmss.keygen.Tree.root t ⦃ d => (levelsOf t.upper).getD 19 [] = [bytes d.val] ⦄ := by
  have h13 : xmss.keygen.CACHED_LEVEL.val = 13 := by rw [xmss.keygen.CACHED_LEVEL]; rfl
  have h32 : xmss.LOG_LIFETIME.val = 32 := by rw [xmss.LOG_LIFETIME]; rfl
  have hlen := h.length
  have h19 := h.level_length (i := 19) (by norm_num)
  rw [show b.val - (13 + 19) = 0 by omega, pow_zero] at h19
  obtain ⟨top, htop⟩ : ∃ v, t.upper.val[19]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hl : (levelsOf t.upper).getD 19 [] = digests top.val := by
    simp [levelsOf, List.getD_eq_getElem?_getD, htop]
  rw [hl, digests_length] at h19
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.1 h19
  rw [hl, hd, xmss.keygen.Tree.root]
  step as ⟨i, hi⟩
  have hi19 : i.val = 19 := by omega
  step as ⟨v, hv⟩
  have : v = top := by
    rw [← Option.some_inj, ← htop, hv, ← hi19, ← List.getElem?_eq_getElem]
  subst this
  step as ⟨d', hd'⟩
  simp [hd', hd, digests]

end IsCachedTree

/-! ### The keys that a cache gives back -/

/-- `k` is a key with the seed `S`, pruned at `b`, over some nodes of level `13`. -/
private structure IsKey (π : Oracle) (S : Array Std.U8 32#usize) (b : Std.U32)
    (k : xmss.keygen.SecretKey) : Prop where
  seed : k.key_seed = S
  le : b.val ≤ 32
  values : ∃ r, xmss.keygen.leaf_range b = ok (some r) ∧
    xmss.keygen.key_values S r = ok (k.public_key.public_param, k.sk_prf)
  tree : IsCachedTree π (bytes k.public_key.public_param.val) (bytes S.val) b k.tree
  root : xmss.keygen.Tree.root k.tree = ok k.public_key.merkle_root

/-- `cached` lists the bytes of level `13` of `k`. -/
private def HasLevel (k : xmss.keygen.SecretKey) (cached : List Std.U8) : Prop :=
  ∃ v, k.tree.upper.val.head? = some v ∧ cached = v.val.flatMap (·.val)

namespace IsKey

variable {S : Array Std.U8 32#usize} {b : Std.U32} {k k' : xmss.keygen.SecretKey}

private theorem values_eq (h : IsKey π S b k) (h' : IsKey π S b k') :
    k.public_key.public_param = k'.public_key.public_param ∧ k.sk_prf = k'.sk_prf := by
  obtain ⟨r, hr, hv⟩ := h.values
  obtain ⟨r', hr', hv'⟩ := h'.values
  rw [hr] at hr'
  obtain rfl : r = r' := by simpa using hr'
  rw [hv] at hv'
  simpa using hv'

/-- The seed, the pruning and level `13` determine a key. -/
private theorem eq_of_base (h : IsKey π S b k) (h' : IsKey π S b k')
    (h0 : (levelsOf k.tree.upper).getD 0 [] = (levelsOf k'.tree.upper).getD 0 []) : k = k' := by
  obtain ⟨hp, hf⟩ := h.values_eq h'
  have ht : k.tree = k'.tree := h.tree.eq_of_base (hp ▸ h'.tree) h0
  have hr := h.root
  rw [ht, h'.root] at hr
  have hs := h.seed.trans h'.seed.symm
  obtain ⟨_, _, ⟨_, _⟩, _⟩ := k
  obtain ⟨_, _, ⟨_, _⟩, _⟩ := k'
  simp_all

private theorem eq_of_hasLevel (h : IsKey π S b k) (h' : IsKey π S b k') {c : List Std.U8}
    (hc : HasLevel k c) (hc' : HasLevel k' c) : k = k' := by
  obtain ⟨v, hv, e⟩ := hc
  obtain ⟨v', hv', e'⟩ := hc'
  refine h.eq_of_base h' ?_
  rw [getD_zero_of_head hv, getD_zero_of_head hv', flatMap_val_injective (e.symm.trans e')]

end IsKey

/-- `from_tree` completes a key from its tree. -/
private theorem from_tree_spec {S : Array Std.U8 32#usize} {b : Std.U32} {P prf t r}
    (hb : b.val ≤ 32) (hr : xmss.keygen.leaf_range b = ok (some r))
    (hv : xmss.keygen.key_values S r = ok (P, prf))
    (ht : IsCachedTree π (bytes P.val) (bytes S.val) b t) :
    xmss.keygen.SecretKey.from_tree S P prf t ⦃ k => IsKey π S b k ∧ k.tree = t ⦄ := by
  obtain ⟨d, hd, -⟩ := exists_of_spec (ht.root_spec hb)
  simp only [xmss.keygen.SecretKey.from_tree, hd, bind_ok, spec_ok, and_true]
  exact ⟨rfl, hb, ⟨r, hr, hv⟩, ht, hd⟩

/-- `load` accepts the bytes of `2^(b - 13)` nodes and builds the tree above them. -/
private theorem load_spec (hm : MerkleNodes π) (hs : Surrogate π) (hn : Node π)
    {W : Std.Usize} (hW : 1 ≤ W.val) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize)
    (b : Std.U32) (cached : Slice Std.U8) (hb : b.val ≤ 32) :
    xmss.keygen.Tree.load W P S b cached ⦃ o =>
      (o = none ∧ cached.val.length ≠ 2 ^ (b.val - 13) * 20) ∨
      ∃ t v, o = some t ∧ IsCachedTree π (bytes P.val) (bytes S.val) b t ∧
        t.upper.val.head? = some v ∧ cached.val = v.val.flatMap (·.val) ⦄ := by
  rw [xmss.keygen.Tree.load]
  step as ⟨chunks, rest, h1, h2, h3, h4⟩
  step as ⟨e, he⟩
  have hrest : rest.val.length = cached.val.length % 20 := by
    rw [h4, List.length_drop]; omega
  by_cases hz : cached.val.length % 20 = 0
  · have : e = true := by rw [he]; simpa [Slice.length, hrest] using hz
    simp only [this, ite_true]
    refine spec_bind (cached_nodes_spec b hb) fun n hn' => ?_
    by_cases hl : Slice.len chunks = n
    · have hc : chunks.val.length = 2 ^ (b.val - 13) := by
        rw [← hn', ← hl]; simp
      simp only [hl, decide_true]
      refine spec_bind (Pₘ := fun t => IsCachedTree π (bytes P.val) (bytes S.val) b t ∧
        ∃ v, t.upper.val.head? = some v ∧ v.val = chunks.val) ?_ ?_
      · refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun x _ => clone_digest x) ?_
        intro v hv
        have hv' : v.val = chunks.val := by rw [hv]; rfl
        refine spec_mono (from_cached_level_isCachedTree hm hs hn hW P S b v hb (hv' ▸ hc)) ?_
        rintro t ⟨ht, hh⟩
        exact ⟨ht, v, hh, hv'⟩
      · rintro t ⟨ht, v, hh, hv⟩
        simp only [spec_ok]
        refine .inr ⟨t, v, rfl, ht, hh, ?_⟩
        rw [hv, h3, List.take_of_length_le (by omega)]
    · simp only [hl, decide_false]
      change ok none ⦃ _ ⦄
      rw [spec_ok]
      refine .inl ⟨rfl, fun h => hl (UScalar.eq_of_val_eq ?_)⟩
      rw [hn', Slice.len_val, Slice.length, h1, h]; simp
  · have : e = false := by rw [← Bool.not_eq_true, he]; simpa [Slice.length, hrest] using hz
    simp only [this, Bool.false_eq_true, ite_false]
    rw [spec_ok]
    exact .inl ⟨rfl, fun h => hz (by rw [h]; simp)⟩

/-- `from_cache` and the check of the public key return the key with this level `13`, if it has
the given public key. -/
private theorem from_cache_spec (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) {W : Std.Usize} (hW : 1 ≤ W.val) (S : Array Std.U8 32#usize) (b : Std.U32)
    (pk : xmss.verify.PublicKey) (cached : Slice Std.U8) (hb : b.val ≤ 32) :
    xmss.keygen.SecretKey.from_cache W S b pk cached ⦃ o => ∀ k,
      (o = some k ∧ k.public_key = pk) ↔
        IsKey π S b k ∧ k.public_key = pk ∧ HasLevel k cached.val ⦄ := by
  obtain ⟨_, hr, r, rfl, -⟩ := exists_of_spec (leaf_range_some b hb)
  obtain ⟨P, prf, hv, -⟩ := hk S r
  have hpp : ∀ {k}, IsKey π S b k → k.public_key.public_param = P := by
    rintro k hkey
    obtain ⟨r', hr', hv'⟩ := hkey.values
    rw [hr] at hr'
    obtain rfl : r = r' := by simpa using hr'
    rw [hv] at hv'
    simp at hv'
    exact hv'.1.symm
  rw [xmss.keygen.SecretKey.from_cache]
  simp only [hr, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, hv]
  refine spec_bind (array_ne_spec _ _) fun e he => ?_
  by_cases hP : pk.public_param = P
  · simp only [he, hP, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine spec_bind (load_spec hm hs hn hW P S b cached hb) ?_
    rintro o (⟨rfl, hl⟩ | ⟨t, v, rfl, ht, hh, hcv⟩)
    · simp only [bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, spec_ok]
      refine fun k => ⟨fun h => by simp at h, fun ⟨h1, _, v, h3, h4⟩ => absurd ?_ hl⟩
      have := h1.tree.base
      rw [getD_zero_of_head h3, digests_length] at this
      rw [h4, length_flatMap_val, this]; rfl
    · simp only [bind_ok]
      refine spec_bind (from_tree_spec hb hr hv ht) ?_
      rintro k0 ⟨hk0, rfl⟩
      simp only [spec_ok]
      intro k
      constructor
      · rintro ⟨h, h'⟩
        obtain rfl : k0 = k := by simpa using h
        exact ⟨hk0, h', v, hh, hcv⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨congrArg some (hk0.eq_of_hasLevel h1 ⟨v, hh, hcv⟩ h3), h2⟩
  · simp only [he, hP, ne_eq, not_false_eq_true, decide_true, ite_true, spec_ok]
    exact fun k => ⟨fun h => by simp at h, fun ⟨h1, h2, _⟩ => absurd (h2 ▸ hpp h1) hP⟩

/-- `c` is the cache of `k`, a key with the seed `S` and the public key `pk`, pruned at `b`: its
first and last leaf index, then its level `13`. -/
private structure IsCacheOf (π : Oracle) (S : Array Std.U8 32#usize) (pk : xmss.verify.PublicKey)
    (c : List Std.U8) (b : Std.U32) (k : xmss.keygen.SecretKey) : Prop where
  key : IsKey π S b k
  public_key : k.public_key = pk
  bytes : ∃ (last : Std.U32) (cached : List Std.U8), last.val + 1 = 2 ^ b.val ∧
    HasLevel k cached ∧ c = (core.num.U32.to_le_bytes 0#u32).val ++
      ((core.num.U32.to_le_bytes last).val ++ cached)

open xmss.keygen.SecretKey.from_cache_bytes.closure.Insts in
/-- On every input, `from_cache_bytes` returns the key whose cache it was given, and the error
`InvalidCache` when there is none. -/
private theorem from_cache_bytes_spec (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) {W : Std.Usize} (hW : 1 ≤ W.val) (S : Array Std.U8 32#usize)
    (pk : xmss.verify.PublicKey) (c : Slice Std.U8) :
    xmss.keygen.SecretKey.from_cache_bytes W S pk c ⦃ r =>
      (r = .Err .InvalidCache ∨ ∃ k, r = .Ok k) ∧
        ∀ k, r = .Ok k ↔ ∃ b, IsCacheOf π S pk c.val b k ⦄ := by
  have hlen (x : Std.U32) : (core.num.U32.to_le_bytes x).val.length = 4 := by simp
  have reject (h : ∀ b k, ¬ IsCacheOf π S pk c.val b k) :
      (ok (.Err .InvalidCache) : Result (core.result.Result xmss.keygen.SecretKey error.Error))
        ⦃ r => (r = .Err .InvalidCache ∨ ∃ k, r = .Ok k) ∧
          ∀ k, r = .Ok k ↔ ∃ b, IsCacheOf π S pk c.val b k ⦄ := by
    simpa using fun k b => h b k
  rw [xmss.keygen.SecretKey.from_cache_bytes]
  refine spec_bind (split_first_chunk_spec 4#usize c) fun o ho => ?_
  split_ifs at ho with h4
  swap
  · rw [ho]
    refine reject fun b k hc => h4 ?_
    obtain ⟨last, cached, -, -, e⟩ := hc.bytes
    rw [e, List.length_append, hlen]; simp
  obtain ⟨first, rest, rfl, hfirst, hrest⟩ := ho
  have hc1 : c.val = first.val ++ rest.val := by rw [hfirst, hrest, List.take_append_drop]
  have split1 : ∀ {last : Std.U32} {cached : List Std.U8},
      c.val = (core.num.U32.to_le_bytes 0#u32).val ++ ((core.num.U32.to_le_bytes last).val ++
        cached) → first.val = (core.num.U32.to_le_bytes 0#u32).val ∧
          rest.val = (core.num.U32.to_le_bytes last).val ++ cached :=
    fun e => List.append_inj (hc1.symm.trans e) (by simp)
  simp only
  refine spec_bind (split_first_chunk_spec 4#usize rest) fun o ho => ?_
  split_ifs at ho with h8
  swap
  · rw [ho]
    refine reject fun b k hc => h8 ?_
    obtain ⟨last, cached, -, -, e⟩ := hc.bytes
    rw [(split1 e).2, List.length_append, hlen]; simp
  obtain ⟨last, cached, rfl, hlast, hcached⟩ := ho
  have hc2 : rest.val = last.val ++ cached.val := by rw [hlast, hcached, List.take_append_drop]
  have split2 : ∀ {last' : Std.U32} {cached' : List Std.U8},
      c.val = (core.num.U32.to_le_bytes 0#u32).val ++ ((core.num.U32.to_le_bytes last').val ++
        cached') → core.num.U32.from_le_bytes first = 0#u32 ∧
          core.num.U32.from_le_bytes last = last' ∧ cached.val = cached' := by
    intro last' cached' e
    obtain ⟨e1, e2⟩ := split1 e
    obtain ⟨e3, e4⟩ := List.append_inj (hc2.symm.trans e2) (by simp)
    rw [Std.Array.ext _ _ e1, Std.Array.ext _ _ e3, from_to_le_bytes, from_to_le_bytes]
    exact ⟨rfl, rfl, e4⟩
  simp only [lift, bind_ok]
  have hlast32 : (core.num.U32.from_le_bytes last).val < 2 ^ 32 := UScalar.hBounds _
  step as ⟨count, hcount⟩
  by_cases hz : core.num.U32.from_le_bytes first = 0#u32
  swap
  · simp only [bne_iff_ne, ne_eq, hz, not_false_eq_true, ite_true]
    refine reject fun b k hc => hz ?_
    obtain ⟨last, cached, -, -, e⟩ := hc.bytes
    exact (split2 e).1
  simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false]
  refine spec_bind (core.num.U64.is_power_of_two.spec count) fun p hp => ?_
  by_cases hpow : count.val.isPowerOfTwo
  swap
  · have : p = false := by simpa [hpow] using hp
    simp only [this, Bool.false_eq_true, ite_false]
    refine reject fun b k hc => hpow ((isPowerOfTwo_iff _).2 ⟨b.val, ?_⟩)
    obtain ⟨last, cached, h, -, e⟩ := hc.bytes
    rw [hcount, (split2 e).2.1]; simpa using h
  have : p = true := by simpa [hpow] using hp
  simp only [this, ite_true]
  obtain ⟨n, hcn⟩ := (isPowerOfTwo_iff _).1 hpow
  have hcount' : (core.num.U32.from_le_bytes last).val + 1 = 2 ^ n := by
    rw [← hcn, hcount]; simp
  have hn32 : n ≤ 32 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (by omega : 2 ^ n ≤ 2 ^ 32)
  refine spec_bind (trailing_zeros_spec count n (by omega) hcn) fun b hb => ?_
  refine spec_bind (from_cache_spec hk hm hs hn hW S b pk cached (by omega)) fun o ho => ?_
  have hiff : ∀ k, (o = some k ∧ k.public_key = pk) ↔ ∃ b, IsCacheOf π S pk c.val b k := by
    intro k
    rw [ho]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨b, h1, h2, core.num.U32.from_le_bytes last, cached.val, by rw [hcount', hb], h3, ?_⟩
      rw [← hz, to_from_le_bytes, to_from_le_bytes, hc1, hc2]
    · rintro ⟨b', h1, h2, last', cached', h3, h4, h5⟩
      obtain ⟨-, rfl, rfl⟩ := split2 h5
      have : b' = b := UScalar.eq_of_val_eq (Nat.pow_right_injective (le_refl 2)
        (show 2 ^ b'.val = 2 ^ b.val by rw [← h3, hcount', hb]))
      exact ⟨this ▸ h1, h2, h4⟩
  cases o with
  | none =>
    simp only [core.option.Option.filter, bind_ok, core.option.Option.ok_or_none]
    exact reject fun b k h => by simpa using (hiff k).2 ⟨b, h⟩
  | some k0 =>
    obtain ⟨e, he, he'⟩ := exists_of_spec (public_key_eq_spec k0.public_key pk)
    simp only [core.option.Option.filter, bind_ok, he,
      CoreOpsFunctionFnOnceTupleShared4SecretKeyBool.call_once]
    by_cases hpk : k0.public_key = pk
    · simp only [he'.2 hpk, ite_true, core.option.Option.ok_or_some, spec_ok]
      refine ⟨.inr ⟨k0, rfl⟩, fun k => ?_⟩
      rw [← hiff]
      constructor
      · intro h
        obtain rfl : k0 = k := by simpa using h
        exact ⟨rfl, hpk⟩
      · rintro ⟨h, -⟩
        obtain rfl : k0 = k := by simpa using h
        rfl
    · have : e = false := by simpa [hpk] using he'
      simp only [this, Bool.false_eq_true, ite_false, core.option.Option.ok_or_none]
      refine reject fun b k h => ?_
      obtain ⟨h1, h2⟩ := (hiff k).2 ⟨b, h⟩
      obtain rfl : k0 = k := by simpa using h1
      exact hpk h2

/-! ### The keys of `from_seed` -/

private theorem exists_of_bind {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The loop that fills level `13` keeps its length. -/
private theorem build_loop_length {W : Std.Usize} {P : Array Std.U8 20#usize}
    {S : Array Std.U8 32#usize} {b : Std.U32} :
    ∀ (n : ℕ) (iter : core.ops.range.Range Std.Usize) (cached v : Level),
      iter.«end».val - iter.start.val = n →
      xmss.keygen.Tree.build_loop W iter P S b cached = ok v →
      v.val.length = cached.val.length := by
  intro n
  induction n with
  | zero =>
    intro iter cached v hi h
    rw [xmss.keygen.Tree.build_loop] at h
    obtain ⟨⟨o, iter1⟩, h1, h⟩ := exists_of_bind h
    have h2 := core.iter.range.IteratorRange.next_Usize_spec iter
    rw [h1] at h2
    simp only [spec_ok, uncurry'_pair] at h2
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨⟨rfl, -⟩, -⟩ := h2
    simp at h
    rw [h]
  | succ n ih =>
    intro iter cached v hi h
    rw [xmss.keygen.Tree.build_loop] at h
    obtain ⟨⟨o, iter1⟩, h1, h⟩ := exists_of_bind h
    have h2 := core.iter.range.IteratorRange.next_Usize_spec iter
    rw [h1] at h2
    simp only [spec_ok, uncurry'_pair] at h2
    rw [ite_eq_left (by omega)] at h2
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h2
    simp only [lift, bind_ok] at h
    obtain ⟨i1, -, h⟩ := exists_of_bind h
    obtain ⟨a, -, h⟩ := exists_of_bind h
    obtain ⟨⟨x, back⟩, h4, h⟩ := exists_of_bind h
    rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h4
    obtain ⟨y, -, h4⟩ := exists_of_bind h4
    obtain ⟨-, rfl⟩ : y = x ∧ cached.set iter.start = back := by simpa using h4
    rw [ih iter1 _ v (by rw [h3, h2]; omega) h, alloc.vec.Vec.set_val_eq, List.length_set]

/-- What `from_seed` returns is a key with that seed and that pruning. -/
private theorem isKey_of_from_seed (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) {W : Std.Usize} (hW : 1 ≤ W.val) {S : Array Std.U8 32#usize} {b : Std.U32}
    {k : xmss.keygen.SecretKey} (h : xmss.keygen.SecretKey.from_seed W S b = ok (.Ok k)) :
    IsKey π S b k := by
  have hb : b.val ≤ 32 := by
    by_contra hb
    rw [fromSeedRejects W S b (by omega)] at h
    simp at h
  obtain ⟨_, hr, r, rfl, -⟩ := exists_of_spec (leaf_range_some b hb)
  obtain ⟨P, prf, hv, -⟩ := hk S r
  rw [xmss.keygen.SecretKey.from_seed] at h
  simp only [hr, bind_ok, hv] at h
  obtain ⟨t, ht, h⟩ := exists_of_bind h
  obtain ⟨k0, hk0, h⟩ := exists_of_bind h
  obtain rfl : k0 = k := by simpa using h
  obtain ⟨count, hcount, hc⟩ := exists_of_spec (cached_nodes_spec b hb)
  obtain ⟨ps, hps, -, hlen⟩ := exists_of_spec
    (alloc.vec.from_elem_global_spec (core.clone.CloneArray 20#usize core.clone.CloneU8)
      (Array.repeat 20#usize 0#u8) count (clone_digest _))
  rw [xmss.keygen.Tree.build] at ht
  simp only [hcount, bind_ok, hps] at ht
  obtain ⟨cached, hcached, ht⟩ := exists_of_bind ht
  have hl : cached.val.length = 2 ^ (b.val - 13) := by
    rw [build_loop_length _ _ _ _ rfl hcached, ← hc]; exact hlen
  obtain ⟨t', ht', htree, -⟩ := exists_of_spec
    (from_cached_level_isCachedTree hm hs hn hW P S b cached hb hl)
  obtain rfl : t' = t := by rw [ht'] at ht; simpa using ht
  obtain ⟨k', hk', hkey, -⟩ := exists_of_spec (from_tree_spec hb hr hv htree)
  obtain rfl : k' = k0 := by rw [hk'] at hk0; simpa using hk0
  exact hkey

/-- `cache_to_bytes` writes the cache of a key. -/
private theorem cache_to_bytes_spec {S : Array Std.U8 32#usize} {b : Std.U32}
    {k : xmss.keygen.SecretKey} (h : IsKey π S b k) :
    xmss.keygen.SecretKey.cache_to_bytes k ⦃ c =>
      IsCacheOf π S k.public_key c.slice.val b k ⦄ := by
  have hb := h.le
  have hpow : 2 ^ (b.val - 13) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ b.val := by positivity
  have hmax := small_usize (n := 2 ^ 32 - 1) le_rfl
  obtain ⟨_, hr, r, rfl, hstart, hend⟩ := exists_of_spec (leaf_range_some b hb)
  obtain ⟨v, hv⟩ : ∃ v, k.tree.upper.val.head? = some v := by
    rw [List.head?_eq_getElem?]
    exact ⟨_, List.getElem?_eq_getElem (by rw [h.tree.length]; norm_num)⟩
  have hlen : v.val.length = 2 ^ (b.val - 13) := by
    rw [← digests_length, ← getD_zero_of_head hv, h.tree.base]
  have hcached : xmss.keygen.Tree.cached k.tree ⦃ s => s.val = v.val ⦄ := by
    rw [xmss.keygen.Tree.cached]
    have h20 := h.tree.length
    step as ⟨w, hw⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hv
    have : w = v := by rw [hw]; simpa using hv
    rw [this]; simp [alloc.vec.Vec.deref]
  rw [xmss.keygen.SecretKey.cache_to_bytes, xmss.keygen.SecretKey.leaf_indices,
    h.tree.log_lifetime, hr]
  simp only [bind_ok, core.option.Option.expect, Result.ofOption,
    core.ops.range.RangeInclusive.start,
    core.ops.range.RangeInclusive.end, lift]
  have hmake : (Array.make 2#usize [core.num.U32.to_le_bytes r.start,
      core.num.U32.to_le_bytes r.«end»]).to_slice.val =
      [core.num.U32.to_le_bytes r.start, core.num.U32.to_le_bytes r.«end»] := by
    simp [Array.make]
  refine spec_bind (concat_spec _ (by rw [hmake]; simp; omega)) fun out hout => ?_
  rw [hmake] at hout
  have houtl : out.val.length = 8 := by rw [hout]; simp
  refine spec_bind hcached fun s1 hs1 => ?_
  refine spec_bind (as_flattened_spec s1 (by rw [hs1, hlen]; simp; omega)) ?_
  rintro s2 ⟨hs2, hs2l⟩
  rw [hs1, hlen] at hs2l
  refine spec_mono (extend_spec _ _ out s2 (by rw [houtl, hs2l]; simp; omega)) fun c hc => ?_
  have h0 : r.start = 0#u32 := UScalar.eq_of_val_eq hstart
  refine ⟨h, rfl, r.«end», v.val.flatMap (·.val), by omega, ⟨v, hv, rfl⟩, ?_⟩
  change c.val = _
  rw [hc, hout, hs2, hs1, h0]
  simp

/-! ### The statements -/

/-- A key that `from_seed` returned comes back unchanged from its cache. -/
theorem cacheRoundTrip (π : Oracle) (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) : CacheRoundTrip := by
  intro W W' S b k hW hW' h
  obtain ⟨c, hc, hcache⟩ := exists_of_spec
    (cache_to_bytes_spec (isKey_of_from_seed hk hm hs hn hW h))
  obtain ⟨r, hr, -, hiff⟩ := exists_of_spec
    (from_cache_bytes_spec hk hm hs hn hW' S k.public_key c.slice)
  exact ⟨c, hc, by rw [hr, (hiff k).2 ⟨b, hcache⟩]⟩

/-- The cache of a generated key is its leaf range, then its nodes of level `13`. -/
theorem cacheBytes (π : Oracle) (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) : CacheBytes := by
  intro W S b k hW h
  obtain ⟨c, hc, hcache⟩ := exists_of_spec
    (cache_to_bytes_spec (isKey_of_from_seed hk hm hs hn hW h))
  obtain ⟨last, cached, hlast, ⟨v, hv, rfl⟩, hbytes⟩ := hcache.bytes
  refine ⟨c, hc, ?_⟩
  have hlevel : (k.tree.upper.val.map fun l => digests l.val).getD 0 [] = digests v.val := by
    rw [List.head?_eq_getElem?] at hv
    simp [List.getD_eq_getElem?_getD, hv]
  change c.val = _ at hbytes
  rw [hbytes, hlevel, digests_flatten, show 2 ^ b.val - 1 = last.val by omega,
    ← bytes_to_le_bytes last, show Spec.be 4 0 = Spec.be 4 (0#u32).val from rfl,
    ← bytes_to_le_bytes 0#u32]
  simp [bytes]

/-- `from_cache_bytes` returns on every input, and only keys with the given seed and public key. -/
theorem cacheTotal (π : Oracle) (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) : CacheTotal := by
  intro W S pk c hW
  obtain ⟨r, hr, -, hiff⟩ := exists_of_spec (from_cache_bytes_spec hk hm hs hn hW S pk c)
  refine ⟨r, hr, fun k h => ?_⟩
  obtain ⟨b, hb⟩ := (hiff k).1 h
  exact ⟨hb.key.seed, hb.public_key⟩

/-- The only error of `from_cache_bytes` is `InvalidCache`. -/
theorem cacheRejects (π : Oracle) (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) : CacheRejects := by
  intro W S pk c e hW h
  obtain ⟨r, hr, hres, -⟩ := exists_of_spec (from_cache_bytes_spec hk hm hs hn hW S pk c)
  obtain rfl : r = .Err e := by rw [hr] at h; simpa using h
  simpa using hres

/-- A key has one cache at most. -/
private theorem IsCacheOf.unique {S : Array Std.U8 32#usize} {pk pk' : xmss.verify.PublicKey}
    {c c' : List Std.U8} {b b' : Std.U32} {k : xmss.keygen.SecretKey}
    (h : IsCacheOf π S pk c b k) (h' : IsCacheOf π S pk' c' b' k) : c = c' := by
  obtain rfl : b = b' := h.key.tree.log_lifetime.symm.trans h'.key.tree.log_lifetime
  obtain ⟨last, cached, hl, ⟨v, hv, rfl⟩, rfl⟩ := h.bytes
  obtain ⟨last', cached', hl', ⟨v', hv', rfl⟩, rfl⟩ := h'.bytes
  obtain rfl : last = last' := UScalar.eq_of_val_eq (by omega)
  obtain rfl : v = v' := by rw [hv] at hv'; simpa using hv'
  rfl

/-- An accepted cache is what `cache_to_bytes` writes for its key. -/
theorem cacheCanonical (π : Oracle) (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) : CacheCanonical := by
  intro W S pk c k hW h
  obtain ⟨r, hr, -, hiff⟩ := exists_of_spec (from_cache_bytes_spec hk hm hs hn hW S pk c)
  obtain ⟨b, hb⟩ := (hiff k).1 (by rw [hr] at h; simpa using h)
  obtain ⟨c', hc', hcache⟩ := exists_of_spec (cache_to_bytes_spec hb.key)
  exact ⟨c', hc', hcache.unique hb⟩

/-- The public parameter of a key is the one that the specification derives. -/
private theorem IsKey.param_eq (hk : KeyValues π) {S : Array Std.U8 32#usize} {b : Std.U32}
    {k : xmss.keygen.SecretKey} (h : IsKey π S b k) :
    bytes k.public_key.public_param.val = derivedParam π (bytes S.val) b.val := by
  obtain ⟨_, hr, r, rfl, hstart, hend⟩ := exists_of_spec (leaf_range_some b h.le)
  obtain ⟨r', hr', hv⟩ := h.values
  rw [hr] at hr'
  obtain rfl : r = r' := by simpa using hr'
  obtain ⟨P, prf, hv', hP⟩ := hk S r
  rw [hv] at hv'
  obtain ⟨rfl, rfl⟩ : k.public_key.public_param = P ∧ k.sk_prf = prf := by simpa using hv'
  rw [hstart, hend] at hP
  rw [derivedParam, ← hP, List.take_left' (by simp [bytes, Spec.N])]

private theorem length_of_mem_level {v : alloc.vec.Vec Level} {i : ℕ} {x : Spec.Bytes}
    (h : x ∈ (levelsOf v).getD i []) : x.length = 20 := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hi : (levelsOf v)[i]? with
  | none => simp [hi] at h
  | some l =>
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hi)
    rw [hi, Option.getD_some] at h
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
    simp [bytes]

private theorem length_getD_level {v : alloc.vec.Vec Level} {i m : ℕ}
    (h : m < ((levelsOf v).getD i []).length) :
    (((levelsOf v).getD i []).getD m []).length = 20 := by
  refine length_of_mem_level (v := v) (i := i) ?_
  generalize (levelsOf v).getD i [] = l at h ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

private theorem exists_getD_ne {l l' : List Spec.Bytes} (hl : l.length = l'.length) (h : l ≠ l') :
    ∃ m, m < l.length ∧ l.getD m [] ≠ l'.getD m [] := by
  by_contra hc
  push Not at hc
  refine h (List.ext_getElem hl fun m h1 h2 => ?_)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using hc m h1

/-- Two cached trees with the same root and another level `13` hash different children to the same
node. -/
private theorem IsCachedTree.exists_collision {P S : Spec.Bytes} {b : Std.U32}
    {t t' : xmss.keygen.Tree}
    (h : IsCachedTree π P S b t) (h' : IsCachedTree π P S b t')
    (h0 : (levelsOf t.upper).getD 0 [] ≠ (levelsOf t'.upper).getD 0 [])
    (h19 : (levelsOf t.upper).getD 19 [] = (levelsOf t'.upper).getD 19 []) :
    ∃ z j, 13 ≤ z ∧ z < 32 ∧ j < 2 ^ (b.val - (z + 1)) ∧
      childrenAt π P S b.val z ((levelsOf t.upper).getD (z - 13) []) j ≠
        childrenAt π P S b.val z ((levelsOf t'.upper).getD (z - 13) []) j ∧
      run π (Spec.treeNode P (z + 1) j
        (childrenAt π P S b.val z ((levelsOf t.upper).getD (z - 13) []) j)) =
      run π (Spec.treeNode P (z + 1) j
        (childrenAt π P S b.val z ((levelsOf t'.upper).getD (z - 13) []) j)) := by
  obtain ⟨i, hi, hne, heq⟩ : ∃ i, i < 19 ∧
      (levelsOf t.upper).getD i [] ≠ (levelsOf t'.upper).getD i [] ∧
      (levelsOf t.upper).getD (i + 1) [] = (levelsOf t'.upper).getD (i + 1) [] := by
    by_contra hc
    push Not at hc
    have : ∀ i, i ≤ 19 → (levelsOf t.upper).getD i [] ≠ (levelsOf t'.upper).getD i [] := by
      intro i
      induction i with
      | zero => exact fun _ => h0
      | succ i ih => exact fun hi => hc i (by omega) (ih (by omega))
    exact this 19 le_rfl h19
  have hl := h.level_length (i := i) (by omega)
  have hl' := h'.level_length (i := i) (by omega)
  have e := h.step (13 + i) (by omega) (by omega)
  have e' := h'.step (13 + i) (by omega) (by omega)
  rw [show 13 + i + 1 - 13 = i + 1 by omega] at e e'
  rw [e, e'] at heq
  have hnode : ∀ j, j < 2 ^ (b.val - (13 + i + 1)) → _ := fun j hj =>
    List.map_inj_left.1 heq j (List.mem_range.2 hj)
  obtain ⟨m, hm, hmne⟩ := exists_getD_ne (hl.trans hl'.symm) hne
  have len {m} (h : m < 2 ^ (b.val - (13 + i))) := length_getD_level (v := t.upper) (hl ▸ h)
  have len' {m} (h : m < 2 ^ (b.val - (13 + i))) := length_getD_level (v := t'.upper) (hl' ▸ h)
  rw [hl] at hm
  by_cases hz : 13 + i < b.val
  · have hp : 2 ^ (b.val - (13 + i)) = 2 * 2 ^ (b.val - (13 + i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    refine ⟨13 + i, m / 2, by omega, by omega, by omega, fun hc => ?_, hnode _ (by omega)⟩
    simp only [childrenAt, hz, ite_true, show 13 + i - 13 = i by omega] at hc
    obtain ⟨h1, h2⟩ := List.append_inj hc
      ((len (m := 2 * (m / 2)) (by omega)).trans (len' (by omega)).symm)
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · rw [show 2 * (m / 2) = m by omega] at h1; exact hmne h1
    · rw [show 2 * (m / 2) + 1 = m by omega] at h2; exact hmne h2
  · rw [show b.val - (13 + i) = 0 by omega, pow_zero] at hm
    obtain rfl : m = 0 := by omega
    refine ⟨13 + i, 0, by omega, by omega, by positivity, fun hc => ?_, hnode _ (by positivity)⟩
    simp only [childrenAt, hz, ite_false, show 13 + i - 13 = i by omega] at hc
    exact hmne (List.append_cancel_right hc)

private theorem children_eq {S : Array Std.U8 32#usize} {b : Std.U32}
    {k : xmss.keygen.SecretKey} (h : IsKey π S b k) (z j : ℕ) :
    children π k z j = childrenAt π (bytes k.public_key.public_param.val) (bytes S.val) b.val z
      ((levelsOf k.tree.upper).getD (z - 13) []) j := by
  rw [children, h.seed, h.tree.log_lifetime]; rfl

/-- A cache that is accepted gives back the key, unless it breaks a hash at a named place. -/
theorem cacheBinding (hk : KeyValues π) (hm : MerkleNodes π) (hs : Surrogate π) (hn : Node π) :
    CacheBinding π := by
  intro W W' S b k k' c hW hW' h h'
  have hkey := isKey_of_from_seed hk hm hs hn hW h
  obtain ⟨r, hr, -, hiff⟩ := exists_of_spec
    (from_cache_bytes_spec hk hm hs hn hW' S k.public_key c)
  obtain ⟨b', hc⟩ := (hiff k').1 (by rw [hr] at h'; simpa using h')
  have hkey' := hc.key
  by_cases hb : k'.tree.log_lifetime = k.tree.log_lifetime
  swap
  · refine .inr (.inl ⟨?_, hkey.tree.log_lifetime ▸ hb, ?_⟩)
    · rw [hkey'.tree.log_lifetime]; exact hkey'.le
    · rw [hkey'.tree.log_lifetime, ← hkey'.param_eq hk, ← hkey.param_eq hk, hc.public_key]
  obtain rfl : b' = b := by rw [← hkey.tree.log_lifetime, ← hb, hkey'.tree.log_lifetime]
  by_cases h0 : (levelsOf k'.tree.upper).getD 0 [] = (levelsOf k.tree.upper).getD 0 []
  · exact .inl (hkey'.eq_of_base hkey h0)
  refine .inr (.inr ⟨hkey'.tree.log_lifetime, ?_⟩)
  have ht' := hkey'.tree
  have hroot (k : xmss.keygen.SecretKey) (hk : IsKey π S b' k) :
      (levelsOf k.tree.upper).getD 19 [] = [bytes k.public_key.merkle_root.val] := by
    simpa [hk.root] using hk.tree.root_spec hk.le
  simp only [children_eq hkey, children_eq hkey', hc.public_key]
  rw [hc.public_key] at ht'
  exact ht'.exists_collision hkey.tree h0 (by rw [hroot _ hkey, hroot _ hkey', hc.public_key])

end EthXmssKeygen
