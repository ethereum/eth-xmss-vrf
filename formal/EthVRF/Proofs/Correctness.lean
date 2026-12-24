module

public import EthVRF.Statements.Correctness

/-!
# Proof: functional correctness of `LeanVrf`

Proves `LeanVrf.VerifyProveCorrect` (stated in `EthVRF.Statements.Correctness`) using only Lean
core and Lean's three standard axioms.
-/

public section

namespace LeanVrf

private theorem rateBytes_length (s : EthXmss.Semantics.KeccakState) :
    (EthVRF.Shake.rateBytes s).length = EthXmss.Protocol.KeccakHash.rate := by
  unfold EthVRF.Shake.rateBytes EthXmss.Protocol.KeccakHash.wordBytes EthXmss.Protocol.KeccakHash.rate
  rw [List.length_flatMap]
  have h : (List.map (fun i => (List.map
      (fun k => (EthXmss.Semantics.Keccak.lane s i >>> (8 * k).toUInt64).toUInt8)
      (List.range 8)).length) (List.range 17)) = List.replicate 17 8 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_map, List.length_map, List.length_range, List.getElem_replicate]
  rw [h]
  decide

private theorem squeezeWith_length : ∀ (k : Nat) (s : EthXmss.Semantics.KeccakState),
    (Id.run (EthVRF.Shake.squeezeWith (m := Id)
      (fun st => (pure (EthXmss.Semantics.keccakF1600 st) : Id _)) k s)).length =
    (k + 1) * EthXmss.Protocol.KeccakHash.rate
  | 0, s => by
    simp [EthVRF.Shake.squeezeWith, Id.run, pure, rateBytes_length]
  | k + 1, s => by
    have ih := squeezeWith_length k (EthXmss.Semantics.keccakF1600 s)
    change (EthVRF.Shake.rateBytes s ++
      Id.run (EthVRF.Shake.squeezeWith (m := Id)
        (fun st => (pure (EthXmss.Semantics.keccakF1600 st) : Id _)) k
        (EthXmss.Semantics.keccakF1600 s))).length = _
    rw [List.length_append, rateBytes_length, ih]
    rw [Nat.add_mul (k + 1) 1, Nat.one_mul, Nat.add_comm]

private theorem shake256_length_pos (data : List UInt8) (n : Nat) (hn : 0 < n) :
    (EthVRF.Shake.shake256 data n).length = n := by
  unfold EthVRF.Shake.shake256 EthVRF.Shake.shake256With
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp only [hne, ↓reduceIte]
  change (List.take n (Id.run (EthVRF.Shake.squeezeWith (m := Id)
    (fun st => (pure (EthXmss.Semantics.keccakF1600 st) : Id _))
    ((n - 1) / EthXmss.Protocol.KeccakHash.rate) _))).length = n
  rw [List.length_take, squeezeWith_length]
  have hpos : 0 < EthXmss.Protocol.KeccakHash.rate := by decide
  have hdiv := Nat.div_add_mod (n - 1) EthXmss.Protocol.KeccakHash.rate
  have hmod := Nat.mod_lt (n - 1) hpos
  have hle : n ≤ ((n - 1) / EthXmss.Protocol.KeccakHash.rate + 1) * EthXmss.Protocol.KeccakHash.rate := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  exact Nat.min_eq_left hle

private theorem shake40_length (data : Bytes) : (shake40 data).length = valueBytes :=
  shake256_length_pos data valueBytes (by decide)

private theorem secret_length (seed : Bytes) (slot : Nat) : (secret seed slot).length = valueBytes := by
  unfold secret secretBatch
  rw [List.length_take, List.length_drop, shake256_length_pos _ _ (by decide)]
  have hmod : slot % batchSize < batchSize := Nat.mod_lt _ (by decide)
  simp only [batchSize, valueBytes] at hmod ⊢
  omega

private theorem treeNode_length (seed : Bytes) (first last : Nat) :
    ∀ level index, (treeNode seed first last level index).length = valueBytes
  | 0, index => by
    unfold treeNode
    split <;> exact shake40_length _
  | level + 1, index => by
    unfold treeNode
    split <;> exact shake40_length _

private theorem coversRange_of_mem {first last slot level : Nat}
    (hlo : first ≤ slot) (hhi : slot ≤ last) :
    coversRange first last level (slot / 2 ^ level) = true := by
  unfold coversRange
  simp only [decide_eq_true_eq]
  have hpow : 0 < 2 ^ level := Nat.two_pow_pos level
  have hdiv : slot / 2 ^ level * 2 ^ level ≤ slot := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le slot (2 ^ level)
  have hlt : slot < slot / 2 ^ level * 2 ^ level + 2 ^ level := by
    have h := Nat.div_add_mod slot (2 ^ level)
    have hm := Nat.mod_lt slot hpow
    rw [Nat.mul_comm] at h
    omega
  omega

private theorem two_mul_xor_one (m : Nat) : (2 * m) ^^^ 1 = 2 * m + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp [Nat.testBit_succ]
    have h2 : (2 * m) / 2 = m := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, h2, h3]

private theorem two_mul_add_one_xor_one (m : Nat) : (2 * m + 1) ^^^ 1 = 2 * m := by
  rw [← two_mul_xor_one m, Nat.xor_assoc]
  simp

private theorem climb_treeNode (seed : Bytes) (first last slot : Nat)
    (hlo : first ≤ slot) (hhi : slot ≤ last) :
    ∀ k : Nat,
      climb (leaf (secret seed slot) slot) slot
        ((List.range k).map fun level => treeNode seed first last level ((slot >>> level) ^^^ 1)) =
      treeNode seed first last k (slot / 2 ^ k)
  | 0 => by
    simp only [List.range_zero, List.map_nil, climb, List.zipIdx_nil, List.foldl_nil,
      Nat.pow_zero, Nat.div_one, treeNode]
    have h0 : coversRange first last 0 slot = true := by
      simpa using coversRange_of_mem (level := 0) hlo hhi
    rw [h0]
    rfl
  | k + 1 => by
    have ih := climb_treeNode seed first last slot hlo hhi k
    unfold climb at ih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append,
      List.length_map, List.length_range, List.zipIdx_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Nat.zero_add, ih]
    have hcov : coversRange first last (k + 1) (slot / 2 ^ (k + 1)) = true :=
      coversRange_of_mem hlo hhi
    simp only [treeNode, hcov, ↓reduceIte]
    have hshift : slot >>> k = slot / 2 ^ k := Nat.shiftRight_eq_div_pow slot k
    have hdiv2 : slot / 2 ^ k / 2 = slot / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [hshift]
    cases Nat.mod_two_eq_zero_or_one (slot / 2 ^ k) with
    | inl hpar =>
      have hbeq : ((slot / 2 ^ k) % 2 == 0) = true := by simp [hpar]
      have heq : slot / 2 ^ k = 2 * (slot / 2 ^ (k + 1)) := by omega
      rw [hbeq, heq, two_mul_xor_one]
      rfl
    | inr hodd =>
      have hbeq : ((slot / 2 ^ k) % 2 == 0) = false := by simp [hodd]
      have heq : slot / 2 ^ k = 2 * (slot / 2 ^ (k + 1)) + 1 := by omega
      rw [hbeq, heq, two_mul_add_one_xor_one]
      rfl

private theorem length_flatten_uniform {α : Type} (size : Nat) :
    ∀ (xs : List (List α)), (∀ x ∈ xs, x.length = size) →
      xs.flatten.length = xs.length * size
  | [], _ => by simp
  | hd :: tl, hlen => by
    have hhd : hd.length = size := hlen hd List.mem_cons_self
    have ih := length_flatten_uniform size tl (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hhd, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem take_drop_flatten_uniform {α : Type} (size : Nat) :
    ∀ (xs : List (List α)) (i : Nat),
      (∀ x ∈ xs, x.length = size) →
      (hi : i < xs.length) →
      (xs.flatten.drop (size * i)).take size = xs[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | hd :: tl, 0, hlen, _ => by
    have hhd : hd.length = size := hlen hd List.mem_cons_self
    simp [hhd]
  | hd :: tl, i + 1, hlen, hi => by
    have hhd : hd.length = size := hlen hd List.mem_cons_self
    have hmul : size * (i + 1) = hd.length + size * i := by
      rw [Nat.mul_add, Nat.mul_one, hhd, Nat.add_comm]
    simp only [List.flatten_cons, hmul, List.drop_append, List.getElem_cons_succ]
    rw [List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
    exact take_drop_flatten_uniform size tl i (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
      (Nat.lt_of_succ_lt_succ hi)

/-- Witness proving `LeanVrf.VerifyProveCorrect`. -/
theorem verify_prove_correct : VerifyProveCorrect := by
  intro seed first last slot hlo hhi hbound
  unfold verifyBytes
  have hpk_len : (publicKeyBytes seed first last).toArray.size = valueBytes := by
    simp only [List.size_toArray, publicKeyBytes]
    exact treeNode_length seed first last treeDepth 0
  have hpath_elem_len : ∀ x ∈ siblingPath seed first last slot.toNat, x.length = valueBytes := by
    intro x hx
    unfold siblingPath at hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨level, _, rfl⟩ := hx
    exact treeNode_length seed first last level _
  have hflat_len : (siblingPath seed first last slot.toNat).flatten.length = treeDepth * valueBytes := by
    rw [length_flatten_uniform valueBytes _ hpath_elem_len]
    simp [siblingPath]
  have hproof_len : (proveBytes seed first last slot.toNat).toArray.size = proofBytes := by
    simp only [List.size_toArray, proveBytes, List.length_append, secret_length, hflat_len, proofBytes]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm valueBytes treeDepth, Nat.add_comm]
  simp only [hpk_len, ↓reduceDIte, hproof_len]
  unfold verify
  simp only [beq_iff_eq]
  have hsec : (Proof.mk ⟨(proveBytes seed first last slot.toNat).toArray, hproof_len⟩).secret =
      secret seed slot.toNat := by
    unfold Proof.secret
    change (proveBytes seed first last slot.toNat).take valueBytes = secret seed slot.toNat
    unfold proveBytes
    rw [List.take_append_of_le_length (by rw [secret_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [secret_length]; exact Nat.le_refl _)]
  have hpath : (Proof.mk ⟨(proveBytes seed first last slot.toNat).toArray, hproof_len⟩).path =
      siblingPath seed first last slot.toNat := by
    unfold Proof.path
    apply List.ext_getElem
    · simp [siblingPath]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_range]
      change ((proveBytes seed first last slot.toNat).drop (valueBytes * (i + 1))).take valueBytes = _
      unfold proveBytes
      have hmul : valueBytes * (i + 1) = (secret seed slot.toNat).length + valueBytes * i := by
        rw [Nat.mul_add, Nat.mul_one, secret_length, Nat.add_comm]
      rw [hmul, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left]
      have hi' : i < (siblingPath seed first last slot.toNat).length := by
        simpa [siblingPath] using hi
      exact take_drop_flatten_uniform valueBytes _ i hpath_elem_len hi'
  rw [hsec, hpath]
  have hclimb := climb_treeNode seed first last slot.toNat hlo hhi treeDepth
  have hdiv : slot.toNat / 2 ^ treeDepth = 0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hhi hbound)
  rw [hdiv] at hclimb
  simpa [siblingPath, publicKeyBytes] using hclimb

/-- info: 'LeanVrf.verify_prove_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_prove_correct

end LeanVrf
