module

public import Spec.Schemes.LeanXmss
public import Scheme.Spec
import all Batteries.Data.List.Basic

/-!
# Equivalence between `ethereum/lean-xmss-specs` and `Spec.Schemes.LeanXmss`

Proves that instantiating the normative specification `leanXMSS.Spec.verify` (and
`(leanXMSS.Spec.scheme b).verify` for every pruning height `b ≤ 32`) from
`ethereum/lean-xmss-specs` (`v0.2`) with concrete `Keccak-f[1600]` produces the exact same
`Bool` as `LeanXmss.verify` from `formal/Spec/Schemes/LeanXmss.lean` — the function proved
equivalent to the Linux `x86_64` and `aarch64` assembly verifiers in `formal/Proofs/lean_sig_asm/`.

Combined with `XmssAsm.{X64,Arm}.theorems_hold`, `XmssAsm.{X64,Arm}.linkedElfVerifyConfined`, and
the EUF-CMA security theorems in `ethereum/lean-xmss-specs`, this closes the end-to-end formal
chain from the normative specification to the linked binary verifiers.
-/

@[expose] public section

namespace SpecEquiv

open OracleComp OracleSpec

/-- Instantiates the random permutation model's oracles with concrete `Keccak-f[1600]`.
Verification makes only forward permutation queries (no coins and no inverse queries). -/
def keccakFImpl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => leanXMSS.Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- Evaluates a `leanXMSS.Spec.Perm` computation under an oracle implementation `impl`. -/
def runWith (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)
    {α : Type} (c : leanXMSS.Spec.Perm α) : α :=
  Id.run (simulateQ impl c)

/-- Evaluates a `leanXMSS.Spec.Perm` computation over concrete `Keccak-f[1600]`. -/
def runKeccakF {α : Type} (c : leanXMSS.Spec.Perm α) : α :=
  runWith keccakFImpl c

/-! ## Evaluation rules for `runWith` -/

section Eval

variable (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)

private theorem runWith_pure {α : Type} (x : α) :
    runWith impl (pure x) = x := by
  simp [runWith]

private theorem runWith_bind {α β : Type} (c : leanXMSS.Spec.Perm α)
    (f : α → leanXMSS.Spec.Perm β) :
    runWith impl (c >>= f) = runWith impl (f (runWith impl c)) := by
  simp [runWith]

private theorem runWith_map {α β : Type} (f : α → β) (c : leanXMSS.Spec.Perm α) :
    runWith impl (f <$> c) = f (runWith impl c) := by
  simp [runWith]

private theorem runWith_queryPermutation
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (x : leanXMSS.Model.KeccakState) :
    runWith impl (leanXMSS.Model.queryPermutation x) = LeanVM.Semantics.keccakF1600 x := by
  simp [runWith, leanXMSS.Model.queryPermutation, hfwd]
  rfl

private theorem runWith_foldlM {α β : Type} (f : α → β → leanXMSS.Spec.Perm α)
    (init : α) (l : List β) :
    runWith impl (l.foldlM f init) = l.foldl (fun a b => runWith impl (f a b)) init := by
  induction l generalizing init with
  | nil => simp [runWith_pure]
  | cons hd tl ih =>
    simp [List.foldlM, List.foldl, runWith_bind, ih]

private theorem runWith_mapM {α β : Type} (f : α → leanXMSS.Spec.Perm β) (l : List α) :
    runWith impl (l.mapM f) = l.map (fun a => runWith impl (f a)) := by
  induction l with
  | nil => simp [runWith_pure]
  | cons hd tl ih =>
    rw [List.mapM_cons, runWith_bind, runWith_bind, runWith_pure, ih]
    rfl

/-! ## Keccak-256 and tweakable hash equivalence -/

private theorem runWith_absorbBlockWith
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (state : LeanVM.Semantics.KeccakState) (block : List UInt8) :
    runWith impl (leanXMSS.Keccak.absorbBlockWith leanXMSS.Model.queryPermutation state block) =
    Id.run (LeanVM.Protocol.KeccakHash.absorbBlockWith
      (fun s => (pure (LeanVM.Semantics.keccakF1600 s) : Id _)) state block) := by
  unfold leanXMSS.Keccak.absorbBlockWith LeanVM.Protocol.KeccakHash.absorbBlockWith
  rw [runWith_queryPermutation impl hfwd]
  rfl

private theorem runWith_absorbWith
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (k : Nat) (state : LeanVM.Semantics.KeccakState) (data : List UInt8) :
    runWith impl (leanXMSS.Keccak.absorbWith leanXMSS.Model.queryPermutation
      leanXMSS.Keccak.padFirst k state data) =
    Id.run (LeanVM.Protocol.KeccakHash.absorbWith
      (fun s => (pure (LeanVM.Semantics.keccakF1600 s) : Id _)) k state data) := by
  induction k generalizing state data with
  | zero =>
    unfold leanXMSS.Keccak.absorbWith LeanVM.Protocol.KeccakHash.absorbWith
    exact runWith_absorbBlockWith impl hfwd state _
  | succ k ih =>
    unfold leanXMSS.Keccak.absorbWith LeanVM.Protocol.KeccakHash.absorbWith
    rw [runWith_bind, runWith_absorbBlockWith impl hfwd]
    exact ih _ _

private theorem runWith_keccak256
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (data : List UInt8) :
    runWith impl (leanXMSS.Spec.keccak256 data) = HashSig.keccak data := by
  unfold leanXMSS.Spec.keccak256 leanXMSS.Keccak.keccak256With
  unfold HashSig.keccak LeanVM.Protocol.KeccakHash.keccak256 LeanVM.Protocol.KeccakHash.keccak256With
  rw [runWith_map, runWith_bind, runWith_absorbWith impl hfwd, runWith_pure]
  rfl

private theorem runWith_th
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (P a x : List UInt8) :
    runWith impl (leanXMSS.Spec.th P a x) = HashSig.th P a x := by
  unfold leanXMSS.Spec.th HashSig.th
  rw [runWith_map, runWith_keccak256 impl hfwd]
  rfl

end Eval

private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have hloop : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r h ih =>
      rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hi : i < bs.data.toList.length := by
        rw [Array.length_toList]; exact h
      have hget : bs.get! i = bs.data.toList[i] := by
        rw [ByteArray.get!, getElem!_pos bs.data i h]
        rfl
      rw [hget, List.cons_getElem_drop_succ]
    | case2 i r h =>
      have hi : bs.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt h
      rw [List.drop_of_length_le hi, List.append_nil]
  simpa [ByteArray.toList] using hloop 0 []

private theorem frame_eq : leanXMSS.Spec.FRAME = HashSig.frame LeanXmss.context := by
  have hstr : ("leanXMSS:160-v1" : String) =
      String.ofList ['l', 'e', 'a', 'n', 'X', 'M', 'S', 'S', ':', '1', '6', '0', '-', 'v', '1'] := by
    decide
  unfold leanXMSS.Spec.FRAME leanXMSS.Spec.CONTEXT HashSig.frame LeanXmss.context
  rw [hstr, String.toUTF8_eq_toByteArray, String.toByteArray_ofList, byteArray_toList_eq]
  simp only [List.utf8Encode, List.toList_data_toByteArray]
  decide

private theorem adrs_eq (typ kp w2 w3 : Nat) :
    leanXMSS.Spec.adrs typ kp w2 w3 = HashSig.address 0 0 typ kp w2 w3 := rfl

/-! ## Digit extraction (`digits` vs `base2b`) -/

private theorem keccak_length (data : List UInt8) : (HashSig.keccak data).length = 32 := by
  unfold HashSig.keccak LeanVM.Protocol.KeccakHash.digestBytes LeanVM.Protocol.KeccakHash.wordBytes
  simp

private theorem ofBigEndian_append (xs ys : List UInt8) :
    HashSig.ofBigEndian (xs ++ ys) =
    HashSig.ofBigEndian xs * 256 ^ ys.length + HashSig.ofBigEndian ys := by
  unfold HashSig.ofBigEndian
  rw [List.foldl_append]
  have hgen : ∀ (acc : Nat) (l : List UInt8),
      l.foldl (fun v (b : UInt8) => 256 * v + b.toNat) acc =
      acc * 256 ^ l.length + l.foldl (fun v (b : UInt8) => 256 * v + b.toNat) 0 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.zero_add, Nat.mul_zero]
      rw [ih (256 * acc + hd.toNat), ih hd.toNat]
      ring
  exact hgen _ ys

private theorem ofBigEndian_lt (xs : List UInt8) :
    HashSig.ofBigEndian xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [HashSig.ofBigEndian]
  | cons hd tl ih =>
    have hcons : hd :: tl = [hd] ++ tl := rfl
    rw [hcons, ofBigEndian_append]
    simp only [HashSig.ofBigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    have hhd : hd.toNat < 256 := hd.toNat_lt
    calc hd.toNat * 256 ^ tl.length + tl.foldl (fun v (b : UInt8) => 256 * v + b.toNat) 0
        < hd.toNat * 256 ^ tl.length + 256 ^ tl.length := Nat.add_lt_add_left ih _
      _ = (hd.toNat + 1) * 256 ^ tl.length := by ring
      _ ≤ 256 * 256 ^ tl.length := Nat.mul_le_mul_right _ hhd
      _ = 256 ^ (tl.length + 1) := by ring

private theorem base2b_digit_eq (d : List UInt8) (hd : d.length = 32) (i : Nat) (hi : i < 80) :
    (d.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4 =
    HashSig.ofBigEndian d / 2 ^ (8 * d.length - 2 * (i + 1)) % 4 := by
  set q := i / 4
  set r := i % 4
  have hq : q < 20 := by omega
  have hr : r < 4 := by omega
  have hqd : q < d.length := by omega
  have hget : d.getD q 0 = d[q] := by
    simp [List.getD_eq_getElem?_getD, hqd]
  rw [hget]
  have hsplit : d = d.take q ++ ([d[q]] ++ d.drop (q + 1)) := by
    have h2 : d.drop q = d[q] :: d.drop (q + 1) := List.drop_eq_getElem_cons hqd
    calc d = d.take q ++ d.drop q := (List.take_append_drop q d).symm
      _ = d.take q ++ ([d[q]] ++ d.drop (q + 1)) := by rw [h2]; rfl
  have hdrop_len : (d.drop (q + 1)).length = 31 - q := by
    simp [hd]
  have hbig : HashSig.ofBigEndian d =
      (HashSig.ofBigEndian (d.take q) * 256 + d[q].toNat) * 256 ^ (31 - q) +
      HashSig.ofBigEndian (d.drop (q + 1)) := by
    conv_lhs => rw [hsplit]
    rw [ofBigEndian_append, ofBigEndian_append]
    simp only [List.length_append, List.length_singleton, hdrop_len, HashSig.ofBigEndian,
      List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    have hpow : 256 ^ (1 + (31 - q)) = 256 * 256 ^ (31 - q) := by
      rw [Nat.pow_add, Nat.pow_one]
    rw [hpow]
    ring
  have hexp : 2 ^ (8 * d.length - 2 * (i + 1)) = 4 ^ (3 - r) * 256 ^ (31 - q) := by
    have hsub : 8 * d.length - 2 * (i + 1) = 2 * (3 - r) + 8 * (31 - q) := by omega
    rw [hsub, Nat.pow_add]
    have h4 : (2 : Nat) ^ (2 * (3 - r)) = 4 ^ (3 - r) := by rw [Nat.pow_mul]
    have h256 : (2 : Nat) ^ (8 * (31 - q)) = 256 ^ (31 - q) := by rw [Nat.pow_mul]
    rw [h4, h256]
  rw [hbig, hexp]
  have hrem_lt : HashSig.ofBigEndian (d.drop (q + 1)) < 256 ^ (31 - q) := by
    simpa [hdrop_len] using ofBigEndian_lt (d.drop (q + 1))
  have hpow256_pos : 0 < 256 ^ (31 - q) := Nat.pos_of_ne_zero (by positivity)
  have hdiv1 :
      ((HashSig.ofBigEndian (d.take q) * 256 + d[q].toNat) * 256 ^ (31 - q) +
        HashSig.ofBigEndian (d.drop (q + 1))) / (4 ^ (3 - r) * 256 ^ (31 - q)) =
      (HashSig.ofBigEndian (d.take q) * 256 + d[q].toNat) / 4 ^ (3 - r) := by
    rw [Nat.mul_comm (4 ^ (3 - r)) (256 ^ (31 - q)), ← Nat.div_div_eq_div_mul]
    rw [Nat.add_comm ((HashSig.ofBigEndian (d.take q) * 256 + d[q].toNat) * 256 ^ (31 - q))]
    rw [Nat.add_mul_div_right _ _ hpow256_pos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  rw [hdiv1]
  have h256_split : 256 = (4 * 4 ^ r) * 4 ^ (3 - r) := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with hr0 | hr1 | hr2 | hr3
    · simp [hr0]
    · simp [hr1]
    · simp [hr2]
    · simp [hr3]
  have hpow4_pos : 0 < 4 ^ (3 - r) := Nat.pos_of_ne_zero (by positivity)
  have hmul : HashSig.ofBigEndian (d.take q) * 256 + d[q].toNat =
      d[q].toNat + (HashSig.ofBigEndian (d.take q) * (4 * 4 ^ r)) * 4 ^ (3 - r) := by
    conv_lhs => rw [h256_split]
    ring
  rw [hmul, Nat.add_mul_div_right _ _ hpow4_pos]
  have hmod : (d[q].toNat / 4 ^ (3 - r) + HashSig.ofBigEndian (d.take q) * (4 * 4 ^ r)) % 4 =
      d[q].toNat / 4 ^ (3 - r) % 4 := by
    have : HashSig.ofBigEndian (d.take q) * (4 * 4 ^ r) =
        4 * (HashSig.ofBigEndian (d.take q) * 4 ^ r) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  exact hmod.symm

private theorem runWith_digits
    (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (P root : List UInt8) (e : Nat)
    (m : HashSig.Message) (R : List UInt8) :
    runWith impl (leanXMSS.Spec.digits P root e m.bytes.toList R) =
    HashSig.base2b (HashSig.keccak (LeanXmss.digestInput R P root m e)) 2 LeanXmss.chainCount := by
  unfold leanXMSS.Spec.digits HashSig.base2b LeanXmss.digestInput
  rw [runWith_bind, runWith_pure, runWith_keccak256 impl hfwd]
  have hinput :
      R ++ P ++ root ++ leanXMSS.Spec.FRAME ++ m.bytes.toList ++ leanXMSS.Spec.be 4 e =
      R ++ P ++ root ++ HashSig.frame LeanXmss.context ++ m.bytes.toList ++ HashSig.bigEndian 4 e := by
    rw [frame_eq]; rfl
  rw [hinput]
  set d := HashSig.keccak
    (R ++ P ++ root ++ HashSig.frame LeanXmss.context ++ m.bytes.toList ++ HashSig.bigEndian 4 e)
  have hd : d.length = 32 := keccak_length _
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  exact base2b_digit_eq d hd i hi

/-! ## Chunking equivalence (`List.toChunks` vs `HashSig.chunks`) -/

private theorem toChunks_go {α : Type} (n : Nat) (hn : 0 < n) :
    ∀ (xs : List α) (acc₁ : Array α) (acc₂ : Array (List α)),
      acc₁.size ≤ n →
      List.toChunks.go n xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n - acc₁.size)) ::
        List.toChunks n (xs.drop (n - acc₁.size))
  | [], acc₁, acc₂, _ => by simp [List.toChunks.go, List.toChunks]
  | x :: xs, acc₁, acc₂, h => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.toChunks.go]
    split
    · next heq =>
      have heq' : acc₁.size = k + 1 := by simpa using heq
      rw [toChunks_go (k + 1) hn xs _ _ (by simp)]
      rw [heq', Nat.sub_self, List.take_zero, List.drop_zero, List.toChunks,
        toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
      · simp
      · exact Nat.succ_ne_zero k
    · next hne =>
      have hne' : acc₁.size ≠ k + 1 := by simpa using hne
      rw [toChunks_go (k + 1) hn xs _ _ (by simp; omega)]
      obtain ⟨j, hj⟩ : ∃ j, k + 1 - acc₁.size = j + 1 := ⟨k - acc₁.size, by omega⟩
      have hj' : k + 1 - (acc₁.size + 1) = j := by omega
      simp [hj, hj']

private theorem toChunks_eq_cons {α : Type} (n : Nat) (hn : 0 < n) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [List.toChunks, toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
    · simp
    · exact Nat.succ_ne_zero k

private theorem toChunks_eq_chunks (count size : Nat) (hsize : 0 < size)
    (xs : HashSig.Bytes) (hlen : xs.length = count * size) :
    xs.toChunks size = HashSig.chunks count size xs := by
  induction count generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp [List.toChunks, HashSig.chunks]
  | succ count ih =>
    have hne : xs ≠ [] := by
      intro h; subst h; simp at hlen; omega
    rw [toChunks_eq_cons size hsize xs hne]
    have hdrop_len : (xs.drop size).length = count * size := by
      rw [List.length_drop, hlen]
      have : (count + 1) * size = count * size + size := by ring
      omega
    rw [ih (xs.drop size) hdrop_len]
    unfold HashSig.chunks
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, List.drop_zero, Function.comp_def, List.drop_drop]
    congr 1
    apply List.map_congr_left
    intro i _
    have hmul : size + size * i = size * (i + 1) := by ring
    rw [hmul]

/-! ## Chain, WOTS leaf, climb, and main verification equivalence -/

private theorem runWith_chain
    (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (P : List UInt8) (e i : Nat) (value : List UInt8)
    (start stop : Nat) :
    runWith impl (leanXMSS.Spec.chain P e i value start stop) =
    HashSig.chain P 0 0 e i value start stop := by
  unfold leanXMSS.Spec.chain HashSig.chain
  rw [runWith_foldlM]
  congr 1
  funext v j
  rw [runWith_th impl hfwd, adrs_eq]
  rfl

private theorem runWith_climb
    (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (P : List UInt8) (leaf : List UInt8) (e : Nat)
    (path : List (List UInt8)) :
    runWith impl (leanXMSS.Spec.climb (leanXMSS.Spec.treeNode P) leaf e path) =
    HashSig.climb (HashSig.treeNode P 0 0) leaf e path := by
  unfold leanXMSS.Spec.climb HashSig.climb
  rw [runWith_foldlM]
  congr 1
  funext v p
  unfold leanXMSS.Spec.treeNode HashSig.treeNode
  rw [runWith_th impl hfwd, adrs_eq]
  rfl

/-- Main theorem: for **any** oracle implementation `impl` whose forward permutation is concrete
`Keccak-f[1600]` (regardless of how coins or inverse queries are handled — verification never
invokes them), instantiating `ethereum/lean-xmss-specs`'s `leanXMSS.Spec.verify` is identical to
`LeanXmss.verify` (the specification proved equivalent to the Linux `x86_64` and `aarch64`
assembly verifiers). -/
theorem verify_eq_spec_of_impl
    (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (pk : LeanXmss.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) :
    runWith impl (leanXMSS.Spec.verify pk.bytes.toList m.bytes.toList sig.bytes.toList) =
    LeanXmss.verify pk m sig := by
  unfold leanXMSS.Spec.verify LeanXmss.verify
  dsimp only
  have hpk : pk.bytes.toList.length = 2 * leanXMSS.Spec.N := by simp [leanXMSS.Spec.N]
  have hm : m.bytes.toList.length = leanXMSS.Spec.MSG_LEN := by simp [leanXMSS.Spec.MSG_LEN]
  have hsig : sig.bytes.toList.length = leanXMSS.Spec.SIG := by
    simpa [leanXMSS.Spec.SIG, leanXMSS.Spec.N, leanXMSS.Spec.V, leanXMSS.Spec.H,
      LeanXmss.signatureByteCount, HashSig.valueBytes, LeanXmss.chainCount, LeanXmss.logLifetime]
      using sig.bytes.length_toList
  rw [ite_eq_right (by simp [hpk, hm, hsig])]
  unfold leanXMSS.Spec.wotsPkFromSig
  rw [runWith_bind, runWith_bind, runWith_digits impl hfwd]
  have hP : pk.bytes.toList.take leanXMSS.Spec.N = pk.parameter := rfl
  have hroot : pk.bytes.toList.drop leanXMSS.Spec.N = pk.root := rfl
  have he : leanXMSS.Spec.toNat (sig.bytes.toList.take 4) = sig.leafIndex := rfl
  have hR : (sig.bytes.toList.drop 4).take leanXMSS.Spec.N = sig.randomizer := rfl
  rw [hP, hroot, he, hR]
  set x := HashSig.base2b
    (HashSig.keccak (LeanXmss.digestInput sig.randomizer pk.parameter pk.root m sig.leafIndex))
    2 LeanXmss.chainCount
  by_cases hsum : x.sum ≠ LeanXmss.targetSum
  · have hsum' : x.sum ≠ leanXMSS.Spec.T := hsum
    rw [ite_eq_left hsum', ite_eq_left hsum]
    simp [runWith_pure]
  · have hsum' : ¬(x.sum ≠ leanXMSS.Spec.T) := hsum
    rw [ite_eq_right hsum', ite_eq_right hsum]
    rw [runWith_bind, runWith_map, runWith_mapM, runWith_th impl hfwd]
    have hval_chunks :
        leanXMSS.Spec.chunks
          ((sig.bytes.toList.drop (4 + leanXMSS.Spec.N)).take (leanXMSS.Spec.V * leanXMSS.Spec.N))
          leanXMSS.Spec.N =
        sig.chainValues := by
      unfold leanXMSS.Spec.chunks LeanXmss.Signature.chainValues
      have hlen :
          ((sig.bytes.toList.drop (4 + leanXMSS.Spec.N)).take (leanXMSS.Spec.V * leanXMSS.Spec.N)).length =
          LeanXmss.chainCount * HashSig.valueBytes := by
        rw [List.length_take, List.length_drop, hsig]
        decide
      have hN : leanXMSS.Spec.N = HashSig.valueBytes := rfl
      rw [hN] at hlen ⊢
      rw [toChunks_eq_chunks LeanXmss.chainCount HashSig.valueBytes (by decide) _ hlen]
      unfold HashSig.chunks
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      rw [List.drop_take, List.take_take]
      have hmin : min HashSig.valueBytes (leanXMSS.Spec.V * HashSig.valueBytes - HashSig.valueBytes * i) =
          HashSig.valueBytes := by
        simp only [leanXMSS.Spec.V, HashSig.valueBytes, LeanXmss.chainCount] at hi ⊢
        omega
      rw [hmin]
    have hpath_chunks :
        leanXMSS.Spec.chunks
          (sig.bytes.toList.drop (4 + leanXMSS.Spec.N + leanXMSS.Spec.V * leanXMSS.Spec.N))
          leanXMSS.Spec.N =
        sig.path := by
      unfold leanXMSS.Spec.chunks LeanXmss.Signature.path
      have hlen :
          (sig.bytes.toList.drop (4 + leanXMSS.Spec.N + leanXMSS.Spec.V * leanXMSS.Spec.N)).length =
          LeanXmss.logLifetime * HashSig.valueBytes := by
        rw [List.length_drop, hsig]
        decide
      have hN : leanXMSS.Spec.N = HashSig.valueBytes := rfl
      rw [hN] at hlen ⊢
      rw [toChunks_eq_chunks LeanXmss.logLifetime HashSig.valueBytes (by decide) _ hlen]
      rfl
    rw [hval_chunks]
    have hends :
        sig.chainValues.zipIdx.map
          (fun a => runWith impl (leanXMSS.Spec.chain pk.parameter sig.leafIndex a.2 a.1
            (x.getD a.2 0) (leanXMSS.Spec.W - 1))) =
        sig.chainValues.zipIdx.map
          (fun p => HashSig.chain pk.parameter 0 0 sig.leafIndex p.2 p.1
            (x.getD p.2 0) (LeanXmss.chainLength - 1)) := by
      apply List.map_congr_left
      intro p _
      exact runWith_chain impl hfwd pk.parameter sig.leafIndex p.2 p.1
        (x.getD p.2 0) (LeanXmss.chainLength - 1)
    rw [hends, adrs_eq]
    simp only [runWith_bind, runWith_pure]
    rw [hpath_chunks, runWith_climb impl hfwd]
    rfl

/-- Concrete specialization of `verify_eq_spec_of_impl` for `keccakFImpl`. -/
theorem verify_eq_spec (pk : LeanXmss.PublicKey) (m : HashSig.Message)
    (sig : LeanXmss.Signature) :
    runKeccakF (leanXMSS.Spec.verify pk.bytes.toList m.bytes.toList sig.bytes.toList) =
    LeanXmss.verify pk m sig :=
  verify_eq_spec_of_impl keccakFImpl (fun _ => rfl) pk m sig

/-- Corollary for the full `SignatureScheme` record `(leanXMSS.Spec.scheme b).verify`, for every
pruning height `b ≤ 32` and every oracle implementation whose forward permutation is
`Keccak-f[1600]`. -/
theorem scheme_verify_eq_spec
    (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)
    (hfwd : ∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x)
    (b : Fin (leanXMSS.Spec.H + 1))
    (pk : LeanXmss.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature) :
    runWith impl ((leanXMSS.Spec.scheme b).verify pk.bytes.toList m.bytes sig.bytes.toList) =
    LeanXmss.verify pk m sig :=
  verify_eq_spec_of_impl impl hfwd pk m sig

/-- info: 'SpecEquiv.verify_eq_spec_of_impl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_eq_spec_of_impl

/-- info: 'SpecEquiv.verify_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_eq_spec

/-- info: 'SpecEquiv.scheme_verify_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scheme_verify_eq_spec

end SpecEquiv
