module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# The specification's sponge

The absorbing phase as a fold over whole blocks, and the squeezed bytes one by one.
-/

@[expose] public section

namespace EthXmssKeygen.Sponge

open leanXMSS leanXMSS.Keccak leanXMSS.Model

/-- A state with a block XORed into its rate. -/
def xorRate (s : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i => if i.val < 17 then lane s i ^^^ littleEndianLane block i else lane s i

/-- A state after one whole block. -/
def absorbBlock (s : KeccakState) (block : List UInt8) : KeccakState :=
  keccakF1600 (xorRate s block)

/-- A state after `k` whole blocks of `data`. -/
def absorbBlocks : ℕ → KeccakState → List UInt8 → KeccakState
  | 0, s, _ => s
  | k + 1, s, data => absorbBlocks k (absorbBlock s (data.take 136)) (data.drop 136)

/-- The initial state after the whole blocks of `data`. -/
def absorbed (data : List UInt8) : KeccakState :=
  absorbBlocks (data.length / 136) (Vector.replicate 25 0) data

/-- The bytes of `data` after its whole blocks. -/
def leftover (data : List UInt8) : List UInt8 := data.drop (136 * (data.length / 136))

private theorem leftover_length (data : List UInt8) :
    (leftover data).length = data.length % 136 := by
  simp only [leftover, List.length_drop]; omega

private theorem absorbBlocks_append (k : ℕ) (s : KeccakState) (d e : List UInt8)
    (h : 136 * k ≤ d.length) : absorbBlocks k s (d ++ e) = absorbBlocks k s d := by
  induction k generalizing s d with
  | zero => rfl
  | succ k ih =>
    simp only [absorbBlocks]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ih _ _ (by simp only [List.length_drop]; omega)]

private theorem absorbBlocks_succ (k : ℕ) (s : KeccakState) (d : List UInt8) :
    absorbBlocks (k + 1) s d =
      absorbBlock (absorbBlocks k s d) ((d.drop (136 * k)).take 136) := by
  induction k generalizing s d with
  | zero => simp [absorbBlocks]
  | succ k ih =>
    rw [absorbBlocks, ih, absorbBlocks, List.drop_drop]
    congr 3
    ring_nf

/-- Bytes that do not fill the block stay in the leftover. -/
theorem absorbed_append_lt (data d : List UInt8) (h : data.length % 136 + d.length < 136) :
    absorbed (data ++ d) = absorbed data ∧ leftover (data ++ d) = leftover data ++ d := by
  have hq : (data ++ d).length / 136 = data.length / 136 := by
    simp only [List.length_append]; omega
  refine ⟨?_, ?_⟩
  · rw [absorbed, hq, absorbBlocks_append _ _ _ _ (by omega), absorbed]
  · rw [leftover, hq, List.drop_append_of_le_length (by omega), leftover]

/-- Bytes that fill the block are absorbed with the leftover. -/
theorem absorbed_append_eq (data d : List UInt8) (h : data.length % 136 + d.length = 136) :
    absorbed (data ++ d) = absorbBlock (absorbed data) (leftover data ++ d) ∧
      leftover (data ++ d) = [] := by
  have hq : (data ++ d).length / 136 = data.length / 136 + 1 := by
    simp only [List.length_append]; omega
  refine ⟨?_, ?_⟩
  · rw [absorbed, hq, absorbBlocks_succ, absorbBlocks_append _ _ _ _ (by omega),
      List.drop_append_of_le_length (by omega), List.take_of_length_le, absorbed, leftover]
    simp only [List.length_append, List.length_drop]; omega
  · apply List.eq_nil_of_length_eq_zero
    rw [leftover_length]; simp only [List.length_append]; omega

/-- The absorbing phase is the whole blocks, then the padded leftover. -/
private theorem absorbWith_eq (first : UInt8) (k : ℕ) (s : KeccakState) (d : List UInt8) :
    Id.run (absorbWith (fun s => pure (keccakF1600 s)) first k s d) =
      absorbBlock (absorbBlocks k s d) (padBlock first (d.drop (136 * k))) := by
  induction k generalizing s d with
  | zero => simp [absorbWith, absorbBlockWith, absorbBlock, xorRate, absorbBlocks]
  | succ k ih =>
    simp only [absorbWith, Id.run_bind, ih, absorbBlocks, List.drop_drop]
    congr 2
    rw [show rate + 136 * k = 136 * (k + 1) by simp only [rate]; ring]

theorem keccak256_eq (data : List UInt8) :
    digestBytes (keccak256 data) = (List.range 4).flatMap fun i =>
      wordBytes (lane (absorbBlock (absorbed data) (padBlock padFirst (leftover data))) i) := by
  simp only [keccak256, keccak256With, Id.run_bind, absorbWith_eq, Id.run_pure, digestBytes]
  rfl

/-- Byte `j` of the stream squeezed from a state. -/
def squeezeByte (s : KeccakState) (j : ℕ) : UInt8 :=
  (wordBytes (lane (keccakF1600^[j / 136] s) (j % 136 / 8))).getD (j % 8) 0

theorem squeezeByte_of_lt (s : KeccakState) (j : ℕ) (h : j < 136) :
    squeezeByte s j = (wordBytes (lane s (j / 8))).getD (j % 8) 0 := by
  rw [squeezeByte, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Function.iterate_zero, id_eq]

/-- After one more permutation, the stream is 136 bytes further. -/
theorem squeezeByte_add (s : KeccakState) (j : ℕ) :
    squeezeByte s (j + 136) = squeezeByte (keccakF1600 s) j := by
  rw [squeezeByte, squeezeByte, show (j + 136) / 136 = j / 136 + 1 by omega,
    show (j + 136) % 136 = j % 136 by omega, show (j + 136) % 8 = j % 8 by omega,
    Function.iterate_succ_apply]

private theorem squeezeWith_getD (more : ℕ) (s : KeccakState) (j : ℕ) (h : j < 136 * (more + 1)) :
    ((Id.run (squeezeWith (fun s => pure (keccakF1600 s)) more s)).flatMap Vector.toList).getD j 0
      = squeezeByte s j := by
  have first : ∀ s : KeccakState, ∀ j < 136, (rateBytes s).toList.getD j 0 = squeezeByte s j := by
    intro s j hj
    have h1 : j / 136 = 0 := by omega
    have h2 : j % 136 = j := by omega
    simp [rateBytes, squeezeByte, List.getD_eq_getElem?_getD, hj, h1, h2]
  induction more generalizing s j with
  | zero => simpa [squeezeWith] using first s j (by omega)
  | succ k ih =>
    simp only [squeezeWith, Id.run_bind, Id.run_pure, List.flatMap_cons]
    by_cases hj : j < 136
    · rw [List.getD_append _ _ _ _ (by simpa using hj), first s j hj]
    · rw [List.getD_append_right _ _ _ _ (by simpa using hj)]
      simp only [Vector.length_toList]
      rw [ih _ _ (by omega)]
      have h1 : j / 136 = (j - 136) / 136 + 1 := by omega
      have h2 : (j - 136) % 136 = j % 136 := by omega
      have h3 : (j - 136) % 8 = j % 8 := by omega
      simp only [squeezeByte, h1, h2, h3, Function.iterate_succ_apply]

theorem shake256_getElem (data : List UInt8) (n j : ℕ) (h : j < n) :
    (shake256 data n).toList[j]'(by simpa using h) =
      squeezeByte (absorbBlock (absorbed data) (padBlock shakePadFirst (leftover data))) j := by
  simp only [shake256, shake256With, Id.run_bind, absorbWith_eq, Id.run_pure,
    Vector.getElem_toList, Vector.getElem_ofFn]
  rw [squeezeWith_getD _ _ _ (by simp only [rate]; omega)]
  rfl

/-- The padded block, byte by byte. -/
theorem padBlock_getElem? (first : UInt8) (l : List UInt8) (hl : l.length < 136) (j : ℕ) :
    (padBlock first l)[j]? = if j < 136 then
      some ((if j < l.length then l.getD j 0 else 0) ^^^ (if j = l.length then first else 0) ^^^
        (if j = 135 then padLast else 0)) else none := by
  simp only [padBlock, rate, List.getElem?_modify, List.getElem?_append, List.getElem?_replicate]
  grind

end EthXmssKeygen.Sponge
