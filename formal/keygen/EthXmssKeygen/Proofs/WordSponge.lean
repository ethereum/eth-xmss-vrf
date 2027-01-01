module

public import EthXmssKeygen.Proofs.Lanes

/-!
# The sponge as a stream

Absorbing a message byte by byte at a running position, and squeezing it word by word. A word that
lies inside one lane goes in with one XOR, which is how the kernels feed their sponges.
-/

@[expose] public section

open leanXMSS

namespace EthXmssKeygen.Wots

/-! ### Little-endian numbers -/

theorem leNat_zeros (n : ℕ) : leNat (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, leNat_cons, ih]

/-- Word `i` of a byte string, in little-endian order, zero past the end. -/
def word (l : Spec.Bytes) (i : ℕ) : ℕ := leNat ((l.drop (8 * i)).take 8)

theorem word_eq (l : Spec.Bytes) (i : ℕ) : word l i = leNat l / 2 ^ (64 * i) % 2 ^ 64 := by
  rw [word, leNat_take, leNat_drop, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul]
  congr 3; ring

/-! ### Absorbing -/

/-- XORs a number into lane `i`. -/
def xorLane (s : Model.KeccakState) (i v : ℕ) : Model.KeccakState :=
  Vector.ofFn fun j => if j.val = i then Keccak.lane s j ^^^ UInt64.ofNat v else Keccak.lane s j

/-- The state after one more byte, at position `q` of the message. -/
def absorbByte (q : ℕ) (s : Model.KeccakState) (b : UInt8) : Model.KeccakState :=
  let s' := xorLane s (q % 136 / 8) (b.toNat * 256 ^ (q % 8))
  if q % 136 = 135 then Keccak.keccakF1600 s' else s'

/-- The state after the bytes `l`, the first one at position `q` of the message. -/
def absorbFrom : ℕ → Model.KeccakState → Spec.Bytes → Model.KeccakState
  | _, s, [] => s
  | q, s, b :: l => absorbFrom (q + 1) (absorbByte q s b) l

theorem absorbFrom_append (q : ℕ) (s : Model.KeccakState) (x y : Spec.Bytes) :
    absorbFrom q s (x ++ y) = absorbFrom (q + x.length) (absorbFrom q s x) y := by
  induction x generalizing q s with
  | nil => rfl
  | cons b x ih =>
    simp only [List.cons_append, absorbFrom, ih, List.length_cons]
    congr 1; omega

theorem state_ext {s t : Model.KeccakState}
    (h : ∀ i, i < 25 → Keccak.lane s i = Keccak.lane t i) : s = t := by
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [Keccak.lane, Array.getD, hi] using this

theorem lane_xorLane (s : Model.KeccakState) (i v j : ℕ) (hj : j < 25) :
    Keccak.lane (xorLane s i v) j =
      if j = i then Keccak.lane s j ^^^ UInt64.ofNat v else Keccak.lane s j := by
  simp [xorLane, lane_ofFn, hj]

private theorem xorLane_zero (s : Model.KeccakState) (i : ℕ) : xorLane s i 0 = s := by
  apply state_ext; intro j hj; rw [lane_xorLane _ _ _ _ hj]; split <;> simp

private theorem add_eq_xor {a b k : ℕ} (h : a < 2 ^ k) : a + 2 ^ k * b = a ^^^ (2 ^ k * b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [add_comm, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases hi : i < k
  · simp [hi, Nat.not_le.2 hi]
  · have : a.testBit i = false :=
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this, Nat.le_of_not_lt hi]

private theorem xorLane_xorLane (s : Model.KeccakState) (i : ℕ) {a b k : ℕ} (h : a < 2 ^ k) :
    xorLane (xorLane s i a) i (2 ^ k * b) = xorLane s i (a + 2 ^ k * b) := by
  apply state_ext; intro j hj
  simp only [lane_xorLane _ _ _ _ hj, add_eq_xor h, UInt64.ofNat_xor]
  split <;> simp [UInt64.xor_assoc]

/-- Bytes that lie inside one lane go in with one XOR, then a permutation at the end of a block. -/
theorem absorbFrom_piece (q : ℕ) (s : Model.KeccakState) (x : Spec.Bytes) (hx : x ≠ [])
    (h : q % 8 + x.length ≤ 8) :
    absorbFrom q s x =
      let s' := xorLane s (q % 136 / 8) (leNat x * 256 ^ (q % 8))
      if (q + x.length) % 136 = 0 then Keccak.keccakF1600 s' else s' := by
  induction x generalizing q s with
  | nil => exact absurd rfl hx
  | cons b x ih =>
    rw [absorbFrom]
    by_cases hx' : x = []
    · subst hx'
      have : (q + 1) % 136 = 0 ↔ q % 136 = 135 := by omega
      simp [absorbFrom, absorbByte, leNat_cons, this]
    · have hpos := List.length_pos_iff.2 hx'
      rw [List.length_cons] at h
      rw [ih _ _ hx' (by omega)]
      have e1 : (q + 1) % 136 / 8 = q % 136 / 8 := by omega
      have e2 : (q + 1) % 8 = q % 8 + 1 := by omega
      have e3 : q + 1 + x.length = q + (b :: x).length := by simp; omega
      have e4 : ¬ q % 136 = 135 := by omega
      have e5 : leNat x * 256 ^ (q % 8 + 1) = 2 ^ (8 * (q % 8 + 1)) * leNat x := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; ring
      have e6 : leNat (b :: x) * 256 ^ (q % 8) =
          b.toNat * 256 ^ (q % 8) + 2 ^ (8 * (q % 8 + 1)) * leNat x := by
        rw [← e5, leNat_cons, pow_succ]; ring
      have e7 : b.toNat * 256 ^ (q % 8) < 2 ^ (8 * (q % 8 + 1)) := by
        rw [pow_mul, show (2 : ℕ) ^ 8 = 256 by norm_num, pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left b.toNat_lt (by positivity)
      simp only [absorbByte, e1, e2, e3, e4, ↓reduceIte, e5, e6, xorLane_xorLane _ _ e7]

/-- Zeros change nothing before the end of the block. -/
theorem absorbFrom_zeros (q n : ℕ) (s : Model.KeccakState) (h : q % 136 + n < 136) :
    absorbFrom q s (List.replicate n 0) = s := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have e : ¬ q % 136 = 135 := by omega
    rw [List.replicate_succ, absorbFrom, absorbByte]
    simp only [UInt8.toNat_zero, zero_mul, xorLane_zero, e, ↓reduceIte]
    exact ih (q + 1) (by omega)

/-! ### Whole blocks -/

/-- The state with a block, or the start of one, XORed in. -/
def xorWords (s : Model.KeccakState) (x : Spec.Bytes) : Model.KeccakState :=
  Vector.ofFn fun i => Keccak.lane s i ^^^ UInt64.ofNat (word x i)

private theorem word_snoc (x : Spec.Bytes) (b : UInt8) (i : ℕ) :
    word (x ++ [b]) i =
      if i = x.length / 8 then word x i + 2 ^ (8 * (x.length % 8)) * b.toNat else word x i := by
  simp only [word]
  split
  · rename_i h
    rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega),
      leNat_append, List.take_of_length_le (by simp; omega), List.length_drop,
      show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    simp only [leNat_cons, leNat_nil, mul_zero, add_zero]
    congr 4; omega
  · rename_i h
    rcases Nat.lt_or_ge (x.length) (8 * i) with h' | h'
    · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by omega)]
    · rw [List.drop_append_of_le_length h', List.take_append_of_le_length (by simp; omega)]

private theorem word_last_lt (x : Spec.Bytes) :
    word x (x.length / 8) < 2 ^ (8 * (x.length % 8)) := by
  have := leNat_lt ((x.drop (8 * (x.length / 8))).take 8)
  rw [pow_mul]
  refine this.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  simp; omega

private theorem xorWords_snoc (s : Model.KeccakState) (x : Spec.Bytes) (b : UInt8) :
    xorLane (xorWords s x) (x.length / 8) (b.toNat * 256 ^ (x.length % 8)) =
      xorWords s (x ++ [b]) := by
  apply state_ext; intro j hj
  have e : b.toNat * 256 ^ (x.length % 8) = 2 ^ (8 * (x.length % 8)) * b.toNat := by
    rw [pow_mul]; ring
  rw [lane_xorLane _ _ _ _ hj, e]
  simp only [xorWords, lane_ofFn, hj, ↓reduceDIte, word_snoc]
  split
  · rename_i h; subst h
    rw [add_eq_xor (word_last_lt x), UInt64.ofNat_xor, UInt64.xor_assoc]
  · rfl

/-- The start of a block is XORed in as it is. -/
theorem absorbFrom_lt (s : Model.KeccakState) (x : Spec.Bytes) (h : x.length < 136) :
    absorbFrom 0 s x = xorWords s x := by
  induction x using List.reverseRecOn with
  | nil => apply state_ext; intro j hj; simp [absorbFrom, xorWords, lane_ofFn, hj, word]
  | append_singleton x b ih =>
    simp only [List.length_append, List.length_singleton] at h
    have e1 : x.length % 136 = x.length := by omega
    have e2 : ¬ x.length = 135 := by omega
    rw [absorbFrom_append, ih (by omega)]
    simp only [absorbFrom, absorbByte, zero_add, e1, e2, ↓reduceIte, xorWords_snoc]

/-- A whole block is XORed in, then the state is permuted. -/
theorem absorbFrom_block (s : Model.KeccakState) (x : Spec.Bytes) (h : x.length = 136) :
    absorbFrom 0 s x = Keccak.keccakF1600 (xorWords s x) := by
  obtain ⟨y, b, rfl⟩ := List.eq_nil_or_concat x |>.resolve_left (by rintro rfl; simp at h)
  simp only [List.length_append, List.length_singleton, List.concat_eq_append] at h ⊢
  have e : y.length = 135 := by omega
  have := xorWords_snoc s y b
  rw [e] at this
  rw [absorbFrom_append, absorbFrom_lt _ _ (by omega)]
  simp only [absorbFrom, absorbByte, zero_add, e, Nat.reduceMod, ↓reduceIte, this]

private theorem absorbFrom_add_block (q : ℕ) (s : Model.KeccakState) (x : Spec.Bytes) :
    absorbFrom (q + 136) s x = absorbFrom q s x := by
  induction x generalizing q s with
  | nil => rfl
  | cons b x ih =>
    have e1 : (q + 136) % 136 = q % 136 := by omega
    have e2 : (q + 136) % 8 = q % 8 := by omega
    rw [absorbFrom, absorbFrom, show q + 136 + 1 = q + 1 + 136 by omega, ih]
    simp only [absorbByte, e1, e2]

/-- The padding after a message whose last block holds `r` bytes. -/
def padding (first : UInt8) (r : ℕ) : Spec.Bytes := first :: List.replicate (134 - r) 0 ++ [0x80]

theorem padBlock_eq (first : UInt8) (x : Spec.Bytes) (h : x.length < 135) :
    Keccak.padBlock first x = x ++ padding first x.length := by
  rw [EthXmssKeygen.padBlock_eq _ _ h]; rfl

private theorem absorbBlock_eq (s : Model.KeccakState) (x : Spec.Bytes) (h : x.length = 136) :
    Id.run (Keccak.absorbBlockWith (fun s => pure (Keccak.keccakF1600 s)) s x) =
      absorbFrom 0 s x := by
  rw [absorbFrom_block s x h]
  simp only [Keccak.absorbBlockWith, Id.run_pure]
  refine congrArg Keccak.keccakF1600 (state_ext fun i hi => ?_)
  have e : Keccak.littleEndianLane x i = UInt64.ofNat (word x i) := by
    apply UInt64.toNat_inj.1
    rw [littleEndianLane_toNat, UInt64.toNat_ofNat', word_eq, Nat.mod_mod, ← word_eq, word]
  simp only [lane_ofFn, hi, ↓reduceDIte, xorWords]
  split
  · rw [e]
  · rw [word, List.drop_of_length_le (by omega)]; simp

/-- The specification's sponge absorbs the padded message as one stream. -/
theorem absorbWith_eq (first : UInt8) (s : Model.KeccakState) (data : Spec.Bytes)
    (h : data.length % 136 < 135) :
    Id.run (Keccak.absorbWith (fun s => pure (Keccak.keccakF1600 s)) first (data.length / 136)
      s data) = absorbFrom 0 s (data ++ padding first (data.length % 136)) := by
  generalize hk : data.length / 136 = k
  induction k generalizing s data with
  | zero =>
    have e : data.length % 136 = data.length := by omega
    rw [e] at h ⊢
    rw [Keccak.absorbWith, absorbBlock_eq, padBlock_eq _ _ h]
    rw [padBlock_eq _ _ h]; simp [padding]; omega
  | succ k ih =>
    have e : (data.drop 136).length % 136 = data.length % 136 := by simp; omega
    have := ih (absorbFrom 0 s (data.take 136)) (data.drop 136) (by omega) (by simp; omega)
    rw [e] at this
    conv_rhs => rw [← List.take_append_drop 136 data, List.append_assoc, absorbFrom_append,
      List.length_take_of_le (by omega), absorbFrom_add_block, List.take_append_drop]
    rw [← this, Keccak.absorbWith, ← absorbBlock_eq _ _ (by simp; omega)]
    rfl

/-! ### Squeezing -/

private theorem squeezeWith_eq (more : ℕ) (s : Model.KeccakState) :
    Id.run (Keccak.squeezeWith (fun s => pure (Keccak.keccakF1600 s)) more s) =
      (List.range (more + 1)).map fun j => Keccak.rateBytes (Keccak.keccakF1600^[j] s) := by
  induction more generalizing s with
  | zero => simp [Keccak.squeezeWith]
  | succ more ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Keccak.squeezeWith, pure_bind, Id.run_bind, ih, Id.run_pure]
    rfl

private theorem flatten_getD (n : ℕ) (g : ℕ → Vector UInt8 136) (j : ℕ) (hj : j < 136 * n) :
    (((List.range n).map g).flatMap Vector.toList).getD j 0 =
      (g (j / 136)).toList.getD (j % 136) 0 := by
  induction n generalizing g j with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons]
    by_cases h : j < 136
    · rw [List.getD_append _ _ _ _ (by simpa using h), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), Vector.length_toList,
        ih _ _ (by omega)]
      have e1 : (j - 136) % 136 = j % 136 := by omega
      have e2 : j / 136 = (j - 136) / 136 + 1 := by omega
      rw [e1, e2]; rfl

/-- Word `k` of the output is lane `k % 17` of the state permuted `k / 17` more times. -/
theorem word_shake256 (data : Spec.Bytes) (n k : ℕ) (hk : 8 * k + 8 ≤ n)
    (h : data.length % 136 < 135) :
    word (Keccak.shake256 data n).toList k =
      (Keccak.lane (Keccak.keccakF1600^[k / 17] (absorbFrom 0 (Vector.replicate 25 0)
        (data ++ padding Keccak.shakePadFirst (data.length % 136)))) (k % 17)).toNat := by
  rw [← absorbWith_eq _ _ _ h]
  generalize hs : Id.run (Keccak.absorbWith _ _ _ _ _) = s
  have e : Keccak.shake256 data n = Vector.ofFn fun j : Fin n =>
      (((List.range ((n - 1) / 136 + 1)).map fun j =>
        Keccak.rateBytes (Keccak.keccakF1600^[j] s)).flatMap Vector.toList).getD j.val 0 := by
    rw [← squeezeWith_eq, ← hs]; rfl
  have e' : ((Keccak.shake256 data n).toList.drop (8 * k)).take 8 =
      Keccak.wordBytes (Keccak.lane (Keccak.keccakF1600^[k / 17] s) (k % 17)) := by
    rw [e]
    apply List.ext_getElem
    · simp [Keccak.wordBytes]; omega
    · intro t h1 h2
      have ht : t < 8 := by simpa [Keccak.wordBytes] using h2
      have d1 : (8 * k + t) / 136 = k / 17 := by omega
      have d2 : (8 * k + t) % 136 / 8 = k % 17 := by omega
      have d3 : (8 * k + t) % 136 % 8 = t := by omega
      have d4 : (8 * k + t) % 136 < 136 := by omega
      rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList, Vector.getElem_ofFn,
        flatten_getD _ _ _ (by omega), d1, List.getD_eq_getElem _ _ (by simpa using d4),
        Vector.getElem_toList, Keccak.rateBytes, Vector.getElem_ofFn]
      simp only [d2, d3]
      rw [List.getD_eq_getElem _ _ h2]
  rw [word, e', ← List.take_of_length_le (l := Keccak.wordBytes _) (i := 8)
    (by simp [Keccak.wordBytes]), leNat_wordBytes_take _ 8 le_rfl]
  exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)

end EthXmssKeygen.Wots
