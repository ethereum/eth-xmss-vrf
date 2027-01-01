module

public import EthXmssKeygen.Proofs.WordSponge
import Proof.Spec.Lists

/-!
# A one-time public key, word by word

The specification of `wotsPk` as the kernel computes it: the secrets as words of the SHAKE256
stream, and the public key as one stream into Keccak-256.
-/

@[expose] public section

open leanXMSS

namespace EthXmssKeygen.Wots

/-! ### Digests as numbers -/

theorem isDigest_iff {l : Spec.Bytes} {d0 d1 d2 : ℕ} :
    IsDigest l d0 d1 d2 ↔ l.length = 20 ∧ d0 < 2 ^ 64 ∧ d1 < 2 ^ 64 ∧ d2 < 2 ^ 32 ∧
      leNat l = d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 := by
  unfold IsDigest
  refine and_congr_right fun h => ?_
  have := leNat_lt l
  rw [h] at this
  simp only [leNat_take, leNat_drop]
  omega

/-- A part of a byte string, as a part of its number. -/
theorem leNat_part (l : Spec.Bytes) (a b : ℕ) :
    leNat ((l.drop a).take b) = leNat l / 2 ^ (8 * a) % 2 ^ (8 * b) := by
  rw [leNat_take, leNat_drop, pow_mul, pow_mul]; norm_num

/-- The 20 bytes at the start of a word. -/
private theorem isDigest_even (L : Spec.Bytes) (h : 20 ≤ L.length) :
    IsDigest (L.take 20) (word L 0) (word L 1) (word L 2 % 2 ^ 32) := by
  rw [isDigest_iff, leNat_take]
  simp only [word_eq, List.length_take]
  omega

/-- The 20 bytes at the middle of a word. -/
private theorem isDigest_odd (L : Spec.Bytes) (h : 40 ≤ L.length) :
    IsDigest ((L.drop 20).take 20) (word L 2 / 2 ^ 32 + 2 ^ 32 * (word L 3 % 2 ^ 32))
      (word L 3 / 2 ^ 32 + 2 ^ 32 * (word L 4 % 2 ^ 32)) (word L 4 / 2 ^ 32) := by
  rw [isDigest_iff, leNat_part]
  simp only [word_eq, List.length_take, List.length_drop]
  omega

/-! ### Addresses -/

theorem be_four (x : ℕ) : Spec.be 4 x =
    [(x / 2 ^ 24).toUInt8, (x / 2 ^ 16).toUInt8, (x / 2 ^ 8).toUInt8, x.toUInt8] := by
  simp [Spec.be, List.range_succ]

theorem adrs_length (t e a b : ℕ) : (Spec.adrs t e a b).length = 22 := by
  simp [Spec.adrs, Spec.be]

/-- The number of four big-endian bytes read in little-endian order. -/
def rev (x : ℕ) : ℕ := leNat (Spec.be 4 x)

theorem rev_eq (x : ℕ) : rev x = x / 2 ^ 24 % 256 + 2 ^ 8 * (x / 2 ^ 16 % 256) +
    2 ^ 16 * (x / 2 ^ 8 % 256) + 2 ^ 24 * (x % 256) := by
  simp only [rev, be_four, leNat_cons, leNat_nil, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  omega

theorem rev_lt (x : ℕ) : rev x < 2 ^ 32 := by rw [rev_eq]; omega

theorem leNat_adrs (t e a b : ℕ) (ht : t < 256) : leNat (Spec.adrs t e a b) =
    2 ^ 72 * t + 2 ^ 80 * rev e + 2 ^ 112 * rev a + 2 ^ 144 * rev b := by
  have h1 : leNat (Spec.be 1 0) = 0 := by simp [Spec.be]
  have h8 : leNat (Spec.be 8 0) = 0 := by simp [Spec.be, List.range_succ]
  have ht' : leNat (Spec.be 1 t) = t := by
    simp [Spec.be, Nat.mod_eq_of_lt ht]
  have hl : ∀ w x, (Spec.be w x).length = w := by simp [Spec.be]
  simp only [Spec.adrs, leNat_append, h1, h8, ht', hl, List.length_append]
  simp only [rev]
  ring

theorem leNat_padding (first : UInt8) (r : ℕ) (h : r < 135) :
    leNat (padding first r) = first.toNat + 2 ^ (8 * (135 - r)) * 128 := by
  have : 135 - r = (134 - r) + 1 := by omega
  rw [padding, leNat_append, leNat_cons, leNat_zeros, this, pow_mul]
  simp [leNat_cons]

/-! ### The secrets -/

/-- The state of SHAKE256 at its first output block, for the one-time key at index `e`. -/
def shakeStart (P S : Spec.Bytes) (e : ℕ) : Model.KeccakState :=
  absorbFrom 0 (Vector.replicate 25 0)
    (P ++ Spec.adrs Spec.WOTS_PRF e ++ S ++ padding Keccak.shakePadFirst 74)

/-- Word `n` of the output of SHAKE256. -/
def streamWord (s : Model.KeccakState) (n : ℕ) : ℕ :=
  (Keccak.lane (Keccak.keccakF1600^[n / 17] s) (n % 17)).toNat

/-- The 80 secrets, one after the other. -/
def secretBytes (P S : Spec.Bytes) (e : ℕ) : Spec.Bytes :=
  (Keccak.shake256 (P ++ Spec.adrs Spec.WOTS_PRF e ++ S) 1600).toList

/-- Secret `i`. -/
def secret (P S : Spec.Bytes) (e i : ℕ) : Spec.Bytes := ((secretBytes P S e).drop (i * 20)).take 20

private theorem word_secretBytes (P S : Spec.Bytes) (e k : ℕ) (hP : P.length = 20)
    (hS : S.length = 32)
    (hk : k < 200) : word (secretBytes P S e) k = streamWord (shakeStart P S e) k := by
  have h : (P ++ Spec.adrs Spec.WOTS_PRF e ++ S).length = 74 := by simp [hP, hS, adrs_length]
  rw [secretBytes, word_shake256 _ _ _ (by omega) (by rw [h]; norm_num), h]
  rfl

private theorem word_drop (l : Spec.Bytes) (a k : ℕ) :
    word (l.drop (8 * a)) k = word l (a + k) := by
  rw [word, word, List.drop_drop, Nat.mul_add]

/-- An even secret starts at the start of a word. -/
theorem secret_even (P S : Spec.Bytes) (e j : ℕ) (hP : P.length = 20) (hS : S.length = 32)
    (hj : j < 40) : IsDigest (secret P S e (2 * j)) (streamWord (shakeStart P S e) (5 * j))
      (streamWord (shakeStart P S e) (5 * j + 1))
      (streamWord (shakeStart P S e) (5 * j + 2) % 2 ^ 32) := by
  have h := isDigest_even ((secretBytes P S e).drop (8 * (5 * j))) (by simp [secretBytes]; omega)
  simp only [word_drop] at h
  rw [word_secretBytes P S e _ hP hS (by omega), word_secretBytes P S e _ hP hS (by omega),
    word_secretBytes P S e _ hP hS (by omega)] at h
  rwa [show 8 * (5 * j) = 2 * j * 20 by ring] at h

/-- An odd secret starts at the middle of a word. -/
theorem secret_odd (P S : Spec.Bytes) (e j : ℕ) (hP : P.length = 20) (hS : S.length = 32)
    (hj : j < 40) : IsDigest (secret P S e (2 * j + 1))
      (streamWord (shakeStart P S e) (5 * j + 2) / 2 ^ 32 +
        2 ^ 32 * (streamWord (shakeStart P S e) (5 * j + 3) % 2 ^ 32))
      (streamWord (shakeStart P S e) (5 * j + 3) / 2 ^ 32 +
        2 ^ 32 * (streamWord (shakeStart P S e) (5 * j + 4) % 2 ^ 32))
      (streamWord (shakeStart P S e) (5 * j + 4) / 2 ^ 32) := by
  have h := isDigest_odd ((secretBytes P S e).drop (8 * (5 * j))) (by simp [secretBytes]; omega)
  simp only [word_drop] at h
  rw [word_secretBytes P S e _ hP hS (by omega), word_secretBytes P S e _ hP hS (by omega),
    word_secretBytes P S e _ hP hS (by omega)] at h
  rwa [List.drop_drop, show 8 * (5 * j) + 20 = (2 * j + 1) * 20 by ring] at h

/-! ### The chains and the public key -/

/-- The value of chain `i` after `k` hashes from `x`. -/
def chainAt (π : Oracle) (P : Spec.Bytes) (e i : ℕ) (x : Spec.Bytes) (k : ℕ) : Spec.Bytes :=
  (List.range k).foldl (fun v j => run π (Spec.th P (Spec.adrs Spec.CHAIN e i j) v)) x

theorem chainAt_succ (π : Oracle) (P : Spec.Bytes) (e i : ℕ) (x : Spec.Bytes) (k : ℕ) :
    chainAt π P e i x (k + 1) =
      run π (Spec.th P (Spec.adrs Spec.CHAIN e i k) (chainAt π P e i x k)) := by
  simp [chainAt, List.range_succ]

/-- The end of chain `i`. -/
def chainEnd (π : Oracle) (P S : Spec.Bytes) (e i : ℕ) : Spec.Bytes :=
  chainAt π P e i (secret P S e i) 3

/-- The one-time public key hashes the ends of the chains. -/
theorem wotsPk_eq {π : Oracle} (hπ : π.IsKeccak) (P S : Spec.Bytes) (e : ℕ) :
    run π (Spec.wotsPk P S e) = run π (Spec.th P (Spec.adrs Spec.WOTS_PK e)
      ((List.range 80).flatMap (chainEnd π P S e))) := by
  have hs : run π (Spec.wotsSecrets P S e) = (List.range 80).map (secret P S e) := by
    simp only [Spec.wotsSecrets, Spec.secrets, run_map, run_shake256 hπ, Spec.chunks]
    rw [Spec.toChunks_mul Spec.N (by norm_num [Spec.N]) Spec.V _ (by simp)]
    rfl
  have hz : ((List.range 80).map (secret P S e)).zipIdx =
      (List.range 80).map fun i => (secret P S e i, i) := Spec.zipIdx_map_range _ _
  rw [Spec.wotsPk, run_bind, hs, run_bind, run_mapM, hz, List.map_map, List.flatMap_def]
  congr 4
  funext i
  simp [Spec.chain, chainEnd, chainAt, Spec.W, List.range'_eq_map_range]

/-- The hash of any message, as the stream of the padded message. -/
theorem isDigest_th {π : Oracle} (hπ : π.IsKeccak) (P a x : Spec.Bytes) (r : ℕ)
    (hr : (P ++ a ++ x).length % 136 = r) (h : r < 135) {s : Model.KeccakState}
    (hs : s = absorbFrom 0 (Vector.replicate 25 0) (P ++ a ++ x ++ padding Keccak.padFirst r)) :
    IsDigest (run π (Spec.th P a x)) (Keccak.lane s 0).toNat (Keccak.lane s 1).toNat
      ((Keccak.lane s 2).toNat % 2 ^ 32) := by
  subst hr
  rw [← absorbWith_eq _ _ _ h] at hs
  have hl : ∀ w, (Keccak.wordBytes w).length = 8 := fun w => by simp [Keccak.wordBytes]
  have hw : ∀ w, leNat (Keccak.wordBytes w) = w.toNat := fun w => by
    rw [← List.take_of_length_le (hl w).le, leNat_wordBytes_take w 8 le_rfl]
    exact Nat.mod_eq_of_lt w.toNat_lt
  have hk : Keccak.keccak256 (P ++ a ++ x) =
      #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3] := by
    rw [hs]; rfl
  have hr : run π (Spec.th P a x) = Keccak.wordBytes (Keccak.lane s 0) ++
      (Keccak.wordBytes (Keccak.lane s 1) ++ (Keccak.wordBytes (Keccak.lane s 2)).take 4) := by
    rw [run_th hπ, hk]
    simp [Keccak.digestBytes, List.take_append, hl, List.take_of_length_le]
  rw [hr, ← hw, ← hw, ← leNat_wordBytes_take _ 4 (by omega)]
  exact IsDigest.of_append (hl _) (hl _) (by simp [hl])

end EthXmssKeygen.Wots
