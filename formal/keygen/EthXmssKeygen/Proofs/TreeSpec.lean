module

public import EthXmssKeygen.Statements.Tree
public import EthXmssKeygen.Proofs.Run

/-!
# The levels of the specification's tree

The specification builds the levels of a tree as lists of lists.
Here each level, and each node, is a function of its height.
-/

@[expose] public section

open Aeneas Aeneas.Std
open leanXMSS

namespace EthXmssKeygen

variable {π : Oracle} {P S : Spec.Bytes}

/-- The level above the level `z` that `level` lists; its first node has index `first`. -/
def parents (π : Oracle) (P : Spec.Bytes) (z first : ℕ) (level : List Spec.Bytes) :
    List Spec.Bytes :=
  (List.range (level.length / 2)).map fun j =>
    run π (Spec.treeNode P (z + 1) (first + j) (level.getD (2 * j) [] ++ level.getD (2 * j + 1) []))

/-- The level `k` levels above the level `z` that `base` lists from its node `first` on. -/
def levelAbove (π : Oracle) (P : Spec.Bytes) (z first : ℕ) (base : List Spec.Bytes) :
    ℕ → List Spec.Bytes
  | 0 => base
  | k + 1 => parents π P (z + k) (first / 2 ^ (k + 1)) (levelAbove π P z first base k)

/-- Node `j` of level `z` of the full tree over the one-time public keys. -/
def nodeAt (π : Oracle) (P S : Spec.Bytes) : ℕ → ℕ → Spec.Bytes
  | 0, j => run π (Spec.wotsPk P S j)
  | z + 1, j => run π (Spec.treeNode P (z + 1) j (nodeAt π P S z (2 * j) ++
      nodeAt π P S z (2 * j + 1)))

/-- Node `0` of level `z + k` of the spine that starts at `top`, node `0` of level `z`. -/
def spineNode (π : Oracle) (P S : Spec.Bytes) (z : ℕ) (top : Spec.Bytes) : ℕ → Spec.Bytes
  | 0 => top
  | k + 1 => run π (Spec.treeNode P (z + k + 1) 0
      (spineNode π P S z top k ++ run π (Spec.surrogate P S (z + k))))

/-- `merkle` lists the levels from the leaves up. -/
theorem run_merkle (first h : ℕ) (leaves : List Spec.Bytes) :
    run π (Spec.merkle (Spec.treeNode P) first h leaves) =
      (List.range (h + 1)).map (levelAbove π P 0 first leaves) := by
  induction h with
  | zero => simp [Spec.merkle, levelAbove]
  | succ h ih =>
    rw [List.range_succ (n := h + 1), List.map_append, ← ih]
    have hlast : (run π (Spec.merkle (Spec.treeNode P) first h leaves)).getLastD [] =
        levelAbove π P 0 first leaves h := by
      rw [ih, List.range_succ]; simp
    simp only [Spec.merkle, run_bind, run_pure, run_mapM, hlast]
    simp [levelAbove, parents]

/-- Level `h` over `m * 2^h` one-time public keys holds the `m` nodes above them. -/
private theorem levelAbove_leavesFrom (h : ℕ) : ∀ (m first : ℕ), 2 ^ h ∣ first →
    levelAbove π P 0 first (leavesFrom π P S first (m * 2 ^ h)) h =
      (List.range m).map fun i => nodeAt π P S h (first / 2 ^ h + i) := by
  induction h with
  | zero => simp [levelAbove, leavesFrom, nodeAt]
  | succ h ih =>
    rintro m first ⟨q, rfl⟩
    have h1 : m * 2 ^ (h + 1) = (2 * m) * 2 ^ h := by ring
    have h2 : 2 ^ (h + 1) * q / 2 ^ h = 2 * q := by
      rw [show 2 ^ (h + 1) * q = 2 ^ h * (2 * q) by ring]; simp
    rw [levelAbove, h1, ih _ _ ⟨2 * q, by ring⟩, h2, parents]
    simp only [List.length_map, List.length_range, Nat.mul_div_cancel_left _ (Nat.two_pos)]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    have e1 : 2 * q + 2 * j = 2 * (q + j) := by ring
    have e2 : 2 * q + (2 * j + 1) = 2 * (q + j) + 1 := by ring
    simp [List.getD_eq_getElem?_getD, show 2 * j < 2 * m by omega,
      show 2 * j + 1 < 2 * m by omega, nodeAt, e1, e2]

/-- The levels of a full tree, node by node. -/
theorem fullLevels_getD {first h z : ℕ} (hd : 2 ^ h ∣ first) (hz : z ≤ h) :
    (fullLevels π P S first h).getD z [] =
      (List.range (2 ^ (h - z))).map fun i => nodeAt π P S z (first / 2 ^ z + i) := by
  rw [fullLevels, run_merkle, ← levelAbove_leavesFrom z _ _ ((pow_dvd_pow 2 hz).trans hd),
    ← pow_add, Nat.sub_add_cancel hz]
  simp [List.getD_eq_getElem?_getD, show z < h + 1 by omega]

theorem fullLevels_length (first h : ℕ) : (fullLevels π P S first h).length = h + 1 := by
  simp [fullLevels, run_merkle]

theorem realRoot_eq (b : ℕ) : realRoot π P S b = nodeAt π P S b 0 := by
  rw [realRoot, fullLevels_getD (Nat.dvd_zero _) le_rfl]; simp

theorem levelAbove_length (z first : ℕ) (base : List Spec.Bytes) (k : ℕ) :
    (levelAbove π P z first base k).length = base.length / 2 ^ k := by
  induction k with
  | zero => simp [levelAbove]
  | succ k ih => simp [levelAbove, parents, ih, Nat.div_div_eq_div_mul, pow_succ]

theorem spineNode_succ (z : ℕ) (top : Spec.Bytes) (k : ℕ) :
    spineNode π P S (z + 1) (spineNode π P S z top 1) k = spineNode π P S z top (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change run π (Spec.treeNode P (z + 1 + k + 1) 0 (spineNode π P S (z + 1) _ k ++ _)) =
      run π (Spec.treeNode P (z + (k + 1) + 1) 0 (spineNode π P S z top (k + 1) ++ _))
    rw [ih, show z + 1 + k = z + (k + 1) by omega]

/-- `spine` lists node `0` and the surrogate of each level, and the root alone. -/
private theorem run_spine (k : ℕ) : ∀ (z : ℕ) (top : Spec.Bytes), run π (Spec.spine P S z top k) =
    (List.range k).map (fun i => [spineNode π P S z top i, run π (Spec.surrogate P S (z + i))]) ++
      [[spineNode π P S z top k]] := by
  induction k with
  | zero => intro z top; simp [Spec.spine, spineNode]
  | succ k ih =>
    intro z top
    have h := ih (z + 1) (spineNode π P S z top 1)
    simp only [spineNode_succ] at h
    simp only [Spec.spine, run_bind, run_pure]
    rw [List.range_succ_eq_map, show run π (Spec.treeNode P (z + 1) 0
      (top ++ run π (Spec.surrogate P S z))) = spineNode π P S z top 1 from rfl, h]
    simp [spineNode, Function.comp_def, add_comm, add_left_comm]

theorem spineNodes_eq (z : ℕ) (top : Spec.Bytes) (k : ℕ) :
    spineNodes π P S z top k = (List.range (k + 1)).map (spineNode π P S z top) := by
  simp [spineNodes, run_spine, List.range_succ]

/-! ### The key's tree -/

/-- Node `j` of level `z` of a tree pruned to the leaf indices below `2^b`. -/
def keyNode (π : Oracle) (P S : Spec.Bytes) (b z j : ℕ) : Spec.Bytes :=
  if z ≤ b then nodeAt π P S z j else spineNode π P S b (nodeAt π P S b 0) (z - b)

theorem keyNode_spine {b z : ℕ} (h : b ≤ z) :
    keyNode π P S b z 0 = spineNode π P S b (nodeAt π P S b 0) (z - b) := by
  rcases h.eq_or_lt with rfl | h
  · simp [keyNode, spineNode]
  · rw [keyNode, ite_eq_right (by omega)]

/-- The levels `0` to `32` that the specification's key generation builds. -/
def keyLevels (π : Oracle) (P S : Spec.Bytes) (b : ℕ) : List (List Spec.Bytes) :=
  (fullLevels π P S 0 b).dropLast ++ run π (Spec.spine P S b (realRoot π P S b) (32 - b))

/-- Level `z` holds the key's nodes, followed on the spine by a surrogate. -/
theorem keyLevels_take {b z : ℕ} (hb : b ≤ 32) (hz : z ≤ 32) :
    ((keyLevels π P S b).getD z []).take (2 ^ (b - z)) =
      (List.range (2 ^ (b - z))).map (keyNode π P S b z) := by
  have hlen : (fullLevels π P S 0 b).dropLast.length = b := by simp [fullLevels_length]
  by_cases hzb : z < b
  · have h := fullLevels_getD (π := π) (P := P) (S := S) (Nat.dvd_zero (2 ^ b)) hzb.le
    rw [List.getD_eq_getElem?_getD] at h ⊢
    rw [keyLevels, List.getElem?_append_left (by omega), List.getElem?_dropLast,
      ite_eq_left (by rw [fullLevels_length]; omega), h]
    rw [List.take_of_length_le (by simp)]
    simp [keyNode, hzb.le]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ z by omega)
    rw [show b - (b + i) = 0 by omega, pow_zero, List.range_one, List.map_singleton,
      keyNode_spine (by omega), show b + i - b = i by omega, keyLevels,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, run_spine,
      realRoot_eq, show b + i - b = i by omega]
    rcases Nat.lt_or_ge i (32 - b) with hi | hi
    · rw [List.getElem?_append_left (by simpa using hi)]; simp [hi]
    · obtain rfl : i = 32 - b := by omega
      rw [List.getElem?_append_right (by simp)]; simp

theorem keyLevels_root {b : ℕ} (hb : b ≤ 32) :
    ((keyLevels π P S b).getD 32 []).getD 0 [] = keyNode π P S b 32 0 := by
  have h := congrArg (·.getD 0 []) (keyLevels_take (π := π) (P := P) (S := S) hb le_rfl)
  simpa [show b - 32 = 0 by omega, List.getD_eq_getElem?_getD] using h

/-- The specification's key generation: the public parameter and the randomizer's secret are read
from one hash, and the rest from the key's levels. -/
theorem run_keygen (S : Spec.Bytes) (b : ℕ) (hb : b < Spec.H + 1) (P prf : Spec.Bytes)
    (hP : P.length = 20)
    (h : P ++ prf = run π (Spec.shake256 (Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 0 ++
      Spec.be 4 (2 ^ b - 1) ++ Spec.adrs Spec.KEYS ++ S) (Spec.N + 32))) :
    run π (Spec.keygen S ⟨b, hb⟩) = (P ++ ((keyLevels π P S b).getD 32 []).getD 0 [],
      ⟨S, P, prf, ((keyLevels π P S b).getD 32 []).getD 0 [], b,
        (keyLevels π P S b).drop (min Spec.CACHED b)⟩) := by
  have h1 : (P ++ prf).take Spec.N = P := by rw [← hP.trans (show 20 = Spec.N from rfl)]; simp
  have h2 : (P ++ prf).drop Spec.N = prf := by rw [← hP.trans (show 20 = Spec.N from rfl)]; simp
  have h3 : (List.range (2 ^ b)).map (fun e => run π (Spec.wotsPk P S e)) =
      leavesFrom π P S 0 (2 ^ b) := by simp [leavesFrom]
  simp only [Spec.keygen, run_bind, run_pure, run_mapM, ← h, h1, h2, h3]
  rfl

end EthXmssKeygen
