module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# Statements: the values of a key and the levels of its tree

The functions of `src/xmss/keygen.rs` under key generation.

A tree pruned to the leaf indices below `2^b` has a full part, levels `0` to `b`.

Above it is a spine, levels `b + 1` to `32`.

Node `0` of a spine level hashes the node below it and a surrogate.

The Rust code keeps node `0` of each spine level and recomputes the surrogate when it needs it.
-/

@[expose] public section

open Aeneas Aeneas.Std eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

/-- `key_values` derives the public parameter and the randomizer's secret as the specification's
key generation does, from the seed and the first and last leaf index. -/
def KeyValues (π : Oracle) : Prop :=
  ∀ (S : Array Std.U8 32#usize) (leaves : core.ops.range.RangeInclusive Std.U32),
    ∃ P prf, xmss.keygen.key_values S leaves = .ok (P, prf) ∧
      bytes P.val ++ bytes prf.val = run π (Spec.shake256
        (Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 leaves.start.val ++
          Spec.be 4 leaves.«end».val ++ Spec.adrs Spec.KEYS ++ bytes S.val) (Spec.N + 32))

/-- The Rust surrogate is the specification's surrogate of node `1` of the level. -/
def Surrogate (π : Oracle) : Prop :=
  ∀ (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize) (level : Std.Usize),
    ∃ s, xmss.keygen.surrogate P S level = .ok s ∧
      bytes s.val = run π (Spec.surrogate (bytes P.val) (bytes S.val) level.val)

/-- Two children are hashed into node `j` of the level. -/
def Node (π : Oracle) : Prop :=
  ∀ (P : Array Std.U8 20#usize) (level : Std.Usize) (j : Std.U32)
    (children : Array (Array Std.U8 20#usize) 2#usize),
    ∃ d, xmss.primitives.node P level j children = .ok d ∧
      bytes d.val =
        run π (Spec.treeNode (bytes P.val) level.val j.val (digests children.val).flatten)

/-- The specification's one-time public keys at the leaf indices `first` to `first + n - 1`. -/
def leavesFrom (π : Oracle) (P S : Spec.Bytes) (first n : ℕ) : List Spec.Bytes :=
  (List.range n).map fun i => run π (Spec.wotsPk P S (first + i))

/-- The specification's levels `0` to `height` above those `2^height` one-time public keys. -/
def fullLevels (π : Oracle) (P S : Spec.Bytes) (first height : ℕ) : List (List Spec.Bytes) :=
  run π (Spec.merkle (Spec.treeNode P) first height (leavesFrom π P S first (2 ^ height)))

/-- Node `0` of each of the levels `z` to `z + k`, from `top`, node `0` of level `z`, upwards. -/
def spineNodes (π : Oracle) (P S : Spec.Bytes) (z : ℕ) (top : Spec.Bytes) (k : ℕ) :
    List Spec.Bytes :=
  (run π (Spec.spine P S z top k)).map (·.getD 0 [])

/-- Node `0` of level `b` of a tree pruned to the leaf indices below `2^b`. -/
def realRoot (π : Oracle) (P S : Spec.Bytes) (b : ℕ) : Spec.Bytes :=
  ((fullLevels π P S 0 b).getD b []).getD 0 []

/-- `subtree` rebuilds the levels `0` to `13` under a leaf index, from which a signature takes its
path: 14 full levels when `b ≥ 13`, and otherwise the whole full part and the spine above it. -/
def Subtree (π : Oracle) : Prop :=
  ∀ (W : Std.Usize) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize) (b leaf : Std.U32),
    1 ≤ W.val → b.val ≤ 32 → leaf.val < 2 ^ b.val →
    ∃ levels, xmss.keygen.subtree W P S b leaf = .ok levels ∧
      levels.val.map (fun l => digests l.val) =
        if 13 ≤ b.val then fullLevels π (bytes P.val) (bytes S.val) (leaf.val / 2 ^ 13 * 2 ^ 13) 13
        else fullLevels π (bytes P.val) (bytes S.val) 0 b.val ++
          ((spineNodes π (bytes P.val) (bytes S.val) b.val
            (realRoot π (bytes P.val) (bytes S.val) b.val) (13 - b.val)).drop 1).map ([·])

/-- `cached_subtree_root` is the node of level `13` over the leaf indices from `first` on. -/
def CachedSubtreeRoot (π : Oracle) : Prop :=
  ∀ (W : Std.Usize) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize) (b first : Std.U32),
    1 ≤ W.val → b.val ≤ 32 → first.val < 2 ^ b.val → 2 ^ 13 ∣ first.val →
    ∃ node, xmss.keygen.cached_subtree_root W P S b first = .ok node ∧
      bytes node.val =
        if 13 ≤ b.val then
          ((fullLevels π (bytes P.val) (bytes S.val) first.val 13).getD 13 []).getD 0 []
        else (spineNodes π (bytes P.val) (bytes S.val) b.val
          (realRoot π (bytes P.val) (bytes S.val) b.val) (13 - b.val)).getD (13 - b.val) []

end EthXmssKeygen
