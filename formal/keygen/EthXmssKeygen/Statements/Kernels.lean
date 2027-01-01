module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# Statements: the fused kernels

The two kernels of `src/xmss/fused.rs` write their messages straight into Keccak lanes.

They hash a batch of at most `W` inputs at a time.

Each statement holds for every width `W ≥ 1` and every output whose indices stay below `2^32`.

It therefore covers full batches and the last partial batch.

The extracted code permutes the states one by one with the scalar Keccak.

That a SIMD backend computes the same is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std eth_xmss_vrf
open leanXMSS (Spec.wotsPk Spec.treeNode)

namespace EthXmssKeygen

/-- Entry `i` of the output is the one-time public key at leaf index `first + i`. -/
def WotsLeaves (π : Oracle) : Prop :=
  ∀ (W : Std.Usize) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize) (first : Std.U32)
    (out : Slice (Array Std.U8 20#usize)),
    1 ≤ W.val → first.val + out.val.length ≤ 2 ^ 32 →
    ∃ out', xmss.fused.wots_leaves_fused W P S first out = .ok out' ∧
      digests out'.val = (List.range out.val.length).map fun i =>
        run π (Spec.wotsPk (bytes P.val) (bytes S.val) (first.val + i))

/-- Entry `i` of the output is node `first + i` of the level, the hash of
children `2i` and `2i + 1`. -/
def MerkleNodes (π : Oracle) : Prop :=
  ∀ (W : Std.Usize) (P : Array Std.U8 20#usize) (level first : Std.U32)
    (children out : Slice (Array Std.U8 20#usize)),
    1 ≤ W.val → children.val.length = 2 * out.val.length →
    first.val + out.val.length ≤ 2 ^ 32 →
    ∃ out', xmss.fused.xmss_merkle_nodes W P level first children out = .ok out' ∧
      digests out'.val = (List.range out.val.length).map fun i =>
        run π (Spec.treeNode (bytes P.val) level.val (first.val + i)
          ((digests children.val).getD (2 * i) [] ++ (digests children.val).getD (2 * i + 1) []))

end EthXmssKeygen
