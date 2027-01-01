module

public import EthXmssKeygen.Statements.Cache
public import EthXmssKeygen.Statements.Keccak
public import EthXmssKeygen.Statements.Kernels
public import EthXmssKeygen.Statements.Keygen
public import EthXmssKeygen.Statements.Tree
import EthXmssKeygen.Proofs.Cache
import EthXmssKeygen.Proofs.KeccakF
import EthXmssKeygen.Proofs.Keygen
import EthXmssKeygen.Proofs.MerkleNodes
import EthXmssKeygen.Proofs.Primitives
import EthXmssKeygen.Proofs.Sponge
import EthXmssKeygen.Proofs.WotsLeaves

/-!
# Key generation: the headline theorems

Each proof file takes the statements that it builds on as hypotheses.
This file puts them together, and nothing is left assumed but an oracle that answers as Keccak-f.
-/

public section

open leanXMSS

namespace EthXmssKeygen

variable {π : Oracle}

/-! ### The scalar Keccak -/

theorem keccakF_spec : KeccakF := keccakF

theorem hash3_spec : Hash3 := hash3 keccakF_spec

theorem shake3_spec : Shake3 := shake3 keccakF_spec

/-! ### The kernels -/

theorem wotsLeaves_spec (hπ : π.IsKeccak) : WotsLeaves π := wotsLeaves hπ keccakF_spec

theorem merkleNodes_spec (hπ : π.IsKeccak) : MerkleNodes π := merkleNodes hπ keccakF_spec

/-! ### The values of a key and its tree -/

theorem keyValues_spec (hπ : π.IsKeccak) : KeyValues π := keyValues hπ shake3_spec

theorem surrogate_spec (hπ : π.IsKeccak) : Surrogate π := surrogate hπ shake3_spec

theorem node_spec (hπ : π.IsKeccak) : Node π := node hπ hash3_spec

theorem subtree_spec (hπ : π.IsKeccak) : Subtree π :=
  subtree (wotsLeaves_spec hπ) (merkleNodes_spec hπ) (surrogate_spec hπ) (node_spec hπ)

theorem cachedSubtreeRoot_spec (hπ : π.IsKeccak) : CachedSubtreeRoot π :=
  cachedSubtreeRoot (wotsLeaves_spec hπ) (merkleNodes_spec hπ) (surrogate_spec hπ) (node_spec hπ)

/-! ### Key generation -/

theorem fromSeed_spec (hπ : π.IsKeccak) : FromSeed π :=
  fromSeed (keyValues_spec hπ) (wotsLeaves_spec hπ) (merkleNodes_spec hπ) (surrogate_spec hπ)
    (node_spec hπ)

theorem fromSeed_rejects : FromSeedRejects := fromSeedRejects

/-! ### The cache -/

/-- An oracle that answers as Keccak-f, for the statements that name no oracle. -/
private def keccakOracle : Oracle
  | .inl _ => (0 : Fin _)
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse x) => x

private theorem keccakOracle_isKeccak : keccakOracle.IsKeccak := fun _ => rfl

theorem cache_roundTrip : CacheRoundTrip :=
  have h := keccakOracle_isKeccak
  cacheRoundTrip _ (keyValues_spec h) (merkleNodes_spec h) (surrogate_spec h) (node_spec h)

theorem cache_bytes : CacheBytes :=
  have h := keccakOracle_isKeccak
  cacheBytes _ (keyValues_spec h) (merkleNodes_spec h) (surrogate_spec h) (node_spec h)

theorem cache_total : CacheTotal :=
  have h := keccakOracle_isKeccak
  cacheTotal _ (keyValues_spec h) (merkleNodes_spec h) (surrogate_spec h) (node_spec h)

theorem cache_rejects : CacheRejects :=
  have h := keccakOracle_isKeccak
  cacheRejects _ (keyValues_spec h) (merkleNodes_spec h) (surrogate_spec h) (node_spec h)

theorem cache_canonical : CacheCanonical :=
  have h := keccakOracle_isKeccak
  cacheCanonical _ (keyValues_spec h) (merkleNodes_spec h) (surrogate_spec h) (node_spec h)

theorem cache_binding (hπ : π.IsKeccak) : CacheBinding π :=
  cacheBinding (keyValues_spec hπ) (merkleNodes_spec hπ) (surrogate_spec hπ) (node_spec hπ)

end EthXmssKeygen
