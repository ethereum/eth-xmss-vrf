module

public import EthXmssKeygen.Statements.Cache
public import EthXmssKeygen.Statements.Keccak
public import EthXmssKeygen.Statements.Kernels
public import EthXmssKeygen.Statements.Keygen
public import EthXmssKeygen.Statements.Tree

/-!
# Comparator challenge: key generation

The headline theorems, stated without their proofs and without any import of `Proofs/`.
`lake comparator --config comparator.json` checks that `Proofs/Main.lean` proves exactly these.
-/

public section

namespace EthXmssKeygen

theorem keccakF_spec : KeccakF := sorry

theorem hash3_spec : Hash3 := sorry

theorem shake3_spec : Shake3 := sorry

theorem wotsLeaves_spec {π : Oracle} (hπ : π.IsKeccak) : WotsLeaves π := sorry

theorem merkleNodes_spec {π : Oracle} (hπ : π.IsKeccak) : MerkleNodes π := sorry

theorem keyValues_spec {π : Oracle} (hπ : π.IsKeccak) : KeyValues π := sorry

theorem surrogate_spec {π : Oracle} (hπ : π.IsKeccak) : Surrogate π := sorry

theorem node_spec {π : Oracle} (hπ : π.IsKeccak) : Node π := sorry

theorem subtree_spec {π : Oracle} (hπ : π.IsKeccak) : Subtree π := sorry

theorem cachedSubtreeRoot_spec {π : Oracle} (hπ : π.IsKeccak) : CachedSubtreeRoot π := sorry

theorem fromSeed_spec {π : Oracle} (hπ : π.IsKeccak) : FromSeed π := sorry

theorem fromSeed_rejects : FromSeedRejects := sorry

theorem cache_roundTrip : CacheRoundTrip := sorry

theorem cache_bytes : CacheBytes := sorry

theorem cache_total : CacheTotal := sorry

theorem cache_rejects : CacheRejects := sorry

theorem cache_canonical : CacheCanonical := sorry

theorem cache_binding {π : Oracle} (hπ : π.IsKeccak) : CacheBinding π := sorry

end EthXmssKeygen
