module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# Statements: the cache of a key

A saved key is its first and last leaf index, then its nodes of level `13`.

Loading rebuilds the key from its seed, its public key and those bytes.

The bytes may come from anywhere.
-/

@[expose] public section

open Aeneas Aeneas.Std eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

/-- A generated key comes back unchanged from its cache, at any two widths. -/
def CacheRoundTrip : Prop :=
  ∀ (W W' : Std.Usize) (S : Array Std.U8 32#usize) (b : Std.U32) (k : xmss.keygen.SecretKey),
    1 ≤ W.val → 1 ≤ W'.val → xmss.keygen.SecretKey.from_seed W S b = .ok (.Ok k) →
    ∃ c, xmss.keygen.SecretKey.cache_to_bytes k = .ok c ∧
      xmss.keygen.SecretKey.from_cache_bytes W' S k.public_key c.slice = .ok (.Ok k)

/-- The cache of a generated key is its first and last leaf index, 4 little-endian bytes each, then
its nodes of level `13`, from left to right. -/
def CacheBytes : Prop :=
  ∀ (W : Std.Usize) (S : Array Std.U8 32#usize) (b : Std.U32) (k : xmss.keygen.SecretKey),
    1 ≤ W.val → xmss.keygen.SecretKey.from_seed W S b = .ok (.Ok k) →
    ∃ c, xmss.keygen.SecretKey.cache_to_bytes k = .ok c ∧
      bytes c.val = (Spec.be 4 0).reverse ++ (Spec.be 4 (2 ^ b.val - 1)).reverse ++
        ((k.tree.upper.val.map fun l => digests l.val).getD 0 []).flatten

/-- Loading returns on every input, without a panic. A key that it accepts has the seed
and the public key that the caller gave.

The caller must trust that public key: a forged root is accepted with a cache that matches it. -/
def CacheTotal : Prop :=
  ∀ (W : Std.Usize) (S : Array Std.U8 32#usize) (pk : xmss.verify.PublicKey) (c : Slice Std.U8),
    1 ≤ W.val → ∃ r, xmss.keygen.SecretKey.from_cache_bytes W S pk c = .ok r ∧
      ∀ k, r = .Ok k → k.key_seed = S ∧ k.public_key = pk

/-- The only error of loading is an invalid cache. -/
def CacheRejects : Prop :=
  ∀ (W : Std.Usize) (S : Array Std.U8 32#usize) (pk : xmss.verify.PublicKey) (c : Slice Std.U8)
    (e : error.Error), 1 ≤ W.val →
    xmss.keygen.SecretKey.from_cache_bytes W S pk c = .ok (.Err e) → e = .InvalidCache

/-- An accepted cache is the only encoding of its key: saving the key gives the same bytes. -/
def CacheCanonical : Prop :=
  ∀ (W : Std.Usize) (S : Array Std.U8 32#usize) (pk : xmss.verify.PublicKey) (c : Slice Std.U8)
    (k : xmss.keygen.SecretKey), 1 ≤ W.val →
    xmss.keygen.SecretKey.from_cache_bytes W S pk c = .ok (.Ok k) →
    ∃ c', xmss.keygen.SecretKey.cache_to_bytes k = .ok c' ∧ c'.val = c.val

/-- What key `k` hashes into node `j` of level `z + 1`, for `13 ≤ z < 32`: two nodes of level `z` in
the full part of the tree, node `0` and the surrogate on the spine.

The key stores no level below `13`, and the value there means nothing. -/
def children (π : Oracle) (k : xmss.keygen.SecretKey) (z j : ℕ) : Spec.Bytes :=
  let level := (k.tree.upper.val.map fun l => digests l.val).getD (z - 13) []
  if z < k.tree.log_lifetime.val then level.getD (2 * j) [] ++ level.getD (2 * j + 1) []
  else level.getD 0 [] ++
    run π (Spec.surrogate (bytes k.public_key.public_param.val) (bytes k.key_seed.val) z)

/-- The public parameter that the specification derives from seed `S` at pruning `b`. -/
def derivedParam (π : Oracle) (S : Spec.Bytes) (b : ℕ) : Spec.Bytes :=
  (run π (Spec.shake256 (Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 0 ++ Spec.be 4 (2 ^ b - 1) ++
    Spec.adrs Spec.KEYS ++ S) (Spec.N + 32))).take Spec.N

/-- A cache that is accepted with the seed and the public key of `k` gives back `k`, unless it breaks
a hash: either another pruning derives the same public parameter from the seed, or the two keys have the
same pruning and hash different children, at one node of the tree, to the same value. -/
def CacheBinding (π : Oracle) : Prop :=
  ∀ (W W' : Std.Usize) (S : Array Std.U8 32#usize) (b : Std.U32) (k k' : xmss.keygen.SecretKey)
    (c : Slice Std.U8),
    1 ≤ W.val → 1 ≤ W'.val → xmss.keygen.SecretKey.from_seed W S b = .ok (.Ok k) →
    xmss.keygen.SecretKey.from_cache_bytes W' S k.public_key c = .ok (.Ok k') →
    k' = k ∨
      (k'.tree.log_lifetime.val ≤ 32 ∧ k'.tree.log_lifetime ≠ b ∧
        derivedParam π (bytes S.val) k'.tree.log_lifetime.val =
          derivedParam π (bytes S.val) b.val) ∨
      (k'.tree.log_lifetime = b ∧ ∃ z j, 13 ≤ z ∧ z < 32 ∧ j < 2 ^ (b.val - (z + 1)) ∧
        children π k' z j ≠ children π k z j ∧
        run π (Spec.treeNode (bytes k.public_key.public_param.val) (z + 1) j (children π k' z j)) =
          run π (Spec.treeNode (bytes k.public_key.public_param.val) (z + 1) j (children π k z j)))

end EthXmssKeygen
