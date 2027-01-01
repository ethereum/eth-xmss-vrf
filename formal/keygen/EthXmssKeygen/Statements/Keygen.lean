module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# Statements: key generation

Key generation against the specification's, for every seed and every pruning.

The code is the patched source: one thread, no cancellation, no wiping, no GPU.

It uses the scalar Keccak in place of the crates `sha3` and `keccak`.
-/

@[expose] public section

open Aeneas Aeneas.Std eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

/-- The Rust key `k` agrees with the specification's public key `pk` and secret key `sk`, which fix
every field of `k`.

The Rust code keeps the tree from level `13` up, and the specification from level `min 10 b` up.
On each level from `13` up, the Rust code holds the nodes over the leaf indices below `2^b`.
From level `b` up, that is node `0` alone: below the root, the specification stores a surrogate
beside it, and the Rust code recomputes that surrogate when it signs. -/
structure Matches (k : xmss.keygen.SecretKey) (pk : Spec.Bytes) (sk : Spec.SecretKey) : Prop where
  publicKey : ∃ out, xmss.verify.PublicKey.to_bytes k.public_key = .ok out ∧ bytes out.val = pk
  seed : bytes k.key_seed.val = sk.S
  publicParam : bytes k.public_key.public_param.val = sk.P
  prf : bytes k.sk_prf.val = sk.prf
  root : bytes k.public_key.merkle_root.val = sk.root
  logLifetime : k.tree.log_lifetime.val = sk.b
  levels : k.tree.upper.val.map (fun l => digests l.val) = (List.range 20).map fun i =>
    (sk.upper.getD (13 + i - min Spec.CACHED sk.b) []).take (2 ^ (sk.b - (13 + i)))

/-- For every seed, `b ≤ 32` and width `W ≥ 1`, the result is the specification's key. -/
def FromSeed (π : Oracle) : Prop :=
  ∀ (W : Std.Usize) (S : Array Std.U8 32#usize) (b : Std.U32), 1 ≤ W.val → (hb : b.val ≤ 32) →
    ∃ k, xmss.keygen.SecretKey.from_seed W S b = .ok (.Ok k) ∧
      Matches k (run π (Spec.keygen (bytes S.val) ⟨b.val, by simp only [Spec.H]; omega⟩)).1
        (run π (Spec.keygen (bytes S.val) ⟨b.val, by simp only [Spec.H]; omega⟩)).2

/-- For every `b > 32`, the result is the error that names `b`. -/
def FromSeedRejects : Prop :=
  ∀ (W : Std.Usize) (S : Array Std.U8 32#usize) (b : Std.U32), 32 < b.val →
    xmss.keygen.SecretKey.from_seed W S b = .ok (.Err (.InvalidLogLifetime b))

end EthXmssKeygen
