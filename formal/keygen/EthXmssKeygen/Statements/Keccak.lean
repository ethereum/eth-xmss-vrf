module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# Statements: the crate's scalar Keccak

The permutation of `src/keccak/scalar.rs`, and its sponge on three inputs.

The specification is `Scheme/Keccak.lean` and `Scheme/Shake.lean`.

Each statement includes that the Rust code returns: no panic, no overflow.

The code is the patched source, where two functions of three inputs stand for the crate's functions
of a list of inputs.

The crate uses this file in builds without `std`.

Its key generation needs `std`, and there it hashes with the crates `sha3` and `keccak`.

That they compute the same functions is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std eth_xmss_vrf

namespace EthXmssKeygen

/-- The scalar permutation is Keccak-f[1600]. -/
def KeccakF : Prop :=
  ∀ a, ∃ b, keccak.scalar.keccak_f a = .ok b ∧ lanes b = leanXMSS.Keccak.keccakF1600 (lanes a)

/-- The scalar hash is Keccak-256 of its three inputs, one after the other. -/
def Hash3 : Prop :=
  ∀ a b c : Slice Std.U8, ∃ d, keccak.scalar.hash3 a b c = .ok d ∧
    bytes d.val = leanXMSS.Keccak.digestBytes
      (leanXMSS.Keccak.keccak256 (bytes a.val ++ bytes b.val ++ bytes c.val))

/-- The output is filled with SHAKE256 of the three inputs, one after the other. -/
def Shake3 : Prop :=
  ∀ a b c out : Slice Std.U8, ∃ out', keccak.scalar.shake3 a b c out = .ok out' ∧
    bytes out'.val = (leanXMSS.Keccak.shake256 (bytes a.val ++ bytes b.val ++ bytes c.val)
      out.val.length).toList

end EthXmssKeygen
