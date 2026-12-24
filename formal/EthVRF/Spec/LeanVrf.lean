module

public import EthVRF.Spec.Shake

/-!
# leanVRF: specification

A Merkle tree of depth 32 over SHAKE256 with one leaf per slot `i < 2^32`, each leaf committing
to a 40-byte secret of its slot (matching `doc/lean_vrf/main.tex` and `src/vrf/mod.rs`).

* Every value (secret/output, leaf, internal node, surrogate, root) is 40 bytes; the seed `S` is
  32 bytes; a proof is `s_i ‖ π_0 ‖ ... ‖ π_31`, 1,320 bytes.
* Secrets are drawn in aligned batches of 1,024 (`1024 * 40` bytes of SHAKE256) so batches are
  independent:
  `s_{1024b} ‖ ... ‖ s_{1024b + 1023} = SHAKE_{40960}("VRF_SECRET" ‖ S ‖ LE_64(b))`.
* Leaf `i` commits to its secret and all 64 bits of its slot:
  `X_{0,i} = SHAKE_40("VRF_LEAF" ‖ s_i ‖ LE_64(i))`.
* Internal nodes hash their two children:
  `X_{λ,j} = SHAKE_40(X_{λ-1,2j} ‖ X_{λ-1,2j+1})`, with `root = X_{32,0}`.
* For a key pruned to an inclusive slot range `[first, last]`, any subtree `(λ, j)` covering no
  slot in `[first, last]` is replaced by a deterministic surrogate:
  `X_{λ,j} = SHAKE_40("VRF_SURROGATE" ‖ S ‖ LE_64(j) ‖ LE_8(λ))`.
* Verification computes `V_0 = X_{0,i}` from `s_i` and the 64-bit `slot`, folds `V_{λ+1}` with
  `π_λ` using bit `λ` of `slot` for `λ = 0..31`, and accepts iff `V_32 = root` (33 SHAKE256
  permutations total).
-/

@[expose] public section

namespace LeanVrf

open EthVRF.Shake

abbrev Bytes := List UInt8

/-! ## Parameters -/

/-- Depth of the Merkle tree (`2^32` slots). -/
def treeDepth : Nat := 32
/-- Byte length of every value (secret/output, leaf, internal node, surrogate, root). -/
def valueBytes : Nat := 40
/-- Byte length of the secret seed `S`. -/
def seedBytes : Nat := 32
/-- Byte length of an encoded proof: 40-byte secret followed by 32 × 40-byte siblings (`1320`). -/
def proofBytes : Nat := valueBytes * (treeDepth + 1)
/-- Number of consecutive slot secrets drawn per SHAKE256 batch (`2^10`). -/
def batchSize : Nat := 1024

/-- ASCII `"VRF_SECRET"` (10 bytes). -/
def secretDomain : Bytes :=
  [0x56, 0x52, 0x46, 0x5f, 0x53, 0x45, 0x43, 0x52, 0x45, 0x54]

/-- ASCII `"VRF_LEAF"` (8 bytes). -/
def leafDomain : Bytes :=
  [0x56, 0x52, 0x46, 0x5f, 0x4c, 0x45, 0x41, 0x46]

/-- ASCII `"VRF_SURROGATE"` (13 bytes). -/
def surrogateDomain : Bytes :=
  [0x56, 0x52, 0x46, 0x5f, 0x53, 0x55, 0x52, 0x52, 0x4f, 0x47, 0x41, 0x54, 0x45]

/-! ## Encodings and hash primitives -/

/-- Little-endian encoding of `value` in `byteCount` bytes (`LE_{8 * byteCount}(value)`). -/
def littleEndian (byteCount value : Nat) : Bytes :=
  (List.range byteCount).map fun i => UInt8.ofNat ((value >>> (8 * i)) % 256)

/-- `SHAKE256_40(data)`: first 40 bytes of SHAKE256 of `data`. -/
def shake40 (data : Bytes) : Bytes :=
  shake256 data valueBytes

/-- Step 1 (batch): `SHAKE_{1024 * 40}("VRF_SECRET" ‖ S ‖ LE_64(b))`. -/
def secretBatch (seed : Bytes) (batch : Nat) : Bytes :=
  shake256 (secretDomain ++ seed ++ littleEndian 8 batch) (batchSize * valueBytes)

/-- Step 1 (slot secret): the 40-byte secret `s_i` at offset `40 * (i mod 1024)` of batch
`⌊i / 1024⌋`. -/
def secret (seed : Bytes) (slot : Nat) : Bytes :=
  ((secretBatch seed (slot / batchSize)).drop ((slot % batchSize) * valueBytes)).take valueBytes

/-- Step 2 (leaf): `X_{0,i} = SHAKE_40("VRF_LEAF" ‖ s_i ‖ LE_64(i))`. -/
def leaf (slotSecret : Bytes) (slot : Nat) : Bytes :=
  shake40 (leafDomain ++ slotSecret ++ littleEndian 8 slot)

/-- Step 3 (internal node): `X_{λ,j} = SHAKE_40(left ‖ right)`. -/
def node (left right : Bytes) : Bytes :=
  shake40 (left ++ right)

/-- Step 4 (pruned surrogate): `SHAKE_40("VRF_SURROGATE" ‖ S ‖ LE_64(j) ‖ LE_8(λ))`. -/
def surrogate (seed : Bytes) (index level : Nat) : Bytes :=
  shake40 (surrogateDomain ++ seed ++ littleEndian 8 index ++ littleEndian 1 level)

/-! ## Tree, key generation, and proving -/

/-- Whether subtree `(level, index)` — covering slots `[index * 2^level, (index + 1) * 2^level - 1]`
— contains at least one slot in the inclusive range `[first, last]`. -/
def coversRange (first last level index : Nat) : Bool :=
  let lo := index * 2 ^ level
  let hi := lo + 2 ^ level - 1
  decide (first ≤ last ∧ lo ≤ last ∧ first ≤ hi)

/-- Tree node `X_{level, index}` for a key generated over the inclusive slot range `[first, last]`.
Set `first = 0`, `last = 2^32 - 1` for the full tree. -/
def treeNode (seed : Bytes) (first last : Nat) : Nat → Nat → Bytes
  | 0, index =>
    if coversRange first last 0 index then
      leaf (secret seed index) index
    else
      surrogate seed index 0
  | level + 1, index =>
    if coversRange first last (level + 1) index then
      node (treeNode seed first last level (2 * index))
           (treeNode seed first last level (2 * index + 1))
    else
      surrogate seed index (level + 1)

/-- Public key (40-byte Merkle root `X_{32, 0}`) for the slot range `[first, last]`. -/
def publicKeyBytes (seed : Bytes) (first last : Nat) : Bytes :=
  treeNode seed first last treeDepth 0

/-- Sibling path `[π_0, ..., π_31]` opening `slot` under the slot range `[first, last]`. -/
def siblingPath (seed : Bytes) (first last slot : Nat) : List Bytes :=
  (List.range treeDepth).map fun level =>
    treeNode seed first last level ((slot >>> level) ^^^ 1)

/-- Encoded 1,320-byte proof `s_i ‖ π_0 ‖ ... ‖ π_31` opening `slot` under `[first, last]`. -/
def proveBytes (seed : Bytes) (first last slot : Nat) : Bytes :=
  secret seed slot ++ (siblingPath seed first last slot).flatten

/-! ## Keys, proofs, and verification -/

/-- **A leanVRF public key**: the 40-byte Merkle root. -/
structure PublicKey where
  bytes : Vector UInt8 valueBytes
deriving DecidableEq

/-- **A leanVRF proof**: `s_i ‖ π_0 ‖ ... ‖ π_31`, 1,320 bytes. -/
structure Proof where
  bytes : Vector UInt8 proofBytes
deriving DecidableEq

/-- The revealed 40-byte slot secret (VRF output) `s_i`. -/
def Proof.secret (proof : Proof) : Bytes :=
  proof.bytes.toList.take valueBytes

/-- The 32 Merkle siblings `[π_0, ..., π_31]`, each 40 bytes, bottom-up. -/
def Proof.path (proof : Proof) : List Bytes :=
  (List.range treeDepth).map fun i =>
    (proof.bytes.toList.drop (valueBytes * (i + 1))).take valueBytes

/-- Folds a leaf value upward through its sibling path using the low bits of `slot`. -/
def climb (leafValue : Bytes) (slot : Nat) (path : List Bytes) : Bytes :=
  path.zipIdx.foldl
    (fun current (sibling, level) =>
      if (slot >>> level) % 2 == 0 then node current sibling else node sibling current)
    leafValue

/-- **`Ver(pk, slot, proof)`**: hashes `proof.secret` with the full 64-bit `slot` into `V_0`,
folds `V_0` with the 32 siblings using the low 32 bits of `slot`, and accepts iff `V_32 = pk`. -/
def verify (pk : PublicKey) (slot : UInt64) (proof : Proof) : Bool :=
  climb (leaf proof.secret slot.toNat) slot.toNat proof.path == pk.bytes.toList

/-- Returns `some proof.secret` (the 40-byte VRF output) iff `verify pk slot proof` accepts. -/
def verifyOutput (pk : PublicKey) (slot : UInt64) (proof : Proof) : Option Bytes :=
  if verify pk slot proof then some proof.secret else none

/-- Byte-level verifier rejecting malformed public key or proof lengths. -/
def verifyBytes (pkBytes : Bytes) (slot : UInt64) (proofBytes : Bytes) : Bool :=
  if hpk : pkBytes.toArray.size = valueBytes then
    if hproof : proofBytes.toArray.size = LeanVrf.proofBytes then
      verify ⟨⟨pkBytes.toArray, hpk⟩⟩ slot ⟨⟨proofBytes.toArray, hproof⟩⟩
    else false
  else false

end LeanVrf
