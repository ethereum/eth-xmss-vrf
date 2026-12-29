//! leanVRF: a Merkle tree of depth 32 over SHAKE256 with one leaf per slot, specified in
//! `doc/lean_vrf/main.tex`.
//!
//! `SecretKey::from_seed` builds the tree over an inclusive range of slots (`0..=Slot::MAX` for
//! the full `2^32`-slot tree, or a sub-range for testnets): each subtree with no slot in the range
//! is replaced by a deterministic surrogate, so the root depends on the range as well. Never reuse
//! one seed with two different slot ranges.
//!
//! Every value is 40 bytes ([`VALUE_LEN`]), and `SHAKE256_40` is the first 40 bytes of FIPS 202
//! SHAKE256 (`i`, `b`, and `j` as 8 little-endian bytes, `h` as 1 byte):
//!
//! ```text
//!     secret batch b   SHAKE256("VRF_SECRET" | seed | b) squeezed to 1024 * 40 bytes
//!     secret i         the 40 bytes at 40 * (i mod 1024) of secret batch floor(i / 1024)
//!     leaf i           SHAKE256_40("VRF_LEAF" | secret i | i)
//!     node             SHAKE256_40(left | right)
//!     surrogate        SHAKE256_40("VRF_SURROGATE" | seed | j | h)
//! ```
//!
//! Verification ([`PublicKey::verify`] / [`verify_bytes`]) runs 33 SHAKE256 permutations and works in
//! `no_std`.

use core::fmt;

use crate::keccak::{RATE, shake256};
use crate::{Encoding, Error};

pub use crate::{SEED_LEN, Seed};

#[cfg(feature = "std")]
mod proving;

#[cfg(feature = "gpu")]
pub use crate::GpuKeygen;
#[cfg(feature = "std")]
pub use proving::SecretKey;

/// Depth of the VRF Merkle tree (`2^32` slots, every `u32`).
pub const TREE_DEPTH: usize = 32;

/// Byte length of a VRF tree value (secret/output, leaf, internal node, surrogate, or root).
pub const VALUE_LEN: usize = 40;

/// Byte length of an encoded [`PublicKey`] (the 40-byte Merkle root).
pub const PUBLIC_KEY_LEN: usize = VALUE_LEN;

/// Byte length of a VRF [`Output`] (the slot's revealed 40-byte secret).
pub const OUTPUT_LEN: usize = VALUE_LEN;

/// Byte length of an encoded [`Proof`]: 40-byte secret followed by 32 × 40-byte siblings (1,320 B).
pub const PROOF_LEN: usize = VALUE_LEN * (TREE_DEPTH + 1);

/// A slot index (leaf of the VRF tree).
pub type Slot = u32;

/// A 40-byte secret, leaf, internal node, or surrogate of the VRF tree.
pub type Value = [u8; VALUE_LEN];

/// A 40-byte VRF output (the revealed slot secret).
pub type Output = [u8; OUTPUT_LEN];

const VRF_SECRET_DOMAIN: &[u8] = b"VRF_SECRET";
const VRF_LEAF_DOMAIN: &[u8] = b"VRF_LEAF";
const VRF_SURROGATE_DOMAIN: &[u8] = b"VRF_SURROGATE";
const SECRET_INPUT_LEN: usize = VRF_SECRET_DOMAIN.len() + SEED_LEN + 8;
const LEAF_INPUT_LEN: usize = VRF_LEAF_DOMAIN.len() + VALUE_LEN + 8;
const NODE_INPUT_LEN: usize = 2 * VALUE_LEN;
const SURROGATE_INPUT_LEN: usize = VRF_SURROGATE_DOMAIN.len() + SEED_LEN + 8 + 1;

// Input lengths are pairwise distinct (domain separation) and each fits in one SHAKE256 block.
const _: () = assert!(
    SECRET_INPUT_LEN == 50
        && SURROGATE_INPUT_LEN == 54
        && LEAF_INPUT_LEN == 56
        && NODE_INPUT_LEN == 80
);
const _: () = assert!(SURROGATE_INPUT_LEN < RATE && NODE_INPUT_LEN < RATE);
const _: () = assert!(PUBLIC_KEY_LEN == 40 && PROOF_LEN == 1320);

/// `SHAKE256_40` of `parts` concatenated.
fn shake40(parts: &[&[u8]]) -> Value {
    let mut out = [0u8; VALUE_LEN];
    shake256(parts, &mut out);
    out
}

fn verify_parts(root: &Value, slot: u64, secret: &Output, path: &[Value; TREE_DEPTH]) -> Result<Output, Error> {
    let mut current = shake40(&[VRF_LEAF_DOMAIN, secret, &slot.to_le_bytes()]);
    let mut index = slot;
    for sibling in path {
        let [left, right] = if index & 1 == 0 {
            [&current, sibling]
        } else {
            [sibling, &current]
        };
        index >>= 1;
        current = shake40(&[left, right]);
    }
    if current == *root {
        Ok(*secret)
    } else {
        Err(Error::VrfVerificationFailed { slot })
    }
}

/// A leanVRF public key: the 40-byte Merkle root of the slot commitment tree.
///
/// Keys order by their encoded bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicKey {
    root: Value,
}

impl PublicKey {
    /// Decodes a 40-byte VRF public key (root). Every 40-byte slice is a well-formed key.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 40`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array: &[u8; PUBLIC_KEY_LEN] = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::VrfPublicKey,
            expected: PUBLIC_KEY_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self::from(*array))
    }

    /// Encodes the VRF public key as its 40-byte Merkle root.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        self.root
    }

    /// Verifies that `proof` opens `slot` under this public key and returns the 40-byte VRF output.
    ///
    /// The leaf commits to all 64 bits of `slot`, while its 32 low bits choose the Merkle path.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::VrfVerificationFailed`] when the proof does not open `slot`.
    pub fn verify(&self, slot: u64, proof: &Proof) -> Result<Output, Error> {
        verify_parts(&self.root, slot, &proof.secret, &proof.path)
    }
}

impl From<[u8; PUBLIC_KEY_LEN]> for PublicKey {
    fn from(root: [u8; PUBLIC_KEY_LEN]) -> Self {
        Self { root }
    }
}

impl From<PublicKey> for [u8; PUBLIC_KEY_LEN] {
    fn from(key: PublicKey) -> Self {
        key.root
    }
}

impl TryFrom<&[u8]> for PublicKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

/// A leanVRF proof for one slot: the 40-byte slot secret (output) followed by 32 × 40-byte Merkle
/// siblings, bottom-up (1,320 bytes).
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Proof {
    secret: Output,
    path: [Value; TREE_DEPTH],
}

impl Proof {
    /// Returns the 40-byte VRF output (the slot's revealed secret).
    #[must_use]
    pub fn output(&self) -> Output {
        self.secret
    }

    /// Encodes the proof as 1,320 bytes: 40-byte secret followed by 32 siblings.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PROOF_LEN] {
        let mut out = [0u8; PROOF_LEN];
        out[..VALUE_LEN].copy_from_slice(&self.secret);
        out[VALUE_LEN..].copy_from_slice(self.path.as_flattened());
        out
    }

    /// Decodes a 1,320-byte VRF proof ([`Self::to_bytes`]).
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 1320`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array: &[u8; PROOF_LEN] = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::VrfProof,
            expected: PROOF_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self::from(*array))
    }
}

impl From<[u8; PROOF_LEN]> for Proof {
    fn from(bytes: [u8; PROOF_LEN]) -> Self {
        let (chunks, []) = bytes.as_chunks::<VALUE_LEN>() else {
            unreachable!("PROOF_LEN is (TREE_DEPTH + 1) * VALUE_LEN")
        };
        let secret = chunks[0];
        let path: [Value; TREE_DEPTH] = chunks[1..].try_into().unwrap();
        Self { secret, path }
    }
}

impl From<Proof> for [u8; PROOF_LEN] {
    fn from(proof: Proof) -> Self {
        proof.to_bytes()
    }
}

impl TryFrom<&[u8]> for Proof {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

impl fmt::Debug for Proof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Proof")
            .field("output", &self.secret)
            .finish_non_exhaustive()
    }
}

/// Verifies encoded `proof` bytes for `slot` under encoded `public_key` bytes without decoding a
/// [`PublicKey`] or [`Proof`] copy onto the stack, returning the 40-byte VRF output.
///
/// Works in `no_std`. Returns the exact same result as [`PublicKey::verify`].
/// The leaf commits to all 64 bits of `slot`, while its 32 low bits choose the Merkle path.
///
/// # Errors
///
/// Fails with [`Error::VrfVerificationFailed`] when the proof does not open `slot`.
pub fn verify_bytes(public_key: &[u8; PUBLIC_KEY_LEN], slot: u64, proof: &[u8; PROOF_LEN]) -> Result<Output, Error> {
    // Use fallible slice-splitting instead of indexing/unwrap so `formal/scripts/gen-asm.sh`
    // emits panic-free `no_std` scalar assembly.
    let (chunks, []) = proof.as_chunks::<VALUE_LEN>() else {
        return Err(Error::VrfVerificationFailed { slot });
    };
    let Some((secret, path)) = chunks.split_first() else {
        return Err(Error::VrfVerificationFailed { slot });
    };
    let Some((path, [])) = path.split_first_chunk::<TREE_DEPTH>() else {
        return Err(Error::VrfVerificationFailed { slot });
    };
    verify_parts(public_key, slot, secret, path)
}

#[cfg(test)]
mod verify_tests {
    use super::*;

    fn unhex(hex: &str) -> Vec<u8> {
        let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    }

    #[test]
    fn verify_bytes_matches_known_answer_vectors() {
        let cases = include_str!("../../tests/lean_vrf/known_answer.hex");
        assert_eq!(cases.lines().count(), 4);
        for line in cases.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let name = parts[0];
            let slot: u64 = parts[4].parse().unwrap();
            let pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(parts[5]).try_into().unwrap();
            let proof_bytes: [u8; PROOF_LEN] = unhex(parts[6]).try_into().unwrap();
            let pk = PublicKey::from(pk_bytes);
            let proof = Proof::from(proof_bytes);
            let expected = pk.verify(slot, &proof);
            assert_eq!(expected, Ok(proof.output()), "{name}");
            assert_eq!(verify_bytes(&pk_bytes, slot, &proof_bytes), expected, "{name}");
        }
    }

    #[test]
    fn verify_bytes_matches_known_answer_rejects() {
        let cases = include_str!("../../tests/lean_vrf/known_answer_rejects.hex");
        assert_eq!(cases.lines().count(), 11);
        for line in cases.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let name = parts[0];
            let pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(parts[1]).try_into().unwrap();
            let slot: u64 = parts[2].parse().unwrap();
            let proof_bytes: [u8; PROOF_LEN] = unhex(parts[3]).try_into().unwrap();
            let pk = PublicKey::from(pk_bytes);
            let proof = Proof::from(proof_bytes);
            let expected = pk.verify(slot, &proof);
            assert_eq!(expected, Err(Error::VrfVerificationFailed { slot }), "{name}");
            assert_eq!(verify_bytes(&pk_bytes, slot, &proof_bytes), expected, "{name}");
        }
    }
}
