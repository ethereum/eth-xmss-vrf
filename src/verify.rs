//! Public keys, signatures, and `no_std` verification.

use core::fmt;

use crate::hash::{Digest, N, PublicParam};
use crate::tree::tree_fold;
use crate::wots::wots_leaf;
use crate::{
    Encoding, Error, LOG_LIFETIME, LeafIndex, Message, PUBLIC_KEY_LEN, Randomizer, SIGNATURE_LEN, V,
};

/// A leanXMSS public key: 20-byte public parameter `P` followed by 20-byte Merkle `root`.
///
/// Keys order by their encoded bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicKey {
    pub(crate) public_param: PublicParam,
    pub(crate) merkle_root: Digest,
}

impl PublicKey {
    /// Decodes a 40-byte public key. Every 40-byte slice is a well-formed key.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 40`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array: &[u8; PUBLIC_KEY_LEN] = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::PublicKey,
            expected: PUBLIC_KEY_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self::from(*array))
    }

    /// Encodes the key as its 20-byte public parameter followed by its 20-byte Merkle root.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        let mut out = [0u8; PUBLIC_KEY_LEN];
        out[..N].copy_from_slice(&self.public_param);
        out[N..].copy_from_slice(&self.merkle_root);
        out
    }

    /// Checks whether `signature` is a valid leanXMSS signature of `message` under this key.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::VerificationFailed`] naming the signature's leaf index when invalid.
    pub fn verify(&self, message: &Message, signature: &Signature) -> Result<(), Error> {
        let pp = &self.public_param;
        let root = &self.merkle_root;
        let e = signature.leaf_index;
        let valid = wots_leaf(
            pp,
            root,
            e,
            message,
            &signature.randomizer,
            &signature.chain_values,
        )
        .is_some_and(|leaf| tree_fold(pp, e, leaf, &signature.path) == *root);
        if valid {
            Ok(())
        } else {
            Err(Error::VerificationFailed { leaf_index: e })
        }
    }
}

impl From<[u8; PUBLIC_KEY_LEN]> for PublicKey {
    fn from(bytes: [u8; PUBLIC_KEY_LEN]) -> Self {
        Self {
            public_param: bytes[..N].try_into().unwrap(),
            merkle_root: bytes[N..].try_into().unwrap(),
        }
    }
}

impl From<PublicKey> for [u8; PUBLIC_KEY_LEN] {
    fn from(key: PublicKey) -> Self {
        key.to_bytes()
    }
}

impl TryFrom<&[u8]> for PublicKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

/// Pops the next `L` bytes from `rest`.
fn take<const L: usize>(rest: &mut &[u8]) -> [u8; L] {
    let (first, tail) = rest.split_first_chunk().unwrap();
    *rest = tail;
    *first
}

/// A leanXMSS signature at one leaf index.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Signature {
    pub(crate) leaf_index: LeafIndex,
    pub(crate) randomizer: Randomizer,
    pub(crate) chain_values: [Digest; V],
    pub(crate) path: [Digest; LOG_LIFETIME],
}

impl Signature {
    /// Returns the leaf index the signature was made at.
    #[must_use]
    pub fn leaf_index(&self) -> LeafIndex {
        self.leaf_index
    }

    /// Encodes as 2,264 bytes: `BE32(leaf_index) | randomizer | chain_values | path`.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; SIGNATURE_LEN] {
        let mut out = [0u8; SIGNATURE_LEN];
        let mut at = 0;
        let parts: [&[u8]; 4] = [
            &self.leaf_index.to_be_bytes(),
            &self.randomizer,
            self.chain_values.as_flattened(),
            self.path.as_flattened(),
        ];
        for part in parts {
            out[at..at + part.len()].copy_from_slice(part);
            at += part.len();
        }
        debug_assert_eq!(at, SIGNATURE_LEN);
        out
    }

    /// Decodes a 2,264-byte signature ([`Self::to_bytes`]).
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 2264`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array: &[u8; SIGNATURE_LEN] = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::Signature,
            expected: SIGNATURE_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self::from(*array))
    }
}

impl From<[u8; SIGNATURE_LEN]> for Signature {
    fn from(bytes: [u8; SIGNATURE_LEN]) -> Self {
        let mut rest = &bytes[..];
        let signature = Self {
            leaf_index: LeafIndex::from_be_bytes(take(&mut rest)),
            randomizer: take(&mut rest),
            chain_values: core::array::from_fn(|_| take(&mut rest)),
            path: core::array::from_fn(|_| take(&mut rest)),
        };
        debug_assert!(rest.is_empty());
        signature
    }
}

impl From<Signature> for [u8; SIGNATURE_LEN] {
    fn from(signature: Signature) -> Self {
        signature.to_bytes()
    }
}

impl TryFrom<&[u8]> for Signature {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

impl fmt::Debug for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Signature")
            .field("leaf_index", &self.leaf_index)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::wots::{chain_ends, digits, message_digest, wots_pk};
    use crate::{Seed, TARGET_SUM};

    pub(crate) const KNOWN_LEAF_INDEX: LeafIndex = 0xA5C3_7E19;

    fn unhex(hex: &str) -> Vec<u8> {
        let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    }

    pub(crate) fn known_seed_and_message() -> (Seed, Message) {
        (
            core::array::from_fn(|i| (37 * i + 11) as u8),
            core::array::from_fn(|i| (7 * i + 3) as u8),
        )
    }

    pub(crate) fn known_answer() -> (Seed, Message, PublicKey, Signature) {
        let mut lines = include_str!("../tests/lean_xmss/known_answer.hex")
            .lines()
            .map(unhex);
        let pk = PublicKey::from_bytes(&lines.next().unwrap()).unwrap();
        let signature = Signature::from_bytes(&lines.next().unwrap()).unwrap();
        assert_eq!(signature.leaf_index, KNOWN_LEAF_INDEX);
        let (seed, message) = known_seed_and_message();
        (seed, message, pk, signature)
    }

    fn root_of_any_sum(
        pp: &PublicParam,
        root: &Digest,
        message: &Message,
        signature: &Signature,
    ) -> ([u8; V], Digest) {
        let e = signature.leaf_index;
        let x = digits(&message_digest(&signature.randomizer, pp, root, e, message));
        let leaf = wots_pk(pp, e, &chain_ends(pp, e, &x, &signature.chain_values));
        (x, tree_fold(pp, e, leaf, &signature.path))
    }

    #[test]
    fn known_answer_rejects() {
        let (_, message, pk, signature) = known_answer();
        let known = [&pk.to_bytes()[..], &message, &signature.to_bytes()].concat();
        let mut off_sums: Vec<usize> = Vec::new();
        let cases = include_str!("../tests/lean_xmss/known_answer_rejects.hex");
        assert_eq!(cases.lines().count(), 11);
        for line in cases.lines() {
            let (name, hex) = line.split_once(' ').unwrap();
            let case = unhex(&hex.replace(' ', ""));
            let (case_pk, rest) = case.split_at(PUBLIC_KEY_LEN);
            let (case_message, case_signature) = rest.split_at(crate::MESSAGE_LEN);
            let case_pk = PublicKey::from_bytes(case_pk).unwrap();
            let case_message: &Message = case_message.try_into().unwrap();
            let case_signature = Signature::from_bytes(case_signature).unwrap();
            assert_eq!(
                case_pk.verify(case_message, &case_signature),
                Err(Error::VerificationFailed {
                    leaf_index: case_signature.leaf_index()
                }),
                "{name}"
            );
            if name.starts_with("digit_sum") {
                let (x, root) =
                    root_of_any_sum(&pk.public_param, &pk.merkle_root, &message, &case_signature);
                assert_eq!(
                    (case_pk, *case_message, root),
                    (pk, message, pk.merkle_root),
                    "{name}"
                );
                off_sums.push(x.iter().map(|&digit| usize::from(digit)).sum());
            } else {
                assert_eq!(
                    case.iter().zip(&known).filter(|(a, b)| a != b).count(),
                    1,
                    "{name}"
                );
            }
        }
        assert_eq!(off_sums, [TARGET_SUM - 1, TARGET_SUM + 1]);
    }
}
