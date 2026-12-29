//! Public keys, signatures, and `no_std` verification (`Verify`).

use core::fmt;

#[cfg(any(not(feature = "std"), test))]
use super::primitives::chain;
use super::primitives::{codeword, message_digest, node, wots_pk};
#[cfg(feature = "std")]
use super::{
    PREFIX_LEN,
    primitives::{chain_adrs, truncate},
};
use super::{
    CHAIN_LEN, Digest, LEAF_INDEX_SIZE, LOG_LIFETIME, LeafIndex, Message, N, PUBLIC_KEY_LEN,
    PUBLIC_PARAM_LEN, PublicParam, RANDOMIZER_LEN, Randomizer, SIGNATURE_LEN, V,
};
#[cfg(feature = "std")]
use crate::keccak::{OUT_LEN, hash_many};
use crate::{Encoding, Error};

fn verify_parts(
    pp: &PublicParam,
    root: &Digest,
    message: &Message,
    leaf_index: LeafIndex,
    randomizer: &Randomizer,
    chain_values: &[Digest; V],
    path: &[Digest; LOG_LIFETIME],
) -> Result<(), Error> {
    let valid = wots_leaf(pp, root, leaf_index, message, randomizer, chain_values)
        .is_some_and(|leaf| verify_merkle_proof(pp, leaf_index, leaf, path, root));
    if valid {
        Ok(())
    } else {
        Err(Error::VerificationFailed { leaf_index })
    }
}

/// Verifies encoded `signature` bytes of `message` under encoded `public_key` bytes without
/// decoding a [`PublicKey`] or [`Signature`] copy onto the stack.
///
/// Works in `no_std`. Returns the exact same result as [`PublicKey::verify`].
///
/// # Errors
///
/// Fails with [`Error::VerificationFailed`] naming the signature's leaf index when invalid.
pub fn verify_bytes(
    public_key: &[u8; PUBLIC_KEY_LEN],
    message: &Message,
    signature: &[u8; SIGNATURE_LEN],
) -> Result<(), Error> {
    let Some((leaf_bytes, rest)) = signature.split_first_chunk::<LEAF_INDEX_SIZE>() else {
        return Err(Error::VerificationFailed { leaf_index: 0 });
    };
    let leaf_index = LeafIndex::from_be_bytes(*leaf_bytes);
    let Some((pp, pk_rest)) = public_key.split_first_chunk::<PUBLIC_PARAM_LEN>() else {
        return Err(Error::VerificationFailed { leaf_index });
    };
    let Some((root, [])) = pk_rest.split_first_chunk::<N>() else {
        return Err(Error::VerificationFailed { leaf_index });
    };
    let Some((randomizer, rest)) = rest.split_first_chunk::<RANDOMIZER_LEN>() else {
        return Err(Error::VerificationFailed { leaf_index });
    };
    let (digests, []) = rest.as_chunks::<N>() else {
        return Err(Error::VerificationFailed { leaf_index });
    };
    let Some((chain_values, path)) = digests.split_first_chunk::<V>() else {
        return Err(Error::VerificationFailed { leaf_index });
    };
    let Some((path, [])) = path.split_first_chunk::<LOG_LIFETIME>() else {
        return Err(Error::VerificationFailed { leaf_index });
    };
    verify_parts(pp, root, message, leaf_index, randomizer, chain_values, path)
}

/// A leanXMSS public key: 20-byte public parameter `P` followed by 20-byte Merkle `root`.
///
/// Keys order by their encoded bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicKey {
    pub(super) public_param: PublicParam,
    pub(super) merkle_root: Digest,
}

impl PublicKey {
    /// Decodes a 40-byte public key. Every 40-byte slice is a well-formed key.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 40`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array: &[u8; PUBLIC_KEY_LEN] = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::XmssPublicKey,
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
        verify_parts(
            &self.public_param,
            &self.merkle_root,
            message,
            signature.leaf_index,
            &signature.randomizer,
            &signature.chain_values,
            &signature.path,
        )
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

/// A leanXMSS signature at one leaf index.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Signature {
    pub(super) leaf_index: LeafIndex,
    pub(super) randomizer: Randomizer,
    pub(super) chain_values: [Digest; V],
    pub(super) path: [Digest; LOG_LIFETIME],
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
            encoding: Encoding::XmssSignature,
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

/// Pops the next `L` bytes from `rest`.
fn take<const L: usize>(rest: &mut &[u8]) -> [u8; L] {
    let (first, tail) = rest.split_first_chunk().unwrap();
    *rest = tail;
    *first
}

// ---------------------------------------------------------------------------
// WOTS+C verification
// ---------------------------------------------------------------------------

/// `Ots.leaf`: recovers the WOTS Merkle leaf from a signature, or `None` if not a codeword.
pub(super) fn wots_leaf(
    pp: &PublicParam,
    root: &Digest,
    leaf_index: LeafIndex,
    message: &Message,
    randomizer: &Randomizer,
    chain_values: &[Digest; V],
) -> Option<Digest> {
    let digits = codeword(&message_digest(randomizer, pp, root, leaf_index, message))?;
    Some(wots_pk(
        pp,
        leaf_index,
        &chain_ends(pp, leaf_index, &digits, chain_values),
    ))
}

/// Completes each WOTS chain from position `digits[i]` to the end (`CHAIN_LEN - 1`), hashing one step
/// of all started chains as a batch.
#[cfg(feature = "std")]
pub(super) fn chain_ends(
    pp: &PublicParam,
    leaf_index: LeafIndex,
    digits: &[u8; V],
    chain_values: &[Digest; V],
) -> [Digest; V] {
    let mut ends = *chain_values;
    let mut input = [0u8; PREFIX_LEN + N];
    input[..PUBLIC_PARAM_LEN].copy_from_slice(pp);
    let mut inputs = [input; V];
    let mut digests = [[0u8; OUT_LEN]; V];
    for step in 0..CHAIN_LEN - 1 {
        let started = || (0..V).filter(|&i| usize::from(digits[i]) <= step);
        let count = started().count();
        for (i, input) in started().zip(&mut inputs) {
            input[PUBLIC_PARAM_LEN..PREFIX_LEN].copy_from_slice(&chain_adrs(leaf_index, i, step));
            input[PREFIX_LEN..].copy_from_slice(&ends[i]);
        }
        hash_many(
            inputs[..count].as_flattened(),
            PREFIX_LEN + N,
            digests[..count].as_flattened_mut(),
        );
        for (i, &digest) in started().zip(&digests) {
            ends[i] = truncate(digest);
        }
    }
    ends
}

/// Completes each WOTS chain from position `digits[i]` to the end (`CHAIN_LEN - 1`).
#[cfg(not(feature = "std"))]
pub(super) fn chain_ends(
    pp: &PublicParam,
    leaf_index: LeafIndex,
    digits: &[u8; V],
    chain_values: &[Digest; V],
) -> [Digest; V] {
    core::array::from_fn(|i| {
        chain(
            pp,
            leaf_index,
            i,
            usize::from(digits[i])..CHAIN_LEN - 1,
            chain_values[i],
        )
    })
}

// ---------------------------------------------------------------------------
// Merkle proof verification
// ---------------------------------------------------------------------------

/// Checks whether `leaf` at `leaf_index` hashes up through `path` to `expected_root`.
pub(super) fn verify_merkle_proof(
    pp: &PublicParam,
    leaf_index: LeafIndex,
    leaf: Digest,
    path: &[Digest],
    expected_root: &Digest,
) -> bool {
    compute_root(pp, leaf_index, leaf, path) == *expected_root
}

/// Computes the Merkle root above `leaf` at `leaf_index` by hashing up through `path`.
pub(super) fn compute_root(
    pp: &PublicParam,
    leaf_index: LeafIndex,
    mut current: Digest,
    path: &[Digest],
) -> Digest {
    let mut index = leaf_index;
    for (step, &sibling) in path.iter().enumerate() {
        let children = if index & 1 == 0 {
            [current, sibling]
        } else {
            [sibling, current]
        };
        index >>= 1;
        current = node(pp, step + 1, index, &children);
    }
    current
}

#[cfg(test)]
pub(super) mod tests {
    use super::super::primitives::digits;
    use super::super::{MESSAGE_LEN, Seed, TARGET_SUM};
    use super::*;

    pub(in super::super) const KNOWN_LEAF_INDEX: LeafIndex = 0xA5C3_7E19;

    pub(in super::super) fn unhex(hex: &str) -> Vec<u8> {
        let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    }

    pub(in super::super) fn known_seed_and_message() -> (Seed, Message) {
        (
            core::array::from_fn(|i| (37 * i + 11) as u8),
            core::array::from_fn(|i| (7 * i + 3) as u8),
        )
    }

    pub(in super::super) fn known_answer() -> (Seed, Message, PublicKey, Signature) {
        let mut lines = include_str!("../../tests/lean_xmss/known_answer.hex")
            .lines()
            .map(unhex);
        let pk = PublicKey::from_bytes(&lines.next().unwrap()).unwrap();
        let signature = Signature::from_bytes(&lines.next().unwrap()).unwrap();
        assert_eq!(signature.leaf_index, KNOWN_LEAF_INDEX);
        let (seed, message) = known_seed_and_message();
        (seed, message, pk, signature)
    }

    fn verify_any_sum(
        pp: &PublicParam,
        root: &Digest,
        message: &Message,
        signature: &Signature,
    ) -> ([u8; V], bool) {
        let e = signature.leaf_index;
        let x = digits(&message_digest(&signature.randomizer, pp, root, e, message));
        let leaf = wots_pk(pp, e, &chain_ends(pp, e, &x, &signature.chain_values));
        (x, verify_merkle_proof(pp, e, leaf, &signature.path, root))
    }

    #[test]
    fn chain_ends_match_single_chains() {
        let pp = [5; PUBLIC_PARAM_LEN];
        let chain_values = core::array::from_fn(|i| [i as u8; N]);
        let last = (CHAIN_LEN - 1) as u8;
        let mixed = core::array::from_fn(|i| (i % CHAIN_LEN) as u8);
        for digits in [mixed, [0; V], [last - 1; V], [last; V]] {
            let ends = core::array::from_fn(|i| {
                let steps = usize::from(digits[i])..CHAIN_LEN - 1;
                chain(&pp, KNOWN_LEAF_INDEX, i, steps, chain_values[i])
            });
            assert_eq!(chain_ends(&pp, KNOWN_LEAF_INDEX, &digits, &chain_values), ends);
        }
    }

    #[test]
    fn known_answer_verify_bytes() {
        let (_, message, pk, signature) = known_answer();
        let pk_bytes = pk.to_bytes();
        let sig_bytes = signature.to_bytes();
        assert_eq!(pk.verify(&message, &signature), Ok(()));
        assert_eq!(verify_bytes(&pk_bytes, &message, &sig_bytes), Ok(()));

        let mut moved = sig_bytes;
        moved[..4].copy_from_slice(&(KNOWN_LEAF_INDEX + 1).to_be_bytes());
        let expected_err = Err(Error::VerificationFailed {
            leaf_index: KNOWN_LEAF_INDEX + 1,
        });
        assert_eq!(verify_bytes(&pk_bytes, &message, &moved), expected_err);
        assert_eq!(pk.verify(&message, &Signature::from(moved)), expected_err);
    }

    #[test]
    fn known_answer_rejects() {
        let (_, message, pk, signature) = known_answer();
        let known = [&pk.to_bytes()[..], &message, &signature.to_bytes()].concat();
        let mut off_sums: Vec<usize> = Vec::new();
        let cases = include_str!("../../tests/lean_xmss/known_answer_rejects.hex");
        assert_eq!(cases.lines().count(), 11);
        for line in cases.lines() {
            let (name, hex) = line.split_once(' ').unwrap();
            let case = unhex(&hex.replace(' ', ""));
            let (case_pk_bytes, rest) = case.split_at(PUBLIC_KEY_LEN);
            let (case_message, case_signature_bytes) = rest.split_at(MESSAGE_LEN);
            let case_pk_arr: &[u8; PUBLIC_KEY_LEN] = case_pk_bytes.try_into().unwrap();
            let case_message: &Message = case_message.try_into().unwrap();
            let case_sig_arr: &[u8; SIGNATURE_LEN] = case_signature_bytes.try_into().unwrap();
            let case_pk = PublicKey::from(*case_pk_arr);
            let case_signature = Signature::from(*case_sig_arr);
            let expected_err = Err(Error::VerificationFailed {
                leaf_index: case_signature.leaf_index(),
            });
            assert_eq!(case_pk.verify(case_message, &case_signature), expected_err, "{name}");
            assert_eq!(
                verify_bytes(case_pk_arr, case_message, case_sig_arr),
                expected_err,
                "{name}"
            );
            if name.starts_with("digit_sum") {
                let (x, valid_path) =
                    verify_any_sum(&pk.public_param, &pk.merkle_root, &message, &case_signature);
                assert_eq!(
                    (case_pk, *case_message, valid_path),
                    (pk, message, true),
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
