//! Public keys, signatures, and `no_std` verification.

use crate::hash::{Digest, N, PublicParam};
use crate::tree::tree_fold;
use crate::wots::wots_leaf;
use crate::{LOG_LIFETIME, LeafIndex, Message, PUB_KEY_SIZE, Randomizer, SIG_SIZE, V};

/// A leanXMSS public key: 20-byte public parameter `P` followed by 20-byte Merkle `root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LeanXmssPublicKey {
    pub(crate) public_param: PublicParam,
    pub(crate) merkle_root: Digest,
}

impl LeanXmssPublicKey {
    pub fn to_bytes(&self) -> [u8; PUB_KEY_SIZE] {
        let mut out = [0u8; PUB_KEY_SIZE];
        out[..N].copy_from_slice(&self.public_param);
        out[N..].copy_from_slice(&self.merkle_root);
        out
    }

    pub fn from_bytes(bytes: &[u8; PUB_KEY_SIZE]) -> Self {
        Self {
            public_param: bytes[..N].try_into().unwrap(),
            merkle_root: bytes[N..].try_into().unwrap(),
        }
    }
}

/// Pops the next `L` bytes from `rest`.
fn take<const L: usize>(rest: &mut &[u8]) -> [u8; L] {
    let (first, tail) = rest.split_first_chunk().unwrap();
    *rest = tail;
    *first
}

/// A leanXMSS signature at one leaf index.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LeanXmssSignature {
    pub(crate) leaf_index: LeafIndex,
    pub(crate) randomizer: Randomizer,
    pub(crate) chain_values: [Digest; V],
    pub(crate) path: [Digest; LOG_LIFETIME],
}

impl LeanXmssSignature {
    pub fn leaf_index(&self) -> LeafIndex {
        self.leaf_index
    }

    /// Encodes as 2,264 bytes: `BE32(leaf_index) | randomizer | chain_values | path`.
    pub fn to_bytes(&self) -> [u8; SIG_SIZE] {
        let mut out = [0u8; SIG_SIZE];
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
        debug_assert_eq!(at, SIG_SIZE);
        out
    }

    /// Decodes a 2,264-byte signature ([`Self::to_bytes`]).
    pub fn from_bytes(bytes: &[u8; SIG_SIZE]) -> Self {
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

/// Returns whether `signature` is a valid leanXMSS signature of `message` under `pk`.
pub fn verify(pk: &LeanXmssPublicKey, message: &Message, signature: &LeanXmssSignature) -> bool {
    let pp = &pk.public_param;
    let root = &pk.merkle_root;
    let e = signature.leaf_index;
    wots_leaf(
        pp,
        root,
        e,
        message,
        &signature.randomizer,
        &signature.chain_values,
    )
    .is_some_and(|leaf| tree_fold(pp, e, leaf, &signature.path) == *root)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::wots::{chain_ends, digits, message_digest, wots_pk};
    use crate::{SecretKey, TARGET_SUM};

    pub(crate) const KNOWN_LEAF_INDEX: LeafIndex = 0xA5C3_7E19;

    fn unhex(hex: &str) -> Vec<u8> {
        let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    }

    pub(crate) fn known_seed_and_message() -> (SecretKey, Message) {
        (
            core::array::from_fn(|i| (37 * i + 11) as u8),
            core::array::from_fn(|i| (7 * i + 3) as u8),
        )
    }

    pub(crate) fn known_answer() -> (SecretKey, Message, LeanXmssPublicKey, LeanXmssSignature) {
        let mut lines = include_str!("../tests/lean_xmss/known_answer.hex")
            .lines()
            .map(unhex);
        let pk = LeanXmssPublicKey::from_bytes(&lines.next().unwrap().try_into().unwrap());
        let signature = LeanXmssSignature::from_bytes(&lines.next().unwrap().try_into().unwrap());
        assert_eq!(signature.leaf_index, KNOWN_LEAF_INDEX);
        let (seed, message) = known_seed_and_message();
        (seed, message, pk, signature)
    }

    fn root_of_any_sum(
        pp: &PublicParam,
        root: &Digest,
        message: &Message,
        signature: &LeanXmssSignature,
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
            let (case_pk, rest) = case.split_first_chunk().unwrap();
            let (case_message, case_signature) = rest.split_first_chunk().unwrap();
            let case_pk = LeanXmssPublicKey::from_bytes(case_pk);
            let case_signature = LeanXmssSignature::from_bytes(case_signature.try_into().unwrap());
            assert!(!verify(&case_pk, case_message, &case_signature), "{name}");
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
