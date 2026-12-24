//! Known-answer tests pinning the byte encodings and the leaf index inside the signature.

use crate::unhex;
use eth_xmss_vrf::Error;
use eth_xmss_vrf::xmss::{
    LeafIndex, MESSAGE_LEN, Message, PUBLIC_KEY_LEN, PublicKey, Signature,
};

/// The known answer's leaf index, the first four bytes of its signature.
const KNOWN_LEAF_INDEX: LeafIndex = 0xA5C3_7E19;

/// The known answer's message: `7i + 3`.
fn message() -> Message {
    std::array::from_fn(|i| u8::try_from((7 * i + 3) % 256).unwrap())
}

#[test]
fn the_known_answer_verifies_and_a_changed_leaf_index_does_not() {
    let mut lines = include_str!("known_answer.hex")
        .split_whitespace()
        .map(unhex);
    let public_key = PublicKey::from_bytes(&lines.next().unwrap()).unwrap();
    let bytes = lines.next().unwrap();

    let signature = Signature::from_bytes(&bytes).unwrap();
    assert_eq!(signature.leaf_index(), KNOWN_LEAF_INDEX);
    assert_eq!(&signature.to_bytes()[..], &bytes[..]);
    public_key.verify(&message(), &signature).unwrap();

    // The same bytes with the next leaf index do not verify: the digest binds the leaf index.
    let mut moved = bytes.clone();
    moved[..4].copy_from_slice(&(KNOWN_LEAF_INDEX + 1).to_be_bytes());
    let moved = Signature::from_bytes(&moved).unwrap();
    assert_eq!(
        public_key.verify(&message(), &moved),
        Err(Error::VerificationFailed {
            leaf_index: KNOWN_LEAF_INDEX + 1
        })
    );
}

#[test]
fn every_rejected_case_is_rejected() {
    for line in include_str!("known_answer_rejects.hex").lines() {
        let (name, rest) = line.split_once(' ').unwrap();
        let case = unhex(&rest.replace(' ', ""));
        let (public_key, rest) = case.split_at(PUBLIC_KEY_LEN);
        let (message, signature) = rest.split_at(MESSAGE_LEN);

        let public_key = PublicKey::from_bytes(public_key).unwrap();
        let signature = Signature::from_bytes(signature).unwrap();
        let verdict = public_key.verify(message.try_into().unwrap(), &signature);
        let leaf_index = signature.leaf_index();
        assert_eq!(
            verdict,
            Err(Error::VerificationFailed { leaf_index }),
            "{name}"
        );
    }
}
