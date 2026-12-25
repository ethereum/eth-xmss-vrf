//! Known-answer tests pinning the byte encodings and the leaf index inside the signature.

use crate::unhex;
use eth_xmss_vrf::Error;
use eth_xmss_vrf::xmss::{
    LeafIndex, MESSAGE_LEN, Message, PUBLIC_KEY_LEN, PublicKey, SIGNATURE_LEN, Signature, verify_bytes,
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
    let pk_bytes: [u8; PUBLIC_KEY_LEN] = lines.next().unwrap().try_into().unwrap();
    let public_key = PublicKey::from(pk_bytes);
    let bytes: [u8; SIGNATURE_LEN] = lines.next().unwrap().try_into().unwrap();

    let signature = Signature::from(bytes);
    assert_eq!(signature.leaf_index(), KNOWN_LEAF_INDEX);
    assert_eq!(signature.to_bytes(), bytes);
    public_key.verify(&message(), &signature).unwrap();
    assert_eq!(verify_bytes(&pk_bytes, &message(), &bytes), Ok(()));

    // The same bytes with the next leaf index do not verify: the digest binds the leaf index.
    let mut moved = bytes;
    moved[..4].copy_from_slice(&(KNOWN_LEAF_INDEX + 1).to_be_bytes());
    let expected_err = Err(Error::VerificationFailed {
        leaf_index: KNOWN_LEAF_INDEX + 1,
    });
    assert_eq!(verify_bytes(&pk_bytes, &message(), &moved), expected_err);
    let moved = Signature::from(moved);
    assert_eq!(public_key.verify(&message(), &moved), expected_err);
}

#[test]
fn every_rejected_case_is_rejected() {
    for line in include_str!("known_answer_rejects.hex").lines() {
        let (name, rest) = line.split_once(' ').unwrap();
        let case = unhex(&rest.replace(' ', ""));
        let (public_key, rest) = case.split_at(PUBLIC_KEY_LEN);
        let (message, signature) = rest.split_at(MESSAGE_LEN);

        let pk_bytes: &[u8; PUBLIC_KEY_LEN] = public_key.try_into().unwrap();
        let message: &Message = message.try_into().unwrap();
        let sig_bytes: &[u8; SIGNATURE_LEN] = signature.try_into().unwrap();

        let public_key = PublicKey::from(*pk_bytes);
        let signature = Signature::from(*sig_bytes);
        let verdict = public_key.verify(message, &signature);
        let leaf_index = signature.leaf_index();
        let expected_err = Err(Error::VerificationFailed { leaf_index });
        assert_eq!(verdict, expected_err, "{name}");
        assert_eq!(verify_bytes(pk_bytes, message, sig_bytes), expected_err, "{name}");
    }
}
