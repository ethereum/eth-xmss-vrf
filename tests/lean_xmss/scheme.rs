use crate::unhex;
use eth_xmss_vrf::Error;
use eth_xmss_vrf::xmss::*;

const N: usize = PUBLIC_KEY_LEN / 2;
const RANDOMIZER_LEN: usize = N;

fn test_message() -> Message {
    std::array::from_fn(|i| (i * 3 + 7) as u8)
}

fn pruned(seed: &Seed, b: u32) -> SecretKey {
    SecretKey::from_seed_pruned(*seed, b).unwrap()
}

/// `from_seed_pruned` matches the specification's test vectors: public keys for `b = 0, 1, 2`, and
/// a signature at leaf 3 for `b = 2`. `b = 33` fails.
#[test]
fn pruned_is_the_specifications_key() {
    let lines: Vec<Vec<u8>> = include_str!("spec.hex")
        .lines()
        .skip(1)
        .map(unhex)
        .collect();
    let seed: Seed = std::array::from_fn(|i| 0x80 + i as u8);
    for b in 0..3 {
        let sk = SecretKey::from_seed_pruned(seed, b).unwrap();
        assert_eq!(
            sk.public_key().to_bytes()[..],
            lines[b as usize][..],
            "b = {b}"
        );
        assert_eq!(sk.leaf_indices(), 0..=(1 << b) - 1);
    }
    let sk = SecretKey::from_seed_pruned(seed, 2).unwrap();
    let message: Message = lines[3][..].try_into().unwrap();
    let signature = sk.sign(&message, 3).unwrap();
    assert_eq!(signature.to_bytes()[..], lines[4][..]);
    sk.public_key().verify(&message, &signature).unwrap();
    assert_eq!(
        SecretKey::from_seed_pruned(seed, LOG_LIFETIME as u32 + 1).unwrap_err(),
        Error::InvalidPruning {
            b: LOG_LIFETIME as u32 + 1
        }
    );
    // `b = 11`, two nodes at the cached level. Checked against an independent implementation of the specification.
    let pk = pruned(&seed, 11).public_key().to_bytes();
    let pinned = "3c5d7a8eb0e41f036aed1ec76e185e723f21e830e9e506e18562281c6583b70c4f58673ca9ad16a4";
    assert_eq!(pk[..], unhex(pinned)[..]);
}

/// `signature` of `message` verifies under `pk`, and not when anything changes: its leaf index moved to a neighbour,
/// the message, one bit of the randomizer, of the first or the last chain value, of the first or the last path node, or
/// of the public key's parameter or the root's first or last byte.
fn verifies_and_binds(pk: &PublicKey, message: &Message, signature: &Signature) {
    let e = signature.leaf_index();
    assert!(pk.verify(message, signature).is_ok(), "at {e}");
    let mut bytes = signature.to_bytes();
    assert_eq!(Signature::from(bytes), *signature);
    bytes[..4].copy_from_slice(&(e ^ 1).to_be_bytes());
    assert!(pk.verify(message, &Signature::from(bytes)).is_err());
    let mut other_message = *message;
    other_message[0] ^= 1;
    assert!(pk.verify(&other_message, signature).is_err());
    let chains = 4 + RANDOMIZER_LEN;
    let path = SIGNATURE_LEN - LOG_LIFETIME * N;
    for at in [4, chains - 1, chains, path - 1, path, SIGNATURE_LEN - 1] {
        let mut bytes = signature.to_bytes();
        bytes[at] ^= 1;
        assert!(
            pk.verify(message, &Signature::from(bytes)).is_err(),
            "signature byte {at}"
        );
    }
    for at in [0, N, PUBLIC_KEY_LEN - 1] {
        let mut bytes = pk.to_bytes();
        bytes[at] ^= 1;
        assert!(
            PublicKey::from(bytes).verify(message, signature).is_err(),
            "public key byte {at}"
        );
    }
}

/// A pruned key signs at its first, middle and last leaf index, for `b` below, at and above the cached level.
#[test]
fn signatures_verify_and_bind() {
    let message = test_message();
    for b in [0, 1, 2, 10, 11] {
        let sk = pruned(&[b as u8; SEED_LEN], b);
        let last = (1 << b) - 1;
        for e in [0, last / 2, last] {
            let signature = sk.sign(&message, e).unwrap();
            assert_eq!(
                sk.sign(&message, e).unwrap(),
                signature,
                "signing is deterministic"
            );
            verifies_and_binds(&sk.public_key(), &message, &signature);
        }
    }
}

/// A key signs at no leaf index from `2^b` on.
#[test]
fn key_does_not_sign_outside_its_range() {
    let sk = pruned(&[0; SEED_LEN], 2);
    assert_eq!(
        sk.sign(&test_message(), 4),
        Err(Error::InvalidLeafIndex { leaf_index: 4 })
    );
}

/// One seed at two values of `b` gives two different keys: a signature of one doesn't verify under the other.
#[test]
fn keys_of_one_seed_have_their_own_parameters() {
    let (seed, message) = ([4; SEED_LEN], test_message());
    let (sk, other) = (pruned(&seed, 2), pruned(&seed, 3));
    let (pk, other_pk) = (sk.public_key(), other.public_key());
    assert_ne!(pk.to_bytes()[..N], other_pk.to_bytes()[..N]);
    assert_ne!(pk.to_bytes()[N..], other_pk.to_bytes()[N..]);
    let signature = sk.sign(&message, 3).unwrap();
    pk.verify(&message, &signature).unwrap();
    assert!(other_pk.verify(&message, &signature).is_err());
}

/// Public keys are ordered as their bytes, which order the claims of an aggregate: by `P`, then by the root.
#[test]
fn public_keys_are_ordered_as_their_bytes() {
    let key = |p: u8, root: u8| {
        PublicKey::from(std::array::from_fn(|i| if i < N { p } else { root }))
    };
    let keys = [key(1, 2), key(2, 1), key(1, 1), key(2, 2)];
    for a in &keys {
        for b in &keys {
            assert_eq!(a.cmp(b), a.to_bytes().cmp(&b.to_bytes()));
        }
    }
}

/// A key loaded from its cache signs like the original. A wrong cache is refused.
#[test]
fn cache_round_trip() {
    let seed = [2; SEED_LEN];
    let leaf_indices = 0..=4095;
    let sk = pruned(&seed, 12);
    assert_eq!(sk.leaf_indices(), leaf_indices);
    let pk = sk.public_key();
    let bytes = sk.cache_to_bytes();
    let loaded = SecretKey::from_cache_bytes(seed, &pk, &bytes).unwrap();
    assert_eq!(loaded.public_key(), pk);
    assert_eq!(loaded.leaf_indices(), leaf_indices);
    assert_eq!(loaded.cache_to_bytes(), bytes);
    for leaf_index in [0, 2047, 4095] {
        assert_eq!(
            loaded.sign(&test_message(), leaf_index).unwrap(),
            sk.sign(&test_message(), leaf_index).unwrap()
        );
    }
    for cut in [
        &bytes[1..],
        &bytes[8..],
        &bytes[..bytes.len() - 1],
        &bytes[..8],
        &bytes[..7],
        &[],
    ] {
        assert_eq!(
            SecretKey::from_cache_bytes(seed, &pk, cut).unwrap_err(),
            Error::InvalidCache
        );
    }
    // One node too many.
    let longer = [&bytes[..], &[0; N]].concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &longer).unwrap_err(),
        Error::InvalidCache
    );

    // One bit flipped in the leaf indices or in any of the four nodes.
    assert_eq!(bytes.len(), 8 + 4 * N);
    for at in [0, 1, 4, 5, 8, 8 + N, 8 + 2 * N, bytes.len() - 1] {
        let mut tampered = bytes.clone();
        tampered[at] ^= 1;
        assert_eq!(
            SecretKey::from_cache_bytes(seed, &pk, &tampered).unwrap_err(),
            Error::InvalidCache,
            "byte {at}"
        );
    }
    // Leaf indices that aren't `0..=2^b - 1`: `0..=2^13 - 2` (same number of one bits as `2^12 - 1`), swapped ends,
    // `0..=2^32 - 1`.
    let not_pruned = [
        &0u32.to_le_bytes()[..],
        &0x1FFEu32.to_le_bytes(),
        &bytes[8..],
    ]
    .concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &not_pruned).unwrap_err(),
        Error::InvalidCache
    );
    let swapped = [&bytes[4..8], &bytes[..4], &bytes[8..]].concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &swapped).unwrap_err(),
        Error::InvalidCache
    );
    let whole = [&0u32.to_le_bytes()[..], &u32::MAX.to_le_bytes(), &bytes[8..]].concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &whole).unwrap_err(),
        Error::InvalidCache
    );
    // Another key's cache.
    let other_pk = pruned(&[9; 32], 12).public_key();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &other_pk, &bytes).unwrap_err(),
        Error::InvalidCache
    );
}
