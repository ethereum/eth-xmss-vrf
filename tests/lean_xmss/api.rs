//! leanXMSS keys, signatures and their byte encodings.

use eth_xmss_vrf::xmss::{
    LeafIndex, PUBLIC_KEY_LEN, PublicKey, SIGNATURE_LEN, SecretKey, Signature,
};
use eth_xmss_vrf::{Encoding, Error};
use proptest::collection::vec;
use proptest::prelude::*;

#[test]
fn signs_and_verifies_across_its_range_only() {
    let message = [0x42; 40];

    // A key pruned at 3 signs at the leaf indices 0 to 7.
    let key = SecretKey::from_seed_pruned([1; 32], 3).unwrap();
    assert_eq!(key.leaf_indices(), 0..=7);

    for leaf_index in [0, 2, 7] {
        let signature = key.sign(&message, leaf_index).unwrap();

        // The signature carries its leaf index, and verifies under the key.
        assert_eq!(signature.leaf_index(), leaf_index);
        key.public_key().verify(&message, &signature).unwrap();
    }

    // It signs at no leaf from 8 on.
    for leaf_index in [8, LeafIndex::MAX] {
        let error = key.sign(&message, leaf_index).unwrap_err();
        assert_eq!(error, Error::InvalidLeafIndex { leaf_index });
    }
}

#[test]
fn rejects_a_pruning_above_32() {
    let error = SecretKey::from_seed_pruned([1; 32], 33).unwrap_err();
    assert_eq!(error, Error::InvalidPruning { b: 33 });
    assert_eq!(error.to_string(), "leanXMSS pruning b = 33 is above 32");
    assert_eq!(
        SecretKey::generate_pruned(33).unwrap_err(),
        Error::InvalidPruning { b: 33 }
    );
}

#[test]
fn generate_pruned_produces_valid_distinct_keys() {
    let a = SecretKey::generate_pruned(2).unwrap();
    let b = SecretKey::generate_pruned(2).unwrap();
    assert_eq!(a.leaf_indices(), 0..=3);
    assert_ne!(a.to_bytes(), b.to_bytes());
    assert_ne!(a.public_key(), b.public_key());

    let msg = [0x99; 40];
    let sig = a.sign(&msg, 2).unwrap();
    a.public_key().verify(&msg, &sig).unwrap();
}

#[test]
fn cli_keygen_writes_loadable_cache() {
    use std::process::Command;

    let dir = std::env::temp_dir().join(format!(
        "eth-xmss-vrf-cli-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let bin = env!("CARGO_BIN_EXE_eth-xmss-vrf");

    // XMSS keygen
    let xmss_dir = dir.join("xmss");
    let out = Command::new(bin)
        .args(["xmss", "keygen", "--out", xmss_dir.to_str().unwrap(), "--b", "4"])
        .output()
        .expect("run eth-xmss-vrf xmss keygen");
    assert!(
        out.status.success(),
        "xmss cli failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let seed: [u8; 32] = std::fs::read(xmss_dir.join("seed.bin"))
        .unwrap()
        .try_into()
        .unwrap();
    let pk =
        PublicKey::from_bytes(&std::fs::read(xmss_dir.join("public_key.bin")).unwrap()).unwrap();
    let cache = std::fs::read(xmss_dir.join("cache.bin")).unwrap();

    let key = SecretKey::from_cache_bytes(seed, &pk, &cache).unwrap();
    assert_eq!(key.leaf_indices(), 0..=15);
    let msg = [0x42; 40];
    let sig = key.sign(&msg, 11).unwrap();
    pk.verify(&msg, &sig).unwrap();

    // Refuses to overwrite without --force.
    let second = Command::new(bin)
        .args(["xmss", "keygen", "--out", xmss_dir.to_str().unwrap(), "--b", "4"])
        .output()
        .expect("run eth-xmss-vrf second time");
    assert!(!second.status.success());

    // VRF keygen
    let vrf_dir = dir.join("vrf");
    let vrf_out = Command::new(bin)
        .args([
            "vrf",
            "keygen",
            "--out",
            vrf_dir.to_str().unwrap(),
            "--first",
            "100",
            "--last",
            "199",
        ])
        .output()
        .expect("run eth-xmss-vrf vrf keygen");
    assert!(
        vrf_out.status.success(),
        "vrf cli failed: {}",
        String::from_utf8_lossy(&vrf_out.stderr)
    );

    let vrf_seed: [u8; 32] = std::fs::read(vrf_dir.join("seed.bin"))
        .unwrap()
        .try_into()
        .unwrap();
    let vrf_pk =
        eth_xmss_vrf::vrf::PublicKey::from_bytes(&std::fs::read(vrf_dir.join("public_key.bin")).unwrap())
            .unwrap();
    let vrf_cache = std::fs::read(vrf_dir.join("cache.bin")).unwrap();
    let vrf_key =
        eth_xmss_vrf::vrf::SecretKey::from_cache_bytes(vrf_seed, &vrf_pk, &vrf_cache).unwrap();
    assert_eq!(vrf_key.slots(), 100..=199);
    let proof = vrf_key.prove(150).unwrap();
    let output = vrf_pk.verify(150, &proof).unwrap();
    assert_eq!(output, proof.output());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_pruned_public_key_depends_on_b() {
    let key = SecretKey::from_seed_pruned([1; 32], 3).unwrap();
    let longer = SecretKey::from_seed_pruned([1; 32], 4).unwrap();
    assert_ne!(key.public_key(), longer.public_key());
}

#[test]
fn verify_rejects_another_message_and_another_key() {
    let key = SecretKey::from_seed_pruned([2; 32], 3).unwrap();
    let other_key = SecretKey::from_seed_pruned([3; 32], 3).unwrap();
    let message = [0x42; 40];
    let signature = key.sign(&message, 7).unwrap();

    for (public_key, message) in [
        (key.public_key(), [0x43; 40]),
        (other_key.public_key(), message),
    ] {
        let error = public_key.verify(&message, &signature).unwrap_err();
        assert_eq!(error, Error::VerificationFailed { leaf_index: 7 });
    }
}

#[test]
fn secret_key_encodes_as_its_seed() {
    let seed = [4; 32];
    let key = SecretKey::from_seed_pruned(seed, 4).unwrap();

    assert_eq!(key.to_bytes(), seed);

    let restored = SecretKey::from_seed_pruned(key.to_bytes(), 4).unwrap();
    assert_eq!(restored.public_key(), key.public_key());
    let signature = restored.sign(&[7; 40], 9).unwrap();
    key.public_key().verify(&[7; 40], &signature).unwrap();
}

#[test]
fn key_loads_from_its_tree_cache() {
    let seed = [5; 32];
    let key = SecretKey::from_seed_pruned(seed, 4).unwrap();
    let message = [0x42; 40];
    let leaf_index = 9;

    let cache = key.cache_to_bytes();
    let loaded = SecretKey::from_cache_bytes(seed, &key.public_key(), &cache).unwrap();

    assert_eq!(loaded.public_key(), key.public_key());
    assert_eq!(loaded.leaf_indices(), key.leaf_indices());
    assert_eq!(loaded.cache_to_bytes(), cache);
    let signature = loaded.sign(&message, leaf_index).unwrap();
    assert_eq!(signature, key.sign(&message, leaf_index).unwrap());
    key.public_key().verify(&message, &signature).unwrap();

    let mut tampered = cache.clone();
    *tampered.last_mut().unwrap() ^= 1;
    let other = SecretKey::from_seed_pruned([6; 32], 4)
        .unwrap()
        .public_key();
    for (public_key, bytes) in [
        (key.public_key(), &cache[1..]),
        (key.public_key(), &tampered[..]),
        (other, &cache[..]),
    ] {
        assert_eq!(
            SecretKey::from_cache_bytes(seed, &public_key, bytes).unwrap_err(),
            Error::InvalidCache
        );
    }
}

#[test]
fn debug_output_never_contains_the_seed() {
    let key = SecretKey::from_seed_pruned([0xab; 32], 0).unwrap();

    let public_key = key.public_key();
    assert_eq!(
        format!("{key:?}"),
        format!("SecretKey {{ public_key: {public_key:?}, .. }}")
    );
}

proptest! {
    #[test]
    fn public_key_bytes_round_trip(bytes in any::<[u8; PUBLIC_KEY_LEN]>()) {
        let key = PublicKey::from_bytes(&bytes).unwrap();
        prop_assert_eq!(key.to_bytes(), bytes);
    }

    #[test]
    fn signature_bytes_round_trip(bytes in vec(any::<u8>(), SIGNATURE_LEN)) {
        let signature = Signature::from_bytes(&bytes).unwrap();
        prop_assert_eq!(&signature.to_bytes()[..], &bytes[..]);
        prop_assert_eq!(signature.leaf_index(), LeafIndex::from_be_bytes(bytes[..4].try_into().unwrap()));
    }

    #[test]
    fn decoders_reject_every_other_length(len in 0..2 * SIGNATURE_LEN) {
        let bytes = vec![0; len];

        // A 32-byte secret key is left undecoded: decoding it builds the whole tree.
        let secret_key = (len != 32).then(|| SecretKey::from_bytes(&bytes).err()).flatten();
        let cases = [
            (Encoding::XmssPublicKey, PUBLIC_KEY_LEN, PublicKey::from_bytes(&bytes).err()),
            (Encoding::XmssSecretKey, 32, secret_key),
            (Encoding::XmssSignature, SIGNATURE_LEN, Signature::from_bytes(&bytes).err()),
        ];
        for (encoding, expected, error) in cases {
            if len != expected {
                let error = error.unwrap();
                prop_assert_eq!(
                    &error,
                    &Error::InvalidLength { encoding, expected, actual: len }
                );
                prop_assert_eq!(
                    error.to_string(),
                    format!("{encoding} must be {expected} bytes, got {len}")
                );
            }
        }
    }
}
