//! leanXMSS keys, signatures and their byte encodings.

use std::num::NonZeroUsize;

use eth_xmss_vrf::xmss::{
    LeafIndex, PUBLIC_KEY_LEN, PublicKey, SIGNATURE_LEN, SecretKey, Signature,
};
use eth_xmss_vrf::{CancelToken, Encoding, Error, KeygenOptions};
use proptest::collection::vec;
use proptest::prelude::*;

#[test]
fn signs_and_verifies_across_its_range_only() {
    let message = [0x42; 40];

    // A key pruned at 3 signs at the leaf indices 0 to 7.
    let key = SecretKey::from_seed(&[1; 32], 3).unwrap();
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
fn rejects_a_log_lifetime_above_32() {
    let error = SecretKey::from_seed(&[1; 32], 33).unwrap_err();
    assert_eq!(error, Error::InvalidLogLifetime { log_lifetime: 33 });
    assert_eq!(error.to_string(), "leanXMSS log_lifetime = 33 is above 32");
}

#[cfg(feature = "cli")]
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

    let key = SecretKey::from_cache_bytes(&seed, &pk, &cache).unwrap();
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
        eth_xmss_vrf::vrf::SecretKey::from_cache_bytes(&vrf_seed, &vrf_pk, &vrf_cache).unwrap();
    assert_eq!(vrf_key.slots(), 100..=199);
    let proof = vrf_key.prove(150).unwrap();
    let output = vrf_pk.verify(150, &proof).unwrap();
    assert_eq!(output, proof.output());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn from_seed_with_options_matches_across_thread_counts() {
    let seed = [0x2a; 32];
    for b in [4u32, 10, 12] {
        let expected = SecretKey::from_seed(&seed, b).unwrap();
        let expected_pk = expected.public_key();
        let expected_cache = expected.cache_to_bytes();

        for threads in [1usize, 2, 8, 16] {
            let opts = KeygenOptions::new().with_threads(NonZeroUsize::new(threads).unwrap());
            let key = SecretKey::from_seed_with_options(&seed, b, opts).unwrap();
            assert_eq!(key.public_key(), expected_pk, "b={b} threads={threads}");
            assert_eq!(key.cache_to_bytes(), expected_cache, "b={b} threads={threads}");
        }
    }
}

#[test]
fn from_seed_with_options_progress_and_cancellation() {
    let seed = [0x5c; 32];
    let caller_tid = std::thread::current().id();

    // Progress is calling-thread-only, strictly monotonic, and finishes at done == total.
    for (b, threads) in [(4u32, 2usize), (12, 1), (12, 4)] {
        let mut events = Vec::new();
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(threads).unwrap())
            .with_progress(|done, total| {
                assert_eq!(std::thread::current().id(), caller_tid);
                events.push((done, total));
            });
        let key = SecretKey::from_seed_with_options(&seed, b, opts).unwrap();
        assert_eq!(key.public_key(), SecretKey::from_seed(&seed, b).unwrap().public_key());
        assert!(!events.is_empty());
        let expected_total = 1u64 << (b as usize).saturating_sub(10);
        let mut prev = 0;
        for &(done, total) in &events {
            assert_eq!(total, expected_total);
            assert!(done > prev && done <= total, "non-monotonic: {events:?}");
            prev = done;
        }
        assert_eq!(events.last().copied(), Some((expected_total, expected_total)));
    }

    // Invalid log_lifetime takes precedence over cancellation.
    let pre_cancelled = CancelToken::new();
    pre_cancelled.cancel();
    let opts = KeygenOptions::new().with_cancel(pre_cancelled.clone());
    assert_eq!(
        SecretKey::from_seed_with_options(&seed, 33, opts).unwrap_err(),
        Error::InvalidLogLifetime { log_lifetime: 33 }
    );

    // Pre-cancelled token stops before doing work or invoking progress.
    for threads in [1usize, 4] {
        let mut progress_called = false;
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(threads).unwrap())
            .with_cancel(pre_cancelled.clone())
            .with_progress(|_, _| progress_called = true);
        let err = SecretKey::from_seed_with_options(&seed, 12, opts).unwrap_err();
        assert_eq!(err, Error::Cancelled);
        assert!(!progress_called);
    }

    // Mid-flight cancellation via CancelToken from both threads == 1 and threads > 1.
    for threads in [1usize, 2, 4] {
        let token = CancelToken::new();
        let token_cb = token.clone();
        let mut seen = Vec::new();
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(threads).unwrap())
            .with_cancel(token)
            .with_progress(|done, total| {
                seen.push((done, total));
                token_cb.cancel();
            });
        let err = SecretKey::from_seed_with_options(&seed, 12, opts).unwrap_err();
        assert_eq!(err, Error::Cancelled);
        if threads == 1 {
            assert_eq!(seen, vec![(1, 4)], "expected cancellation at intermediate event");
        }
    }
}

#[test]
fn from_seed_with_options_respects_single_thread() {
    let mut events = Vec::new();
    let opts = KeygenOptions::new()
        .with_threads(NonZeroUsize::MIN)
        .with_progress(|done, total| {
            events.push((done, total));
            std::thread::sleep(std::time::Duration::from_millis(60));
        });
    SecretKey::from_seed_with_options(&[7; 32], 12, opts).unwrap();
    assert_eq!(events, vec![(1, 4), (2, 4), (3, 4), (4, 4)]);
}

#[cfg(feature = "cli")]
#[test]
fn cli_keygen_threads_flag_and_validation() {
    use std::process::Command;

    let dir = std::env::temp_dir().join(format!(
        "eth-xmss-vrf-cli-threads-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let bin = env!("CARGO_BIN_EXE_eth-xmss-vrf");
    std::fs::create_dir_all(&dir).unwrap();

    let seed = [0x11u8; 32];
    let seed_file = dir.join("input_seed.bin");
    std::fs::write(&seed_file, seed).unwrap();

    // XMSS --threads 2 succeeds and matches library output.
    let xmss_dir = dir.join("xmss-t2");
    let out = Command::new(bin)
        .args([
            "xmss",
            "keygen",
            "--out",
            xmss_dir.to_str().unwrap(),
            "--b",
            "11",
            "--seed-file",
            seed_file.to_str().unwrap(),
            "--threads",
            "2",
        ])
        .output()
        .expect("run eth-xmss-vrf xmss keygen --threads 2");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "xmss --threads 2 failed: {stderr}");
    assert!(
        stderr.contains("up to 2 threads"),
        "expected thread budget log, got: {stderr}"
    );
    let pk =
        PublicKey::from_bytes(&std::fs::read(xmss_dir.join("public_key.bin")).unwrap()).unwrap();
    assert_eq!(pk, SecretKey::from_seed(&seed, 11).unwrap().public_key());

    // XMSS --threads 0 is rejected.
    let xmss_zero = Command::new(bin)
        .args([
            "xmss",
            "keygen",
            "--out",
            dir.join("xmss-t0").to_str().unwrap(),
            "--b",
            "4",
            "--threads",
            "0",
        ])
        .output()
        .expect("run eth-xmss-vrf xmss keygen --threads 0");
    assert!(!xmss_zero.status.success());
    let zero_err = String::from_utf8_lossy(&xmss_zero.stderr);
    assert!(zero_err.contains("--threads"), "unexpected stderr: {zero_err}");

    // VRF --threads 2 on a multi-chunk range succeeds and matches library output.
    let vrf_dir = dir.join("vrf-t2");
    let out = Command::new(bin)
        .args([
            "vrf",
            "keygen",
            "--out",
            vrf_dir.to_str().unwrap(),
            "--first",
            "12345",
            "--last",
            "162344",
            "--seed-file",
            seed_file.to_str().unwrap(),
            "--threads",
            "2",
        ])
        .output()
        .expect("run eth-xmss-vrf vrf keygen --threads 2");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "vrf --threads 2 failed: {stderr}");
    assert!(
        stderr.contains("up to 2 threads"),
        "expected thread budget log, got: {stderr}"
    );
    let vrf_pk = eth_xmss_vrf::vrf::PublicKey::from_bytes(
        &std::fs::read(vrf_dir.join("public_key.bin")).unwrap(),
    )
    .unwrap();
    assert_eq!(
        vrf_pk,
        eth_xmss_vrf::vrf::SecretKey::from_seed(&seed, 12_345..=162_344)
            .unwrap()
            .public_key()
    );

    // VRF --threads 0 is rejected.
    let vrf_zero = Command::new(bin)
        .args([
            "vrf",
            "keygen",
            "--out",
            dir.join("vrf-t0").to_str().unwrap(),
            "--first",
            "100",
            "--last",
            "199",
            "--threads",
            "0",
        ])
        .output()
        .expect("run eth-xmss-vrf vrf keygen --threads 0");
    assert!(!vrf_zero.status.success());
    let zero_err = String::from_utf8_lossy(&vrf_zero.stderr);
    assert!(zero_err.contains("--threads"), "unexpected stderr: {zero_err}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn public_key_depends_on_log_lifetime() {
    let key = SecretKey::from_seed(&[1; 32], 3).unwrap();
    let longer = SecretKey::from_seed(&[1; 32], 4).unwrap();
    assert_ne!(key.public_key(), longer.public_key());
}

#[test]
fn verify_rejects_another_message_and_another_key() {
    let key = SecretKey::from_seed(&[2; 32], 3).unwrap();
    let other_key = SecretKey::from_seed(&[3; 32], 3).unwrap();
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
    let key = SecretKey::from_seed(&seed, 4).unwrap();

    assert_eq!(key.to_bytes(), seed);

    let restored = SecretKey::from_seed(&key.to_bytes(), 4).unwrap();
    assert_eq!(restored.public_key(), key.public_key());
    let signature = restored.sign(&[7; 40], 9).unwrap();
    key.public_key().verify(&[7; 40], &signature).unwrap();
}

#[test]
fn key_loads_from_its_tree_cache() {
    let seed = [5; 32];
    let key = SecretKey::from_seed(&seed, 4).unwrap();
    let message = [0x42; 40];
    let leaf_index = 9;

    let cache = key.cache_to_bytes();
    let loaded = SecretKey::from_cache_bytes(&seed, &key.public_key(), &cache).unwrap();

    assert_eq!(loaded.public_key(), key.public_key());
    assert_eq!(loaded.leaf_indices(), key.leaf_indices());
    assert_eq!(loaded.cache_to_bytes(), cache);
    let signature = loaded.sign(&message, leaf_index).unwrap();
    assert_eq!(signature, key.sign(&message, leaf_index).unwrap());
    key.public_key().verify(&message, &signature).unwrap();

    let mut tampered = cache.clone();
    *tampered.last_mut().unwrap() ^= 1;
    let other = SecretKey::from_seed(&[6; 32], 4)
        .unwrap()
        .public_key();
    for (public_key, bytes) in [
        (key.public_key(), &cache[1..]),
        (key.public_key(), &tampered[..]),
        (other, &cache[..]),
    ] {
        assert_eq!(
            SecretKey::from_cache_bytes(&seed, &public_key, bytes).unwrap_err(),
            Error::InvalidCache
        );
    }
}

#[test]
fn debug_output_never_contains_the_seed() {
    let key = SecretKey::from_seed(&[0xab; 32], 0).unwrap();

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

        let cases = [
            (Encoding::XmssPublicKey, PUBLIC_KEY_LEN, PublicKey::from_bytes(&bytes).err()),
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
