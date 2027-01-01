//! The patched crate that the extraction reads against the crate as published.
//!
//! Debug assertions and overflow checks are on, as in the extracted code.

use original::xmss::SecretKey as Original;
use patched::xmss::SecretKey as Patched;
use sha3::{Digest, Keccak256};

/// A seed of distinct bytes, one with every bit clear, and one with every bit set.
fn seeds() -> [[u8; 32]; 3] {
    [core::array::from_fn(|i| (i * 37 + 11) as u8), [0; 32], [0xFF; 32]]
}

/// Checks the secret that derives the randomizers, which the published crate does not expose.
///
/// A signature carries the randomizer `R_0 + c`, where `c < 2^32` counts the failed trials and
/// `R_0` is the start of `Keccak256(secret | P | 0x00 | 18 | context | message | leaf index)`.
fn same_randomizer_secret(patched: &Patched, original: &Original) {
    let (message, leaf) = ([0x5A; 40], 0u32);
    let signature = original.sign(&message, leaf).unwrap().to_bytes();
    let first = Keccak256::new()
        .chain_update(patched.sk_prf)
        .chain_update(&patched.public_key().to_bytes()[..20])
        .chain_update(b"\0\x12leanXMSS:160-v1\0\0\0")
        .chain_update(message)
        .chain_update(leaf.to_be_bytes())
        .finalize();
    // The low 128 bits of the 160-bit sum: a wrong secret passes with probability `2^-96`.
    let low = |bytes: &[u8]| u128::from_be_bytes(bytes[4..20].try_into().unwrap());
    let trials = low(&signature[4..24]).wrapping_sub(low(&first));
    assert!(trials < 1 << 32, "the randomizer secrets differ");
}

/// Generates the key at width `W` with the patched crate and compares everything that it exposes.
fn same_key<const W: usize>(seed: &[u8; 32], log_lifetime: u32, original: &Original) {
    let patched = Patched::from_seed::<W>(seed, log_lifetime).unwrap();
    let context = format!("W = {W}, log_lifetime = {log_lifetime}");
    assert_eq!(
        patched.public_key().to_bytes(),
        original.public_key().to_bytes(),
        "{context}"
    );
    assert_eq!(patched.to_bytes(), original.to_bytes(), "{context}");
    same_randomizer_secret(&patched, original);
    assert_eq!(patched.leaf_indices(), original.leaf_indices(), "{context}");
    assert_eq!(patched.cache_to_bytes(), original.cache_to_bytes(), "{context}");
}

/// Loads a cache with both crates and compares the key, or the error.
///
/// Returns whether the cache was accepted.
fn same_load<const W: usize>(seed: &[u8; 32], public_key: [u8; 40], cache: &[u8]) -> bool {
    let original = Original::from_cache_bytes(seed, &public_key.into(), cache)
        .map(|k| (k.public_key().to_bytes(), k.cache_to_bytes()))
        .map_err(|e| format!("{e:?}"));
    let patched = Patched::from_cache_bytes::<W>(seed, &public_key.into(), cache)
        .map(|k| (k.public_key().to_bytes(), k.cache_to_bytes()))
        .map_err(|e| format!("{e:?}"));
    assert_eq!(patched, original);
    original.is_ok()
}

#[test]
fn small_keys_match_at_every_width() {
    for seed in &seeds() {
        for log_lifetime in 0..=6 {
            let original = Original::from_seed(seed, log_lifetime).unwrap();
            same_key::<1>(seed, log_lifetime, &original);
            same_key::<2>(seed, log_lifetime, &original);
            same_key::<3>(seed, log_lifetime, &original);
            same_key::<4>(seed, log_lifetime, &original);
            same_key::<8>(seed, log_lifetime, &original);
            same_key::<11>(seed, log_lifetime, &original);
        }
    }
}

#[test]
fn keys_around_the_cached_level_match() {
    let [seed, ..] = seeds();
    std::thread::scope(|scope| {
        for log_lifetime in 10..=15 {
            let seed = &seed;
            scope.spawn(move || {
                let original = Original::from_seed(seed, log_lifetime).unwrap();
                same_key::<8>(seed, log_lifetime, &original);
                same_key::<3>(seed, log_lifetime, &original);
            });
        }
    });
}

#[test]
fn a_lifetime_above_the_tree_is_the_same_error() {
    let [seed, ..] = seeds();
    for log_lifetime in [33, 63, 64, u32::MAX] {
        let original = Original::from_seed(&seed, log_lifetime).unwrap_err();
        let patched = Patched::from_seed::<4>(&seed, log_lifetime).map(|_| ()).unwrap_err();
        assert_eq!(format!("{patched:?}"), format!("{original:?}"));
    }
}

#[test]
fn caches_load_or_fail_alike() {
    let [seed, other, _] = seeds();
    for log_lifetime in [0, 3, 14] {
        let key = Original::from_seed(&seed, log_lifetime).unwrap();
        let (public_key, cache) = (key.public_key().to_bytes(), key.cache_to_bytes());
        assert!(same_load::<1>(&seed, public_key, &cache));
        assert!(same_load::<8>(&seed, public_key, &cache));
        assert!(!same_load::<8>(&other, public_key, &cache));
        // Every shorter length, then four longer ones.
        for len in 0..cache.len() {
            assert!(!same_load::<4>(&seed, public_key, &cache[..len]));
        }
        for extra in [1, 19, 20, 21] {
            let long = [cache.clone(), vec![0; extra]].concat();
            assert!(!same_load::<4>(&seed, public_key, &long));
        }
        // Each byte of the leaf range and of the nodes, then of the public key.
        for at in 0..cache.len() {
            let mut bad = cache.clone();
            bad[at] ^= 0x80;
            assert!(!same_load::<4>(&seed, public_key, &bad));
        }
        for at in 0..public_key.len() {
            let mut bad = public_key;
            bad[at] ^= 1;
            assert!(!same_load::<4>(&seed, bad, &cache));
        }
        // Other ranges, the full tree and the last leaf index included.
        for last in [0, 1, 2, 6, 7, 15, 0x3FFF, 0x7FFF_FFFF, u32::MAX] {
            let mut other_range = cache.clone();
            other_range[4..8].copy_from_slice(&last.to_le_bytes());
            same_load::<4>(&seed, public_key, &other_range);
        }
    }
}
