//! leanVRF known-answer, range, cache, encoding, and property tests.

use std::num::NonZeroUsize;
use std::ops::RangeInclusive;

use eth_xmss_vrf::vrf::{PROOF_LEN, PUBLIC_KEY_LEN, Proof, PublicKey, SecretKey, verify_bytes};
use eth_xmss_vrf::{CancelToken, Encoding, Error, KeygenOptions, SEED_LEN};
use proptest::collection::vec;
use proptest::prelude::*;

fn seed() -> [u8; 32] {
    // Keccak256(b"leanxmss vrf test")
    [
        0xae, 0x8a, 0xd4, 0x09, 0x1d, 0xca, 0x43, 0x64, 0x1a, 0x47, 0xec, 0xcc, 0x40, 0x10, 0xf7,
        0xf8, 0x4a, 0x6e, 0x9c, 0x8f, 0x2d, 0xf7, 0xf4, 0xee, 0x92, 0x96, 0x38, 0xeb, 0xfc, 0xfa,
        0xd0, 0x26,
    ]
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

const HIGH: u32 = u32::MAX - 2999;

/// Ranges that do and do not start at zero or end before a power of two, low and high in the tree,
/// one across `2^31` and one that ends at the last slot.
const RANGES: [RangeInclusive<u32>; 9] = [
    0..=0,
    0..=1023,
    5..=5,
    3..=999,
    700..=1700,
    1023..=1024,
    (1 << 31) - 3..=(1 << 31) + 2,
    HIGH..=HIGH + 1999,
    u32::MAX - 4..=u32::MAX,
];

/// Pinned roots matching the leanVRF specification (`doc/lean_vrf/main.tex`).
const ROOTS: [&str; 9] = [
    "b21394cc8ae2c395cfbb6a4e95b0797eff67b7f9bf9cfb400690aae48cbd52c1584aae4ae3b0e691",
    "c1ca81441b463b03d6f9ab54e692637c18279265b9bc3ce03f40a63e4c63d347c1db9b425108149f",
    "ac5340712811b71e34e47adf17e4a65706451bccfd2a52efd5a6d91933b773b68ae3e9dbdc39cf54",
    "609a86e82fa32c4359b418c3d510a9c514e56efe3c0ec4b4c633985d838e5851f6f71f9f26202b38",
    "a15bca7202a459294a7bd73941849ff98b6535bcd60c9432a396ecb760ce13babea6b0c0f38a1eef",
    "2ee5c79df70d71f385d5d79a3736420c02d2dcb26b8f2724806d3837ddc4df028726d0db25c03f4b",
    "6405e59729dec5164b0e05beff7045899cf075a9b11331203621f67cb19f77964edea0bd16dc9d75",
    "b7b1e30a1687181181e8439646d1c5abcfd85d1e9cb0e34c7eff9238d1bc859bcc8c4abcc8b4c60f",
    "295413220c0280a4d38e9e5ce22a6ca0ab81bb3c3d4aea5350194657fdadd68b3ee5a7c405698b1a",
];

#[test]
fn vrf_many_cached_nodes() {
    let slots = 12_345..=162_344;
    let key = SecretKey::from_seed(&seed(), slots.clone()).unwrap();
    let pk = key.public_key();
    assert_eq!(
        hex(&pk.to_bytes()),
        "9903f6b6ccc6a0bde4c068f56648f1c5e390f3593248315f64c3e06a6204db800382b1d0a950d3d6"
    );
    for slot in [*slots.start(), 12_799, 12_800, 51_199, 51_200, *slots.end()] {
        let proof = key.prove(slot).unwrap();
        let output = pk.verify(slot.into(), &proof).unwrap();
        assert_eq!(output, proof.output());
    }
}

/// The root every binding's tests pin.
#[test]
fn vrf_shared_binding_vector() {
    let key = SecretKey::from_seed(&[9; 32], 100..=199).unwrap();
    assert_eq!(
        hex(&key.public_key().to_bytes()),
        "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca"
    );
}

#[test]
fn vrf_bounds_and_64bit_slot_binding() {
    #[allow(clippy::reversed_empty_ranges)]
    let empty = 5..=4;
    assert_eq!(
        SecretKey::from_seed(&seed(), empty).unwrap_err(),
        Error::InvalidVrfRange { first: 5, last: 4 }
    );

    let key = SecretKey::from_seed(&seed(), 0..=15).unwrap();
    let pk = key.public_key();
    let proof = key.prove(9).unwrap();
    assert_eq!(pk.verify(9, &proof).unwrap(), proof.output());
    assert_eq!(
        pk.verify(10, &proof),
        Err(Error::VrfVerificationFailed { slot: 10 })
    );
    // The leaf commits to all 64 bits of the slot, not only the 32 bits choosing the path.
    let high_slot = 9 + (1u64 << 32);
    assert_eq!(
        pk.verify(high_slot, &proof),
        Err(Error::VrfVerificationFailed { slot: high_slot })
    );
}

#[test]
fn vrf_cache_bytes_round_trip_and_reject_tampering() {
    for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
        let built = SecretKey::from_seed(&seed(), slots.clone()).unwrap();
        let (cache, pk) = (built.cache_to_bytes(), built.public_key());
        let secret = built.prove(*slots.start()).unwrap().output();
        assert!(
            !cache.windows(40).any(|window| window == secret),
            "{slots:?}: the cache holds a secret"
        );

        let key = SecretKey::from_cache_bytes(&seed(), &pk, &cache).unwrap();
        assert_eq!(hex(&key.public_key().to_bytes()), expected, "{slots:?}");
        assert_eq!(key.cache_to_bytes(), cache);
        assert_eq!(
            key.prove(*slots.start()).unwrap(),
            built.prove(*slots.start()).unwrap()
        );

        let zero_pk = PublicKey::from([0u8; PUBLIC_KEY_LEN]);
        assert_eq!(
            SecretKey::from_cache_bytes(&seed(), &zero_pk, &cache).unwrap_err(),
            Error::InvalidCache
        );
        assert_eq!(
            SecretKey::from_cache_bytes(&[0; 32], &pk, &cache).unwrap_err(),
            Error::InvalidCache
        );
        assert_eq!(
            SecretKey::from_cache_bytes(&seed(), &pk, &cache[..cache.len() - 1]).unwrap_err(),
            Error::InvalidCache
        );
        assert_eq!(
            SecretKey::from_cache_bytes(&seed(), &pk, &[&cache[..], &[0; 40]].concat()).unwrap_err(),
            Error::InvalidCache
        );

        // Ranges with the same cached node count that the root alone doesn't distinguish.
        let (first, last) = (*slots.start(), *slots.end());
        for (first, last) in [
            (first.wrapping_sub(1), last),
            (first.wrapping_add(1), last),
            (first, last.wrapping_sub(1)),
            (first, last.wrapping_add(1)),
        ] {
            let wrong_range = [&first.to_le_bytes(), &last.to_le_bytes(), &cache[8..]].concat();
            assert_eq!(
                SecretKey::from_cache_bytes(&seed(), &pk, &wrong_range).unwrap_err(),
                Error::InvalidCache,
                "{slots:?} loaded as {first}..={last}"
            );
        }
    }
}

#[test]
fn vrf_debug_never_leaks_seed() {
    let key = SecretKey::from_seed(&[0xab; 32], 0..=3).unwrap();
    let debug = format!("{key:?}");
    assert!(!debug.contains("171"));
    assert!(!debug.contains("ab"));
}

#[test]
fn vrf_from_seed_with_options_matches_across_thread_counts() {
    let s = seed();
    for slots in [100..=199, 12_345..=162_344, 0..=524_287] {
        let expected = SecretKey::from_seed(&s, slots.clone()).unwrap();
        let expected_pk = expected.public_key();
        let expected_cache = expected.cache_to_bytes();

        for threads in [1usize, 2, 8, 16] {
            let opts = KeygenOptions::new().with_threads(NonZeroUsize::new(threads).unwrap());
            let key = SecretKey::from_seed_with_options(&s, slots.clone(), opts).unwrap();
            assert_eq!(key.public_key(), expected_pk, "{slots:?} threads={threads}");
            assert_eq!(
                key.cache_to_bytes(),
                expected_cache,
                "{slots:?} threads={threads}"
            );
        }
    }
}

#[test]
fn vrf_from_seed_with_options_progress_and_cancellation() {
    let s = seed();
    let caller_tid = std::thread::current().id();
    let slots = 0..=524_287; // 2^19 slots -> level 10, 512 cached nodes, 8 chunks.

    for threads in [1usize, 2, 4] {
        let mut events = Vec::new();
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(threads).unwrap())
            .with_progress(|done, total| {
                assert_eq!(std::thread::current().id(), caller_tid);
                events.push((done, total));
            });
        let key = SecretKey::from_seed_with_options(&s, slots.clone(), opts).unwrap();
        assert_eq!(
            key.public_key(),
            SecretKey::from_seed(&s, slots.clone()).unwrap().public_key()
        );
        assert!(!events.is_empty());
        let mut prev = 0;
        for &(done, total) in &events {
            assert_eq!(total, 512);
            assert!(done > prev && done <= total, "non-monotonic: {events:?}");
            prev = done;
        }
        assert_eq!(events.last().copied(), Some((512, 512)));
    }

    // Invalid slot range takes precedence over cancellation.
    let pre_cancelled = CancelToken::new();
    pre_cancelled.cancel();
    #[allow(clippy::reversed_empty_ranges)]
    let empty = 5..=4;
    let opts = KeygenOptions::new().with_cancel(pre_cancelled.clone());
    assert_eq!(
        SecretKey::from_seed_with_options(&s, empty, opts).unwrap_err(),
        Error::InvalidVrfRange { first: 5, last: 4 }
    );

    // Pre-cancelled token returns immediately without calling progress.
    for threads in [1usize, 4] {
        let mut progress_called = false;
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(threads).unwrap())
            .with_cancel(pre_cancelled.clone())
            .with_progress(|_, _| progress_called = true);
        let err = SecretKey::from_seed_with_options(&s, slots.clone(), opts).unwrap_err();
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
        let err = SecretKey::from_seed_with_options(&s, slots.clone(), opts).unwrap_err();
        assert_eq!(err, Error::Cancelled);
        if threads == 1 {
            assert_eq!(seen.len(), 1);
            assert!(seen[0].0 < seen[0].1, "expected cancellation at intermediate event: {seen:?}");
        }
    }
}

#[test]
fn vrf_from_seed_with_options_respects_single_thread() {
    let mut events = Vec::new();
    let opts = KeygenOptions::new()
        .with_threads(NonZeroUsize::MIN)
        .with_progress(|done, total| {
            events.push((done, total));
            std::thread::sleep(std::time::Duration::from_millis(60));
        });
    SecretKey::from_seed_with_options(&seed(), 0..=262_143, opts).unwrap();
    let total = events[0].1;
    let step = events[0].0;
    assert!(total / step >= 4, "{events:?}");
    let want: Vec<_> = (1..=total / step).map(|i| (i * step, total)).collect();
    assert_eq!(events, want);
}

fn unhex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// Shared VRF known-answer vectors checked identically across Rust and all language bindings.
#[test]
fn vrf_known_answer_vectors() {
    let text = include_str!("known_answer.hex");
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 4);
    for line in lines {
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 7, "malformed VRF KAT line: {line}");
        let name = parts[0];
        let seed_bytes: [u8; SEED_LEN] = unhex(parts[1]).try_into().unwrap();
        let first: u32 = parts[2].parse().unwrap();
        let last: u32 = parts[3].parse().unwrap();
        let slot: u32 = parts[4].parse().unwrap();
        let expected_pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(parts[5]).try_into().unwrap();
        let expected_proof_bytes: [u8; PROOF_LEN] = unhex(parts[6]).try_into().unwrap();
        let expected_pk = PublicKey::from(expected_pk_bytes);
        let expected_proof = Proof::from(expected_proof_bytes);

        let key = SecretKey::from_seed(&seed_bytes, first..=last).unwrap();
        assert_eq!(key.public_key(), expected_pk, "{name}");
        assert_eq!(key.slots(), first..=last, "{name}");

        let proof = key.prove(slot).unwrap();
        assert_eq!(proof, expected_proof, "{name}");
        assert_eq!(
            expected_pk.verify(slot.into(), &proof).unwrap(),
            proof.output(),
            "{name}"
        );
        assert_eq!(
            verify_bytes(&expected_pk_bytes, slot.into(), &expected_proof_bytes).unwrap(),
            proof.output(),
            "{name}"
        );

        let cache = key.cache_to_bytes();
        let loaded = SecretKey::from_cache_bytes(&seed_bytes, &expected_pk, &cache).unwrap();
        assert_eq!(loaded.prove(slot).unwrap(), expected_proof, "{name}");
    }
}

/// Shared VRF reject vectors checked identically across Rust and all language bindings.
#[test]
fn vrf_known_answer_rejects() {
    let text = include_str!("known_answer_rejects.hex");
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 11);
    for line in lines {
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 4, "malformed VRF reject line: {line}");
        let name = parts[0];
        let pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(parts[1]).try_into().unwrap();
        let slot: u64 = parts[2].parse().unwrap();
        let proof_bytes: [u8; PROOF_LEN] = unhex(parts[3]).try_into().unwrap();
        let pk = PublicKey::from(pk_bytes);
        let proof = Proof::from(proof_bytes);
        let expected_err = Err(Error::VrfVerificationFailed { slot });
        assert_eq!(pk.verify(slot, &proof), expected_err, "{name}");
        assert_eq!(verify_bytes(&pk_bytes, slot, &proof_bytes), expected_err, "{name}");
    }
}

/// Regenerates `tests/lean_vrf/known_answer.hex` and `tests/lean_vrf/known_answer_rejects.hex`.
#[test]
#[ignore]
fn write_vrf_known_answers() {
    use std::fmt::Write;

    let cases: [(&str, [u8; 32], u32, u32, u32); 4] = [
        ("range_100_199_mid", [9u8; 32], 100, 199, 150),
        ("single_slot_zero", seed(), 0, 0, 0),
        ("cross_2pow31", seed(), (1 << 31) - 3, (1 << 31) + 2, 1 << 31),
        ("high_slot_u32_max", seed(), u32::MAX - 4, u32::MAX, u32::MAX),
    ];

    let mut valid_out = String::new();
    let mut base_pk = [0u8; PUBLIC_KEY_LEN];
    let mut base_proof = [0u8; PROOF_LEN];
    for (idx, (name, s, first, last, slot)) in cases.iter().enumerate() {
        let key = SecretKey::from_seed(s, *first..=*last).unwrap();
        let pk = key.public_key().to_bytes();
        let proof = key.prove(*slot).unwrap().to_bytes();
        if idx == 0 {
            base_pk = pk;
            base_proof = proof;
        }
        writeln!(
            valid_out,
            "{name} {} {first} {last} {slot} {} {}",
            hex(s),
            hex(&pk),
            hex(&proof)
        )
        .unwrap();
    }

    let flip = |bytes: &[u8], at: usize| {
        let mut out = bytes.to_vec();
        out[at] ^= 1;
        out
    };
    let mut reject_out = String::new();
    let mut push_reject = |name: &str, pk: &[u8], slot: u64, proof: &[u8]| {
        writeln!(reject_out, "{name} {} {slot} {}", hex(pk), hex(proof)).unwrap();
    };
    push_reject("wrong_slot", &base_pk, 151, &base_proof);
    push_reject("slot_plus_2pow32", &base_pk, 150 + (1u64 << 32), &base_proof);
    push_reject("slot_u64_max", &base_pk, u64::MAX, &base_proof);
    push_reject("root_first_byte", &flip(&base_pk, 0), 150, &base_proof);
    push_reject("root_last_byte", &flip(&base_pk, PUBLIC_KEY_LEN - 1), 150, &base_proof);
    push_reject("secret_first_byte", &base_pk, 150, &flip(&base_proof, 0));
    push_reject("secret_last_byte", &base_pk, 150, &flip(&base_proof, 39));
    push_reject("first_sibling_first_byte", &base_pk, 150, &flip(&base_proof, 40));
    push_reject("first_sibling_last_byte", &base_pk, 150, &flip(&base_proof, 79));
    push_reject("last_sibling_first_byte", &base_pk, 150, &flip(&base_proof, PROOF_LEN - 40));
    push_reject("last_sibling_last_byte", &base_pk, 150, &flip(&base_proof, PROOF_LEN - 1));

    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lean_vrf/");
    std::fs::write(format!("{dir}known_answer.hex"), valid_out).unwrap();
    std::fs::write(format!("{dir}known_answer_rejects.hex"), reject_out).unwrap();
}

proptest! {
    #[test]
    fn vrf_public_key_round_trip(bytes in any::<[u8; PUBLIC_KEY_LEN]>()) {
        let pk = PublicKey::from_bytes(&bytes).unwrap();
        prop_assert_eq!(pk.to_bytes(), bytes);
    }

    #[test]
    fn vrf_proof_round_trip(bytes in vec(any::<u8>(), PROOF_LEN)) {
        let proof = Proof::from_bytes(&bytes).unwrap();
        prop_assert_eq!(&proof.to_bytes()[..], &bytes[..]);
        prop_assert_eq!(&proof.output()[..], &bytes[..40]);
    }

    #[test]
    fn vrf_decoders_reject_every_other_length(len in 0..2 * PROOF_LEN) {
        let bytes = vec![0u8; len];
        let cases = [
            (Encoding::VrfPublicKey, PUBLIC_KEY_LEN, PublicKey::from_bytes(&bytes).err()),
            (Encoding::VrfProof, PROOF_LEN, Proof::from_bytes(&bytes).err()),
        ];
        for (encoding, expected, error) in cases {
            if len != expected {
                let error = error.unwrap();
                prop_assert_eq!(
                    &error,
                    &Error::InvalidLength { encoding, expected, actual: len }
                );
            }
        }
    }
}
