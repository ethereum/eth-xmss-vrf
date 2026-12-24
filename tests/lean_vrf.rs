//! leanVRF known-answer, range, cache, encoding, and property tests.

use std::cell::RefCell;
use std::ops::{Range, RangeInclusive};

use eth_xmss_vrf::internals::{hash, shake256};
use eth_xmss_vrf::vrf::{
    PROOF_LEN, PUBLIC_KEY_LEN, Proof, PublicKey, SecretKey, TREE_DEPTH, Value, verify,
};
use eth_xmss_vrf::{Encoding, Error, SEED_LEN};
use proptest::collection::vec;
use proptest::prelude::*;

fn seed() -> [u8; 32] {
    hash(b"leanxmss vrf test")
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

/// The tree as `doc/lean_vrf/main.tex` defines it, one hash at a time.
struct Spec {
    seed: [u8; 32],
    slots: Range<u64>,
    batch: RefCell<(u64, Vec<u8>)>,
}

impl Spec {
    fn new(seed: [u8; 32], slots: RangeInclusive<u32>) -> Self {
        let slots = u64::from(*slots.start())..u64::from(*slots.end()) + 1;
        Self {
            seed,
            slots,
            batch: RefCell::new((u64::MAX, Vec::new())),
        }
    }

    fn shake40(parts: &[&[u8]]) -> Value {
        let mut out = [0u8; 40];
        shake256(parts, &mut out);
        out
    }

    fn secret(&self, slot: u64) -> Value {
        let mut batch = self.batch.borrow_mut();
        if batch.0 != slot / 1024 {
            let mut bytes = vec![0u8; 1024 * 40];
            shake256(
                &[b"VRF_SECRET", &self.seed, &(slot / 1024).to_le_bytes()],
                &mut bytes,
            );
            *batch = (slot / 1024, bytes);
        }
        batch.1[40 * (slot % 1024) as usize..][..40]
            .try_into()
            .unwrap()
    }

    fn node(&self, height: usize, index: u64) -> Value {
        let below = index << height..(index + 1) << height;
        if below.end <= self.slots.start || below.start >= self.slots.end {
            return Self::shake40(&[
                b"VRF_SURROGATE",
                &self.seed,
                &index.to_le_bytes(),
                &[height as u8],
            ]);
        }
        if height == 0 {
            return Self::shake40(&[b"VRF_LEAF", &self.secret(index), &index.to_le_bytes()]);
        }
        Self::shake40(&[
            &self.node(height - 1, 2 * index),
            &self.node(height - 1, 2 * index + 1),
        ])
    }
}

#[test]
fn vrf_many_cached_nodes() {
    let slots = 12_345..=162_344;
    let key = SecretKey::from_seed_pruned(seed(), slots.clone()).unwrap();
    let pk = key.public_key();
    assert_eq!(pk.to_bytes(), Spec::new(seed(), slots.clone()).node(TREE_DEPTH, 0));
    assert_eq!(
        hex(&pk.to_bytes()),
        "9903f6b6ccc6a0bde4c068f56648f1c5e390f3593248315f64c3e06a6204db800382b1d0a950d3d6"
    );
    for slot in [*slots.start(), 12_799, 12_800, 51_199, 51_200, *slots.end()] {
        let proof = key.prove(slot).unwrap();
        let output = verify(&pk, slot.into(), &proof).unwrap();
        assert_eq!(output, proof.output());
    }
}

#[test]
fn vrf_ranges_match_spec_and_pinned_roots() {
    for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
        let key = SecretKey::from_seed_pruned(seed(), slots.clone()).unwrap();
        let pk = key.public_key();
        let spec = Spec::new(seed(), slots.clone());
        assert_eq!(pk.to_bytes(), spec.node(TREE_DEPTH, 0), "{slots:?}");
        assert_eq!(hex(&pk.to_bytes()), expected, "{slots:?}");
        assert_eq!(key.slots(), slots);
        for slot in slots.clone() {
            let proof = key.prove(slot).unwrap();
            assert_eq!(proof.output(), spec.secret(slot.into()), "{slots:?}, slot {slot}");
            let output = pk.verify(slot.into(), &proof).unwrap();
            assert_eq!(output, proof.output());
        }
        let (before, after) = (slots.start().wrapping_sub(1), slots.end().wrapping_add(1));
        assert_eq!(
            key.prove(before).unwrap_err(),
            Error::InvalidVrfSlot { slot: before }
        );
        assert_eq!(
            key.prove(after).unwrap_err(),
            Error::InvalidVrfSlot { slot: after }
        );
    }
}

/// The root every binding's tests pin.
#[test]
fn vrf_shared_binding_vector() {
    let key = SecretKey::from_seed_pruned([9; 32], 100..=199).unwrap();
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
        SecretKey::from_seed_pruned(seed(), empty.clone()).unwrap_err(),
        Error::InvalidVrfRange { first: 5, last: 4 }
    );
    assert_eq!(
        SecretKey::generate_pruned(empty).unwrap_err(),
        Error::InvalidVrfRange { first: 5, last: 4 }
    );

    let key = SecretKey::from_seed_pruned(seed(), 0..=15).unwrap();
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
fn vrf_generate_pruned_produces_valid_distinct_keys() {
    let a = SecretKey::generate_pruned(10..=25).unwrap();
    let b = SecretKey::generate_pruned(10..=25).unwrap();
    assert_eq!(a.slots(), 10..=25);
    assert_ne!(a.to_bytes(), b.to_bytes());
    assert_ne!(a.public_key(), b.public_key());
    let proof = a.prove(17).unwrap();
    a.public_key().verify(17, &proof).unwrap();
}

#[test]
fn vrf_cache_bytes_round_trip_and_reject_tampering() {
    for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
        let built = SecretKey::from_seed_pruned(seed(), slots.clone()).unwrap();
        let (cache, pk) = (built.cache_to_bytes(), built.public_key());
        let secret = built.prove(*slots.start()).unwrap().output();
        assert!(
            !cache.windows(40).any(|window| window == secret),
            "{slots:?}: the cache holds a secret"
        );

        let key = SecretKey::from_cache_bytes(seed(), &pk, &cache).unwrap();
        assert_eq!(hex(&key.public_key().to_bytes()), expected, "{slots:?}");
        assert_eq!(key.cache_to_bytes(), cache);
        assert_eq!(
            key.prove(*slots.start()).unwrap(),
            built.prove(*slots.start()).unwrap()
        );

        let zero_pk = PublicKey::from([0u8; PUBLIC_KEY_LEN]);
        assert_eq!(
            SecretKey::from_cache_bytes(seed(), &zero_pk, &cache).unwrap_err(),
            Error::InvalidCache
        );
        assert_eq!(
            SecretKey::from_cache_bytes([0; 32], &pk, &cache).unwrap_err(),
            Error::InvalidCache
        );
        assert_eq!(
            SecretKey::from_cache_bytes(seed(), &pk, &cache[..cache.len() - 1]).unwrap_err(),
            Error::InvalidCache
        );
        assert_eq!(
            SecretKey::from_cache_bytes(seed(), &pk, &[&cache[..], &[0; 40]].concat()).unwrap_err(),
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
                SecretKey::from_cache_bytes(seed(), &pk, &wrong_range).unwrap_err(),
                Error::InvalidCache,
                "{slots:?} loaded as {first}..={last}"
            );
        }
    }
}

#[test]
fn vrf_debug_never_leaks_seed() {
    let key = SecretKey::from_seed_pruned([0xab; 32], 0..=3).unwrap();
    let debug = format!("{key:?}");
    assert!(!debug.contains("171"));
    assert!(!debug.contains("ab"));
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
    let text = include_str!("lean_vrf/known_answer.hex");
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
        let expected_pk = PublicKey::from_bytes(&unhex(parts[5])).unwrap();
        let expected_proof = Proof::from_bytes(&unhex(parts[6])).unwrap();

        let key = SecretKey::from_seed_pruned(seed_bytes, first..=last).unwrap();
        assert_eq!(key.public_key(), expected_pk, "{name}");
        assert_eq!(key.slots(), first..=last, "{name}");

        let proof = key.prove(slot).unwrap();
        assert_eq!(proof, expected_proof, "{name}");
        assert_eq!(
            verify(&expected_pk, slot.into(), &proof).unwrap(),
            proof.output(),
            "{name}"
        );

        let cache = key.cache_to_bytes();
        let loaded = SecretKey::from_cache_bytes(seed_bytes, &expected_pk, &cache).unwrap();
        assert_eq!(loaded.prove(slot).unwrap(), expected_proof, "{name}");
    }
}

/// Shared VRF reject vectors checked identically across Rust and all language bindings.
#[test]
fn vrf_known_answer_rejects() {
    let text = include_str!("lean_vrf/known_answer_rejects.hex");
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 11);
    for line in lines {
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 4, "malformed VRF reject line: {line}");
        let name = parts[0];
        let pk = PublicKey::from_bytes(&unhex(parts[1])).unwrap();
        let slot: u64 = parts[2].parse().unwrap();
        let proof = Proof::from_bytes(&unhex(parts[3])).unwrap();
        assert_eq!(
            verify(&pk, slot, &proof),
            Err(Error::VrfVerificationFailed { slot }),
            "{name}"
        );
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
        let key = SecretKey::from_seed_pruned(*s, *first..=*last).unwrap();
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
        let secret_key = (len != SEED_LEN).then(|| SecretKey::from_bytes(&bytes).err()).flatten();
        let cases = [
            (Encoding::VrfPublicKey, PUBLIC_KEY_LEN, PublicKey::from_bytes(&bytes).err()),
            (Encoding::VrfSecretKey, SEED_LEN, secret_key),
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
