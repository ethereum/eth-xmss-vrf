//! Differential, KAT, C-ABI status code, alignment, aliasing, concurrency, and proptest checks of
//! leanVRF verification: the proved assembly on Linux (the Rust verifier elsewhere) against
//! `eth_xmss_vrf::vrf`'s pure Rust verifier.

use std::ptr;
use std::sync::LazyLock;

use eth_xmss_vrf::Error;
use eth_xmss_vrf::vrf::{OUTPUT_LEN, PROOF_LEN, PUBLIC_KEY_LEN, Proof, PublicKey, SecretKey};
use proptest::prelude::*;
use proved::vrf::RawVerifyResult;

const SLOT: u32 = 150;

static KEY: LazyLock<SecretKey> =
    LazyLock::new(|| SecretKey::from_seed(&[0x09; 32], 100..=199).unwrap());
static VALID_PROOF: LazyLock<Proof> = LazyLock::new(|| KEY.prove(SLOT).unwrap());

fn reference_verify(pk: &[u8; PUBLIC_KEY_LEN], slot: u64, proof: &[u8; PROOF_LEN]) -> bool {
    let pk = PublicKey::from(*pk);
    let proof = Proof::from(*proof);
    pk.verify(slot, &proof).is_ok()
}

fn unhex(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0);
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn linux_uses_proved_vrf_assembly() {
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    const {
        assert!(
            proved::USING_PROVED_ASM,
            "Linux x86_64/aarch64 bindings must execute the proved leanVRF assembly"
        );
    }
}

#[test]
fn known_answer_vectors_and_rejects() {
    let vrf_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/lean_vrf/");

    let valid_text = std::fs::read_to_string(format!("{vrf_dir}known_answer.hex")).unwrap();
    let valid_lines: Vec<&str> = valid_text.lines().collect();
    assert_eq!(valid_lines.len(), 4);

    for line in &valid_lines {
        let p: Vec<&str> = line.split_whitespace().collect();
        let name = p[0];
        let slot: u64 = p[4].parse::<u32>().unwrap().into();
        let pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(p[5]).try_into().unwrap();
        let proof_bytes: [u8; PROOF_LEN] = unhex(p[6]).try_into().unwrap();

        let pk = PublicKey::from(pk_bytes);
        let proof = Proof::from(proof_bytes);
        let expected_output: [u8; OUTPUT_LEN] = proof_bytes[..OUTPUT_LEN].try_into().unwrap();

        assert!(
            proved::vrf::verify_bytes(&pk_bytes, slot, &proof_bytes),
            "{name}"
        );
        assert_eq!(
            proved::vrf::verify(&pk, slot, &proof),
            Ok(expected_output),
            "{name}"
        );
        assert_eq!(pk.verify(slot, &proof), Ok(expected_output), "{name}");
        assert_eq!(
            unsafe {
                proved::vrf::verify_raw(
                    pk_bytes.as_ptr(),
                    pk_bytes.len(),
                    slot,
                    proof_bytes.as_ptr(),
                    proof_bytes.len(),
                )
            },
            RawVerifyResult::Valid,
            "{name}"
        );
    }

    let reject_text =
        std::fs::read_to_string(format!("{vrf_dir}known_answer_rejects.hex")).unwrap();
    let reject_lines: Vec<&str> = reject_text.lines().collect();
    assert_eq!(reject_lines.len(), 11);
    assert_eq!(valid_lines.len() + reject_lines.len(), 15);

    for line in &reject_lines {
        let p: Vec<&str> = line.split_whitespace().collect();
        let name = p[0];
        let pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(p[1]).try_into().unwrap();
        let slot: u64 = p[2].parse().unwrap();
        let proof_bytes: [u8; PROOF_LEN] = unhex(p[3]).try_into().unwrap();

        let pk = PublicKey::from(pk_bytes);
        let proof = Proof::from(proof_bytes);

        assert!(
            !proved::vrf::verify_bytes(&pk_bytes, slot, &proof_bytes),
            "reject vector accepted: {name}"
        );
        assert_eq!(
            proved::vrf::verify(&pk, slot, &proof),
            Err(Error::VrfVerificationFailed { slot }),
            "{name}"
        );
        assert_eq!(
            pk.verify(slot, &proof),
            Err(Error::VrfVerificationFailed { slot }),
            "{name}"
        );
        assert_eq!(
            unsafe {
                proved::vrf::verify_raw(
                    pk_bytes.as_ptr(),
                    pk_bytes.len(),
                    slot,
                    proof_bytes.as_ptr(),
                    proof_bytes.len(),
                )
            },
            RawVerifyResult::InvalidProof,
            "{name}"
        );
    }
}

#[test]
fn raw_verify_covers_all_status_codes() {
    let pk = KEY.public_key().to_bytes();
    let proof = VALID_PROOF.to_bytes();
    let slot = u64::from(SLOT);

    unsafe {
        // 0: Valid
        assert_eq!(
            proved::vrf::verify_raw(pk.as_ptr(), PUBLIC_KEY_LEN, slot, proof.as_ptr(), PROOF_LEN),
            RawVerifyResult::Valid
        );

        // 1: InvalidProof
        assert_eq!(
            proved::vrf::verify_raw(
                pk.as_ptr(),
                PUBLIC_KEY_LEN,
                slot + 1,
                proof.as_ptr(),
                PROOF_LEN
            ),
            RawVerifyResult::InvalidProof
        );

        // 2: PkNull (null pk with any non-zero length, checked before proof)
        for bad_len in [
            1usize,
            PUBLIC_KEY_LEN - 1,
            PUBLIC_KEY_LEN,
            PUBLIC_KEY_LEN + 1,
            usize::MAX,
        ] {
            assert_eq!(
                proved::vrf::verify_raw(ptr::null(), bad_len, slot, proof.as_ptr(), PROOF_LEN),
                RawVerifyResult::PkNull
            );
            assert_eq!(
                proved::vrf::verify_raw(ptr::null(), bad_len, slot, ptr::null(), 0),
                RawVerifyResult::PkNull
            );
        }

        // 3: PkLen (including null with len == 0, and non-null with wrong lengths)
        assert_eq!(
            proved::vrf::verify_raw(ptr::null(), 0, slot, proof.as_ptr(), PROOF_LEN),
            RawVerifyResult::PkLen
        );
        assert_eq!(
            proved::vrf::verify_raw(ptr::null(), 0, slot, ptr::null(), 0),
            RawVerifyResult::PkLen
        );
        for bad_len in [0usize, 1, PUBLIC_KEY_LEN - 1, PUBLIC_KEY_LEN + 1, PROOF_LEN] {
            assert_eq!(
                proved::vrf::verify_raw(pk.as_ptr(), bad_len, slot, proof.as_ptr(), PROOF_LEN),
                RawVerifyResult::PkLen
            );
        }

        // 4: ProofNull (valid pk, null proof with any non-zero length)
        for bad_len in [1usize, PROOF_LEN - 1, PROOF_LEN, PROOF_LEN + 1, usize::MAX] {
            assert_eq!(
                proved::vrf::verify_raw(pk.as_ptr(), PUBLIC_KEY_LEN, slot, ptr::null(), bad_len),
                RawVerifyResult::ProofNull
            );
        }

        // 5: ProofLen (valid pk, including null with len == 0 and non-null with wrong lengths)
        assert_eq!(
            proved::vrf::verify_raw(pk.as_ptr(), PUBLIC_KEY_LEN, slot, ptr::null(), 0),
            RawVerifyResult::ProofLen
        );
        for bad_len in [0usize, 1, PUBLIC_KEY_LEN, PROOF_LEN - 1, PROOF_LEN + 1] {
            assert_eq!(
                proved::vrf::verify_raw(pk.as_ptr(), PUBLIC_KEY_LEN, slot, proof.as_ptr(), bad_len),
                RawVerifyResult::ProofLen
            );
        }
    }
}

#[test]
fn slot_64bit_high_bits_and_extremes_rejected() {
    let pk = KEY.public_key();
    let pk_bytes = pk.to_bytes();
    let proof_bytes = VALID_PROOF.to_bytes();
    let base_slot = u64::from(SLOT);

    // Every single bit flip in the 64-bit slot (including high 32 bits that share the Merkle path).
    for bit in 0..64u32 {
        let mutated_slot = base_slot ^ (1u64 << bit);
        assert_eq!(
            proved::vrf::verify(&pk, mutated_slot, &VALID_PROOF),
            Err(Error::VrfVerificationFailed { slot: mutated_slot })
        );
        assert!(!proved::vrf::verify_bytes(
            &pk_bytes,
            mutated_slot,
            &proof_bytes
        ));
        assert!(!reference_verify(&pk_bytes, mutated_slot, &proof_bytes));
    }

    for bad_slot in [
        base_slot + (1u64 << 32),
        base_slot | (0xffff_ffffu64 << 32),
        u64::MAX,
        u64::from(u32::MAX),
        0,
    ] {
        assert!(!proved::vrf::verify_bytes(&pk_bytes, bad_slot, &proof_bytes));
        assert!(!reference_verify(&pk_bytes, bad_slot, &proof_bytes));
    }

    // Also test a valid proof at slot u32::MAX with high bits mutated.
    let high_key = SecretKey::from_seed(&[0xab; 32], u32::MAX - 2..=u32::MAX).unwrap();
    let high_pk = high_key.public_key().to_bytes();
    let high_proof = high_key.prove(u32::MAX).unwrap().to_bytes();
    assert!(proved::vrf::verify_bytes(
        &high_pk,
        u64::from(u32::MAX),
        &high_proof
    ));
    assert!(!proved::vrf::verify_bytes(&high_pk, u64::MAX, &high_proof));
    assert!(!proved::vrf::verify_bytes(
        &high_pk,
        u64::from(u32::MAX) + (1u64 << 32),
        &high_proof
    ));
}

#[test]
fn unaligned_buffers_match_reference() {
    let pk_bytes = KEY.public_key().to_bytes();
    let proof_bytes = VALID_PROOF.to_bytes();
    let slot = u64::from(SLOT);

    let mut pk_buf = [0xa5u8; PUBLIC_KEY_LEN + 16];
    let mut proof_buf = vec![0x3cu8; PROOF_LEN + 16];

    for offset in 0..16 {
        pk_buf[offset..offset + PUBLIC_KEY_LEN].copy_from_slice(&pk_bytes);
        proof_buf[offset..offset + PROOF_LEN].copy_from_slice(&proof_bytes);

        let pk: &[u8; PUBLIC_KEY_LEN] = (&pk_buf[offset..offset + PUBLIC_KEY_LEN])
            .try_into()
            .unwrap();
        let proof: &[u8; PROOF_LEN] = (&proof_buf[offset..offset + PROOF_LEN])
            .try_into()
            .unwrap();

        assert!(proved::vrf::verify_bytes(pk, slot, proof));
        assert!(reference_verify(pk, slot, proof));

        let mut bad_proof = *proof;
        bad_proof[offset * 80] ^= 1;
        assert!(!proved::vrf::verify_bytes(pk, slot, &bad_proof));
        assert!(!reference_verify(pk, slot, &bad_proof));
    }
}

#[test]
fn aliased_input_buffers_match_reference() {
    let proof_bytes = VALID_PROOF.to_bytes();
    let slot = u64::from(SLOT);

    // `pk` aliased to sub-slices inside `proof`, including `pk == &proof[..40]` and odd offsets.
    for pk_off in [0usize, 1, 7, 40, 640, PROOF_LEN - PUBLIC_KEY_LEN] {
        let pk_alias: &[u8; PUBLIC_KEY_LEN] = (&proof_bytes[pk_off..pk_off + PUBLIC_KEY_LEN])
            .try_into()
            .unwrap();
        assert_eq!(
            proved::vrf::verify_bytes(pk_alias, slot, &proof_bytes),
            reference_verify(pk_alias, slot, &proof_bytes)
        );
    }

    // Construct a synthetic buffer where `proof` is placed at an odd offset and `pk` aliases it.
    let mut odd_buf = vec![0u8; PROOF_LEN + 1];
    odd_buf[1..].copy_from_slice(&proof_bytes);
    let odd_proof: &[u8; PROOF_LEN] = (&odd_buf[1..]).try_into().unwrap();
    let odd_pk: &[u8; PUBLIC_KEY_LEN] = (&odd_buf[1..=PUBLIC_KEY_LEN]).try_into().unwrap();
    assert_eq!(
        proved::vrf::verify_bytes(odd_pk, slot, odd_proof),
        reference_verify(odd_pk, slot, odd_proof)
    );
}

#[test]
fn single_bit_flips_across_all_regions_rejected() {
    let pk_bytes = KEY.public_key().to_bytes();
    let proof_bytes = VALID_PROOF.to_bytes();
    let slot = u64::from(SLOT);

    for bit in 0..(PUBLIC_KEY_LEN * 8) {
        let mut pk = pk_bytes;
        pk[bit / 8] ^= 1 << (bit % 8);
        assert_eq!(
            proved::vrf::verify(&PublicKey::from(pk), slot, &VALID_PROOF),
            Err(Error::VrfVerificationFailed { slot })
        );
        assert!(!reference_verify(&pk, slot, &proof_bytes));
    }

    // Every bit of the 40-byte VRF output (secret), then a sample across all 32 siblings.
    for bit in 0..(OUTPUT_LEN * 8) {
        let mut mutated = proof_bytes;
        mutated[bit / 8] ^= 1 << (bit % 8);
        assert!(!proved::vrf::verify_bytes(&pk_bytes, slot, &mutated));
        assert!(!reference_verify(&pk_bytes, slot, &mutated));
    }
    for byte_idx in (OUTPUT_LEN..PROOF_LEN).step_by(3) {
        for bit_in_byte in [0usize, 7] {
            let mut mutated = proof_bytes;
            mutated[byte_idx] ^= 1 << bit_in_byte;
            let got = proved::vrf::verify_bytes(&pk_bytes, slot, &mutated);
            let want = reference_verify(&pk_bytes, slot, &mutated);
            assert_eq!(got, want, "mismatch at byte {byte_idx} bit {bit_in_byte}");
            assert!(!got, "mutated proof accepted at byte {byte_idx}");
        }
    }
}

#[test]
fn concurrent_verification_stress_32_threads() {
    let keys: Vec<SecretKey> = (0u8..4)
        .map(|i| {
            let start = u32::from(i) * 100;
            SecretKey::from_seed(&[i.wrapping_add(11); 32], start..=start + 15).unwrap()
        })
        .collect();
    let slots: Vec<u32> = (0u32..4).map(|i| i * 100 + 7).collect();
    let proofs: Vec<Proof> = keys
        .iter()
        .zip(&slots)
        .map(|(k, &s)| k.prove(s).unwrap())
        .collect();
    let pks: Vec<PublicKey> = keys.iter().map(SecretKey::public_key).collect();

    std::thread::scope(|scope| {
        for tid in 0..32usize {
            let pks = &pks;
            let slots = &slots;
            let proofs = &proofs;
            scope.spawn(move || {
                for iter in 0..128usize {
                    let idx = (tid + iter) % pks.len();
                    let slot = u64::from(slots[idx]);
                    assert_eq!(
                        proved::vrf::verify(&pks[idx], slot, &proofs[idx]),
                        Ok(proofs[idx].output())
                    );

                    let bad_slot = slot ^ (1u64 << ((tid + iter) % 64));
                    assert_eq!(
                        proved::vrf::verify(&pks[idx], bad_slot, &proofs[idx]),
                        Err(Error::VrfVerificationFailed { slot: bad_slot })
                    );
                }
            });
        }
    });
}

fn pseudo_random_proof(seed: u64) -> [u8; PROOF_LEN] {
    let mut proof = [0u8; PROOF_LEN];
    let mut x = seed ^ 0x9e37_79b9_7f4a_7c15;
    for chunk in proof.chunks_mut(8) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let bytes = x.to_le_bytes();
        chunk.copy_from_slice(&bytes[..chunk.len()]);
    }
    proof
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn differential_mutation_matches_reference(
        target in 0u8..4,
        byte_pos in 0usize..PROOF_LEN,
        mask in 1u8..=255u8,
        slot_xor in any::<u64>(),
        extra_flip in proptest::option::of((0usize..PROOF_LEN, 1u8..=255u8)),
    ) {
        let mut pk = KEY.public_key().to_bytes();
        let mut slot = u64::from(SLOT);
        let mut proof = VALID_PROOF.to_bytes();

        match target {
            0 => pk[byte_pos % PUBLIC_KEY_LEN] ^= mask,
            1 => slot ^= slot_xor,
            2 => proof[byte_pos] ^= mask,
            _ => {}
        }
        if let Some((pos, m)) = extra_flip {
            proof[pos] ^= m;
        }

        let got = proved::vrf::verify_bytes(&pk, slot, &proof);
        let want = reference_verify(&pk, slot, &proof);
        prop_assert_eq!(got, want);

        let via_api = proved::vrf::verify(&PublicKey::from(pk), slot, &Proof::from(proof));
        let ref_api = PublicKey::from(pk).verify(slot, &Proof::from(proof));
        prop_assert_eq!(via_api, ref_api);
    }

    #[test]
    fn differential_random_inputs_match_reference(
        pk in any::<[u8; PUBLIC_KEY_LEN]>(),
        slot in any::<u64>(),
        seed in any::<u64>(),
    ) {
        let proof = pseudo_random_proof(seed);
        let got = proved::vrf::verify_bytes(&pk, slot, &proof);
        let want = reference_verify(&pk, slot, &proof);
        prop_assert_eq!(got, want);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn fresh_proofs_at_random_slots_verify(
        slot in any::<u32>(),
        seed in any::<[u8; 32]>(),
    ) {
        let first = slot.saturating_sub(2);
        let last = slot.saturating_add(2);
        let key = SecretKey::from_seed(&seed, first..=last).unwrap();
        let proof = key.prove(slot).unwrap();
        let pk = key.public_key();
        let slot64 = u64::from(slot);

        prop_assert_eq!(proved::vrf::verify(&pk, slot64, &proof), Ok(proof.output()));
        prop_assert!(proved::vrf::verify_bytes(&pk.to_bytes(), slot64, &proof.to_bytes()));
        prop_assert!(reference_verify(&pk.to_bytes(), slot64, &proof.to_bytes()));
        prop_assert!(!proved::vrf::verify_bytes(
            &pk.to_bytes(),
            slot64 | (1u64 << 32),
            &proof.to_bytes()
        ));
    }
}
