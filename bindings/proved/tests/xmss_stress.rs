//! Differential, alignment, concurrency and proptest checks of leanXMSS verification: the proved
//! assembly on Linux (the Rust verifier elsewhere) against `lean_xmss`'s pure Rust verifier.

use std::sync::LazyLock;

use eth_xmss_vrf::Error;
use eth_xmss_vrf::xmss::{
    MESSAGE_LEN, Message, PUBLIC_KEY_LEN, PublicKey, SEED_LEN, SIGNATURE_LEN, SecretKey, Signature,
};
use proptest::prelude::*;
use proved::xmss::RawVerifyResult;

const LEAF: u32 = 1;
const KNOWN_LEAF_INDEX: u32 = 0xA5C3_7E19;

static KEY: LazyLock<SecretKey> =
    LazyLock::new(|| SecretKey::from_seed(&[0x5a; 32], 2).unwrap());
static MESSAGE: [u8; MESSAGE_LEN] = [0x3c; MESSAGE_LEN];
static VALID_SIG: LazyLock<Signature> = LazyLock::new(|| KEY.sign(&MESSAGE, LEAF).unwrap());

fn unhex(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0);
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

struct ReferenceCase {
    name: String,
    accept: bool,
    fields: [Vec<u8>; 3],
}

fn reference_cases() -> Vec<ReferenceCase> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/lean_xmss/reference.hex");
    let text = std::fs::read_to_string(path).unwrap();
    let mut cases: Vec<ReferenceCase> = Vec::new();
    for line in text.lines().filter(|l| !l.starts_with('#')) {
        let tokens: Vec<&str> = line.split(' ').collect();
        let fields = match tokens[2].strip_prefix('@') {
            None => [unhex(tokens[2]), unhex(tokens[3]), unhex(tokens[4])],
            Some(base) => {
                let mut fields = cases
                    .iter()
                    .find(|c| c.name == base)
                    .unwrap()
                    .fields
                    .clone();
                for (field, patch) in fields.iter_mut().zip(&tokens[3..]) {
                    if *patch == "-" {
                        continue;
                    }
                    for run in patch.split(',') {
                        let (offset, hex) = run.split_once(':').unwrap();
                        let offset = usize::from_str_radix(offset, 16).unwrap();
                        field[offset..offset + hex.len() / 2].copy_from_slice(&unhex(hex));
                    }
                }
                fields
            }
        };
        cases.push(ReferenceCase {
            name: tokens[0].into(),
            accept: tokens[1] == "accept",
            fields,
        });
    }
    cases
}

fn reference_verify(
    pk: &[u8; PUBLIC_KEY_LEN],
    msg: &[u8; MESSAGE_LEN],
    sig: &[u8; SIGNATURE_LEN],
) -> bool {
    let pk = PublicKey::from(*pk);
    let sig = Signature::from(*sig);
    pk.verify(msg, &sig).is_ok()
}

#[test]
fn linux_uses_proved_xmss_assembly() {
    const {
        assert!(
            proved::USING_PROVED_ASM
                == cfg!(all(
                    target_os = "linux",
                    any(target_arch = "x86_64", target_arch = "aarch64"),
                    target_endian = "little",
                    target_pointer_width = "64"
                )),
            "USING_PROVED_ASM must be true iff target is little-endian 64-bit Linux x86_64/aarch64"
        );
    }
}

#[test]
fn known_answer_vectors_and_rejects() {
    let xmss_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/lean_xmss/");
    let message: Message = std::array::from_fn(|i| u8::try_from((7 * i + 3) % 256).unwrap());

    let ka_text = std::fs::read_to_string(format!("{xmss_dir}known_answer.hex")).unwrap();
    let mut parts = ka_text.split_whitespace().map(unhex);
    let pk_bytes: [u8; PUBLIC_KEY_LEN] = parts.next().unwrap().try_into().unwrap();
    let sig_bytes: [u8; SIGNATURE_LEN] = parts.next().unwrap().try_into().unwrap();
    let pk = PublicKey::from(pk_bytes);
    let sig = Signature::from(sig_bytes);
    assert_eq!(sig.leaf_index(), KNOWN_LEAF_INDEX);

    assert!(proved::xmss::verify_bytes(&pk_bytes, &message, &sig_bytes));
    assert_eq!(proved::xmss::verify(&pk, &message, &sig), Ok(()));
    assert_eq!(pk.verify(&message, &sig), Ok(()));
    assert_eq!(
        unsafe {
            proved::xmss::verify_raw(
                pk_bytes.as_ptr(),
                pk_bytes.len(),
                message.as_ptr(),
                message.len(),
                sig_bytes.as_ptr(),
                sig_bytes.len(),
            )
        },
        RawVerifyResult::Valid
    );

    let mut moved_bytes = sig_bytes;
    moved_bytes[..4].copy_from_slice(&(KNOWN_LEAF_INDEX + 1).to_be_bytes());
    let moved_sig = Signature::from(moved_bytes);
    let expected_moved = Err(Error::VerificationFailed {
        leaf_index: KNOWN_LEAF_INDEX + 1,
    });
    assert!(!proved::xmss::verify_bytes(&pk_bytes, &message, &moved_bytes));
    assert_eq!(proved::xmss::verify(&pk, &message, &moved_sig), expected_moved);
    assert_eq!(pk.verify(&message, &moved_sig), expected_moved);

    let rejects_text =
        std::fs::read_to_string(format!("{xmss_dir}known_answer_rejects.hex")).unwrap();
    let reject_lines: Vec<&str> = rejects_text.lines().collect();
    assert_eq!(reject_lines.len(), 11);
    for line in reject_lines {
        let (name, rest) = line.split_once(' ').unwrap();
        let data = unhex(&rest.replace(' ', ""));
        let rpk: &[u8; PUBLIC_KEY_LEN] = data[..PUBLIC_KEY_LEN].try_into().unwrap();
        let rmsg: &Message = data[PUBLIC_KEY_LEN..PUBLIC_KEY_LEN + MESSAGE_LEN]
            .try_into()
            .unwrap();
        let rsig: &[u8; SIGNATURE_LEN] = data[PUBLIC_KEY_LEN + MESSAGE_LEN..].try_into().unwrap();
        let pub_key = PublicKey::from(*rpk);
        let signature = Signature::from(*rsig);
        let expected_err = Err(Error::VerificationFailed {
            leaf_index: signature.leaf_index(),
        });

        assert!(!proved::xmss::verify_bytes(rpk, rmsg, rsig), "{name}");
        assert_eq!(proved::xmss::verify(&pub_key, rmsg, &signature), expected_err, "{name}");
        assert_eq!(pub_key.verify(rmsg, &signature), expected_err, "{name}");
        assert_eq!(
            unsafe {
                proved::xmss::verify_raw(
                    rpk.as_ptr(),
                    rpk.len(),
                    rmsg.as_ptr(),
                    rmsg.len(),
                    rsig.as_ptr(),
                    rsig.len(),
                )
            },
            RawVerifyResult::InvalidSignature,
            "{name}"
        );
    }
}

#[test]
fn reference_vectors_match_proved_verifier() {
    let cases = reference_cases();
    assert_eq!(
        (cases.len(), cases.iter().filter(|c| c.accept).count()),
        (33, 6)
    );

    for c in &cases {
        let pk_arr: &[u8; PUBLIC_KEY_LEN] = c.fields[0].as_slice().try_into().unwrap();
        let msg_arr: &Message = c.fields[1].as_slice().try_into().unwrap();
        let sig_arr: &[u8; SIGNATURE_LEN] = c.fields[2].as_slice().try_into().unwrap();
        let pk = PublicKey::from(*pk_arr);
        let sig = Signature::from(*sig_arr);

        let expected = if c.accept {
            Ok(())
        } else {
            Err(Error::VerificationFailed {
                leaf_index: sig.leaf_index(),
            })
        };
        let expected_raw = if c.accept {
            RawVerifyResult::Valid
        } else {
            RawVerifyResult::InvalidSignature
        };

        assert_eq!(
            proved::xmss::verify_bytes(pk_arr, msg_arr, sig_arr),
            c.accept,
            "{}",
            c.name
        );
        assert_eq!(proved::xmss::verify(&pk, msg_arr, &sig), expected, "{}", c.name);
        assert_eq!(pk.verify(msg_arr, &sig), expected, "{}", c.name);
        assert_eq!(
            unsafe {
                proved::xmss::verify_raw(
                    pk_arr.as_ptr(),
                    pk_arr.len(),
                    msg_arr.as_ptr(),
                    msg_arr.len(),
                    sig_arr.as_ptr(),
                    sig_arr.len(),
                )
            },
            expected_raw,
            "{}",
            c.name
        );
    }

    let sk = SecretKey::from_seed(&[9; SEED_LEN], 10).unwrap();
    for name in ["python_key0_0", "python_key0_1"] {
        let c = cases.iter().find(|c| c.name == name).unwrap();
        let expected_pk = PublicKey::from_bytes(&c.fields[0]).unwrap();
        let msg: Message = c.fields[1].as_slice().try_into().unwrap();
        let expected_sig = Signature::from_bytes(&c.fields[2]).unwrap();
        assert_eq!(sk.public_key(), expected_pk, "{name}");
        let sig = sk.sign(&msg, expected_sig.leaf_index()).unwrap();
        assert_eq!(sig, expected_sig, "{name}");
        assert_eq!(proved::xmss::verify(&expected_pk, &msg, &sig), Ok(()), "{name}");
    }
}

#[test]
fn spec_vectors_match_proved_verifier() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/lean_xmss/spec.hex");
    let lines: Vec<Vec<u8>> = std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(unhex)
        .collect();
    assert_eq!(lines.len(), 5);

    let seed: [u8; SEED_LEN] = std::array::from_fn(|i| 0x80u8 + u8::try_from(i).unwrap());
    for b in 0..3u32 {
        let sk = SecretKey::from_seed(&seed, b).unwrap();
        assert_eq!(
            sk.public_key().to_bytes()[..],
            lines[usize::try_from(b).unwrap()][..],
            "b = {b}"
        );
    }

    let sk2 = SecretKey::from_seed(&seed, 2).unwrap();
    let pk2 = sk2.public_key();
    let pk2_bytes = pk2.to_bytes();
    let message: Message = lines[3].as_slice().try_into().unwrap();
    let expected_sig_bytes: [u8; SIGNATURE_LEN] = lines[4].as_slice().try_into().unwrap();
    let signature = sk2.sign(&message, 3).unwrap();
    assert_eq!(signature.to_bytes(), expected_sig_bytes);

    assert!(proved::xmss::verify_bytes(&pk2_bytes, &message, &expected_sig_bytes));
    assert_eq!(proved::xmss::verify(&pk2, &message, &signature), Ok(()));
    assert_eq!(pk2.verify(&message, &signature), Ok(()));
    assert_eq!(
        unsafe {
            proved::xmss::verify_raw(
                pk2_bytes.as_ptr(),
                pk2_bytes.len(),
                message.as_ptr(),
                message.len(),
                expected_sig_bytes.as_ptr(),
                expected_sig_bytes.len(),
            )
        },
        RawVerifyResult::Valid
    );

    // Tampered leaf index, message, public key, and signature regions must all be rejected.
    let mut bad_leaf = expected_sig_bytes;
    bad_leaf[3] ^= 1;
    assert!(!proved::xmss::verify_bytes(&pk2_bytes, &message, &bad_leaf));
    assert!(!reference_verify(&pk2_bytes, &message, &bad_leaf));

    let mut bad_msg = message;
    bad_msg[0] ^= 1;
    assert!(!proved::xmss::verify_bytes(&pk2_bytes, &bad_msg, &expected_sig_bytes));
    assert!(!reference_verify(&pk2_bytes, &bad_msg, &expected_sig_bytes));

    for at in [0usize, PUBLIC_KEY_LEN / 2, PUBLIC_KEY_LEN - 1] {
        let mut bad_pk = pk2_bytes;
        bad_pk[at] ^= 1;
        assert!(!proved::xmss::verify_bytes(&bad_pk, &message, &expected_sig_bytes));
        assert!(!reference_verify(&bad_pk, &message, &expected_sig_bytes));
    }
    for at in [4usize, 24, 1623, 1624, SIGNATURE_LEN - 1] {
        let mut bad_sig = expected_sig_bytes;
        bad_sig[at] ^= 1;
        assert!(!proved::xmss::verify_bytes(&pk2_bytes, &message, &bad_sig));
        assert!(!reference_verify(&pk2_bytes, &message, &bad_sig));
    }

    // `b = 11` pinned spec public key (2 cached level-10 nodes).
    let sk11 = SecretKey::from_seed(&seed, 11).unwrap();
    let pinned_b11 =
        "3c5d7a8eb0e41f036aed1ec76e185e723f21e830e9e506e18562281c6583b70c4f58673ca9ad16a4";
    assert_eq!(sk11.public_key().to_bytes()[..], unhex(pinned_b11)[..]);
    for leaf in [0u32, 1023, 2047] {
        let sig11 = sk11.sign(&message, leaf).unwrap();
        assert_eq!(proved::xmss::verify(&sk11.public_key(), &message, &sig11), Ok(()));
    }
}

#[test]
fn unaligned_buffers_match_reference() {
    let pk_bytes = KEY.public_key().to_bytes();
    let sig_bytes = VALID_SIG.to_bytes();

    let mut pk_buf = [0xa5u8; PUBLIC_KEY_LEN + 16];
    let mut msg_buf = [0x5au8; MESSAGE_LEN + 16];
    let mut sig_buf = vec![0x3cu8; SIGNATURE_LEN + 16];

    for offset in 0..16 {
        pk_buf[offset..offset + PUBLIC_KEY_LEN].copy_from_slice(&pk_bytes);
        msg_buf[offset..offset + MESSAGE_LEN].copy_from_slice(&MESSAGE);
        sig_buf[offset..offset + SIGNATURE_LEN].copy_from_slice(&sig_bytes);

        let pk: &[u8; PUBLIC_KEY_LEN] = (&pk_buf[offset..offset + PUBLIC_KEY_LEN])
            .try_into()
            .unwrap();
        let msg: &[u8; MESSAGE_LEN] = (&msg_buf[offset..offset + MESSAGE_LEN])
            .try_into()
            .unwrap();
        let sig: &[u8; SIGNATURE_LEN] = (&sig_buf[offset..offset + SIGNATURE_LEN])
            .try_into()
            .unwrap();

        assert!(proved::xmss::verify_bytes(pk, msg, sig));

        let mut bad_sig = *sig;
        bad_sig[offset * 130] ^= 1;
        assert!(!proved::xmss::verify_bytes(pk, msg, &bad_sig));
    }
}

#[test]
fn aliased_input_buffers_match_reference() {
    let pk_bytes = KEY.public_key().to_bytes();
    // A valid signature over `msg == pk`, passed with both pointing to the same address.
    let self_sig = KEY.sign(&pk_bytes, LEAF + 1).unwrap().to_bytes();
    assert!(proved::xmss::verify_bytes(&pk_bytes, &pk_bytes, &self_sig));
    assert!(reference_verify(&pk_bytes, &pk_bytes, &self_sig));

    let mut bad_self_sig = self_sig;
    bad_self_sig[0] ^= 0x80;
    assert!(!proved::xmss::verify_bytes(
        &pk_bytes,
        &pk_bytes,
        &bad_self_sig
    ));
    assert!(!reference_verify(&pk_bytes, &pk_bytes, &bad_self_sig));

    // `pk` and `msg` aliased to sub-slices inside `sig`.
    for (pk_off, msg_off) in [(0usize, 0usize), (16, 48), (1000, 2200)] {
        let pk_alias: &[u8; PUBLIC_KEY_LEN] = (&self_sig[pk_off..pk_off + PUBLIC_KEY_LEN])
            .try_into()
            .unwrap();
        let msg_alias: &[u8; MESSAGE_LEN] = (&self_sig[msg_off..msg_off + MESSAGE_LEN])
            .try_into()
            .unwrap();
        assert_eq!(
            proved::xmss::verify_bytes(pk_alias, msg_alias, &self_sig),
            reference_verify(pk_alias, msg_alias, &self_sig)
        );
    }
}

#[test]
fn single_bit_flips_across_all_regions_rejected() {
    let pk_bytes = KEY.public_key().to_bytes();
    let sig_bytes = VALID_SIG.to_bytes();

    for bit in 0..(MESSAGE_LEN * 8) {
        let mut msg = MESSAGE;
        msg[bit / 8] ^= 1 << (bit % 8);
        assert_eq!(
            proved::xmss::verify(&KEY.public_key(), &msg, &VALID_SIG),
            Err(Error::VerificationFailed { leaf_index: LEAF })
        );
        assert!(!reference_verify(&pk_bytes, &msg, &sig_bytes));
    }
    for bit in 0..(PUBLIC_KEY_LEN * 8) {
        let mut pk = pk_bytes;
        pk[bit / 8] ^= 1 << (bit % 8);
        assert!(proved::xmss::verify(&PublicKey::from(pk), &MESSAGE, &VALID_SIG).is_err());
        assert!(!reference_verify(&pk, &MESSAGE, &sig_bytes));
    }

    // Every bit of the leaf index, then a sample across the rest of the signature.
    for bit in 0..32 {
        let mut mutated = sig_bytes;
        mutated[bit / 8] ^= 1 << (bit % 8);
        assert!(!proved::xmss::verify_bytes(&pk_bytes, &MESSAGE, &mutated));
        assert!(!reference_verify(&pk_bytes, &MESSAGE, &mutated));
    }
    for byte_idx in (4..SIGNATURE_LEN).step_by(5) {
        for bit_in_byte in [0usize, 7] {
            let mut mutated = sig_bytes;
            mutated[byte_idx] ^= 1 << bit_in_byte;
            let got = proved::xmss::verify_bytes(&pk_bytes, &MESSAGE, &mutated);
            let want = reference_verify(&pk_bytes, &MESSAGE, &mutated);
            assert_eq!(got, want, "mismatch at byte {byte_idx} bit {bit_in_byte}");
            assert!(!got, "mutated signature accepted at byte {byte_idx}");
        }
    }
}

#[test]
fn a_signature_moved_to_another_leaf_index_is_rejected() {
    let pk_bytes = KEY.public_key().to_bytes();
    for other in [0, 2, 3, 0xA5C3_7E19, LEAF.swap_bytes(), u32::MAX] {
        let mut sig = VALID_SIG.to_bytes();
        sig[..4].copy_from_slice(&other.to_be_bytes());
        assert_eq!(
            proved::xmss::verify_bytes(&pk_bytes, &MESSAGE, &sig),
            reference_verify(&pk_bytes, &MESSAGE, &sig)
        );
        assert!(!reference_verify(&pk_bytes, &MESSAGE, &sig));
    }
}

#[test]
fn concurrent_verification_stress_32_threads() {
    let keys: Vec<SecretKey> = (0u8..4)
        .map(|i| SecretKey::from_seed(&[i.wrapping_add(11); 32], 1).unwrap())
        .collect();
    let msgs: Vec<[u8; MESSAGE_LEN]> = (0u8..4)
        .map(|i| [i.wrapping_add(0x70); MESSAGE_LEN])
        .collect();
    let sigs: Vec<Signature> = keys
        .iter()
        .zip(&msgs)
        .map(|(k, m)| k.sign(m, LEAF).unwrap())
        .collect();
    let pks: Vec<PublicKey> = keys.iter().map(SecretKey::public_key).collect();

    std::thread::scope(|scope| {
        for tid in 0..32usize {
            let pks = &pks;
            let msgs = &msgs;
            let sigs = &sigs;
            scope.spawn(move || {
                for iter in 0..64usize {
                    let idx = (tid + iter) % pks.len();
                    assert_eq!(
                        proved::xmss::verify(&pks[idx], &msgs[idx], &sigs[idx]),
                        Ok(())
                    );

                    let mut bad_msg = msgs[idx];
                    bad_msg[(tid + iter) % MESSAGE_LEN] ^= 1 << ((tid + iter) % 8);
                    assert!(proved::xmss::verify(&pks[idx], &bad_msg, &sigs[idx]).is_err());
                }
            });
        }
    });
}

fn pseudo_random_signature(seed: u64) -> [u8; SIGNATURE_LEN] {
    let mut sig = [0u8; SIGNATURE_LEN];
    let mut x = seed ^ 0x9e37_79b9_7f4a_7c15;
    for chunk in sig.chunks_mut(8) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let bytes = x.to_le_bytes();
        chunk.copy_from_slice(&bytes[..chunk.len()]);
    }
    sig
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn differential_mutation_matches_reference(
        target in 0u8..4,
        byte_pos in 0usize..SIGNATURE_LEN,
        mask in 1u8..=255u8,
        extra_flip in proptest::option::of((0usize..SIGNATURE_LEN, 1u8..=255u8)),
    ) {
        let mut pk = KEY.public_key().to_bytes();
        let mut msg = MESSAGE;
        let mut sig = VALID_SIG.to_bytes();

        match target {
            0 => pk[byte_pos % PUBLIC_KEY_LEN] ^= mask,
            1 => msg[byte_pos % MESSAGE_LEN] ^= mask,
            2 => sig[byte_pos] ^= mask,
            _ => {}
        }
        if let Some((pos, m)) = extra_flip {
            sig[pos] ^= m;
        }

        let got = proved::xmss::verify_bytes(&pk, &msg, &sig);
        let want = reference_verify(&pk, &msg, &sig);
        prop_assert_eq!(got, want);

        let via_api = proved::xmss::verify(&PublicKey::from(pk), &msg, &Signature::from(sig)).is_ok();
        prop_assert_eq!(via_api, want);
    }

    #[test]
    fn differential_random_inputs_match_reference(
        pk in any::<[u8; PUBLIC_KEY_LEN]>(),
        msg in any::<[u8; MESSAGE_LEN]>(),
        seed in any::<u64>(),
    ) {
        let sig = pseudo_random_signature(seed);
        let got = proved::xmss::verify_bytes(&pk, &msg, &sig);
        let want = reference_verify(&pk, &msg, &sig);
        prop_assert_eq!(got, want);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn fresh_signatures_at_random_leaf_indices_verify(
        leaf in 0u32..8,
        seed in any::<[u8; 32]>(),
        msg in any::<[u8; MESSAGE_LEN]>(),
    ) {
        let key = SecretKey::from_seed(&seed, 3).unwrap();
        let sig = key.sign(&msg, leaf).unwrap().to_bytes();
        let pk = key.public_key().to_bytes();
        prop_assert_eq!(&sig[..4], &leaf.to_be_bytes()[..]);
        prop_assert!(proved::xmss::verify_bytes(&pk, &msg, &sig));
        prop_assert!(reference_verify(&pk, &msg, &sig));
    }
}
