use eth_xmss_vrf_native::*;
use std::ptr;

const OK: i32 = 0;
const ERROR: i32 = 1;
const INVALID: i32 = 3;

unsafe fn take(buffer: ExvBuffer) -> Vec<u8> {
    unsafe {
        let bytes = std::slice::from_raw_parts(buffer.data, buffer.len).to_vec();
        exv_buffer_free(buffer.data, buffer.len);
        bytes
    }
}

fn known_answer() -> (Vec<u8>, [u8; 40], Vec<u8>) {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/lean_xmss/known_answer.hex"
    );
    let text = std::fs::read_to_string(path).unwrap();
    let mut lines = text.split_whitespace().map(|hex| {
        (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect::<Vec<u8>>()
    });
    let (public_key, signature) = (lines.next().unwrap(), lines.next().unwrap());
    (
        public_key,
        std::array::from_fn(|i| (7 * i + 3) as u8),
        signature,
    )
}

#[test]
fn native_abi_xmss_signs_and_verifies() {
    unsafe {
        let message = [42u8; 40];
        let other = [43u8; 40];

        let mut key = ptr::null_mut();
        assert_eq!(
            exv_xmss_secret_key_from_seed([7; 32].as_ptr(), 31, 3, &mut key),
            ERROR
        );
        assert_eq!(
            exv_xmss_secret_key_from_seed([7; 32].as_ptr(), 32, 33, &mut key),
            ERROR
        );
        assert!(key.is_null());
        assert_eq!(
            exv_xmss_secret_key_from_seed([7; 32].as_ptr(), 32, 3, &mut key),
            OK
        );

        let (mut first, mut last) = (0, 0);
        assert_eq!(
            exv_xmss_secret_key_leaf_indices(key, &mut first, &mut last),
            OK
        );
        assert_eq!((first, last), (0, 7));

        let mut buffer = ExvBuffer::default();
        assert_eq!(exv_xmss_secret_key_to_bytes(key, &mut buffer), OK);
        assert_eq!(take(buffer), [7; 32]);

        let mut buffer = ExvBuffer::default();
        assert_eq!(exv_xmss_secret_key_public_key(key, &mut buffer), OK);
        let pk = take(buffer);
        assert_eq!(pk.len(), 40);

        let mut buffer = ExvBuffer::default();
        for outside in [8, u32::MAX] {
            assert_eq!(exv_xmss_secret_key_prepare_subtree(key, outside), ERROR);
            assert_eq!(
                exv_xmss_secret_key_sign(
                    key,
                    message.as_ptr(),
                    message.len(),
                    outside,
                    &mut buffer
                ),
                ERROR
            );
        }

        assert_eq!(exv_xmss_secret_key_prepare_subtree(key, 5), OK);
        assert_eq!(exv_xmss_secret_key_prepare_subtree(key, 5), OK);

        assert_eq!(
            exv_xmss_secret_key_sign(key, message.as_ptr(), message.len(), 5, &mut buffer),
            OK
        );
        let sig = take(buffer);
        assert_eq!(sig.len(), eth_xmss_vrf::xmss::SIGNATURE_LEN);

        let mut moved = sig.clone();
        moved[..4].copy_from_slice(&6u32.to_be_bytes());
        for (signed, signature, expected) in [
            (&message, &sig, OK),
            (&other, &sig, INVALID),
            (&message, &moved, INVALID),
        ] {
            assert_eq!(
                exv_xmss_verify(
                    pk.as_ptr(),
                    pk.len(),
                    signed.as_ptr(),
                    signed.len(),
                    signature.as_ptr(),
                    signature.len(),
                ),
                expected
            );
        }

        let mut error = ExvBuffer::default();
        assert_eq!(exv_last_error(&mut error), OK);
        assert!(!take(error).is_empty());

        let mut buffer = ExvBuffer::default();
        assert_eq!(exv_xmss_secret_key_cache_to_bytes(key, &mut buffer), OK);
        let cache = take(buffer);
        let mut loaded = ptr::null_mut();
        assert_eq!(
            exv_xmss_secret_key_from_cache_bytes(
                [7; 32].as_ptr(),
                32,
                pk.as_ptr(),
                pk.len(),
                cache.as_ptr(),
                cache.len(),
                &mut loaded,
            ),
            OK
        );
        let mut buffer = ExvBuffer::default();
        assert_eq!(
            exv_xmss_secret_key_sign(loaded, message.as_ptr(), message.len(), 5, &mut buffer),
            OK
        );
        assert_eq!(take(buffer), sig);
        exv_xmss_secret_key_destroy(loaded);

        let mut rejected = ptr::null_mut();
        assert_eq!(
            exv_xmss_secret_key_from_cache_bytes(
                [7; 32].as_ptr(),
                32,
                pk.as_ptr(),
                pk.len(),
                cache.as_ptr(),
                cache.len() - 1,
                &mut rejected,
            ),
            ERROR
        );
        assert!(rejected.is_null());

        exv_xmss_secret_key_destroy(key);
    }
}

#[test]
fn native_abi_vrf_proves_and_verifies() {
    let seed = [9u8; 32];
    let pinned_pk = "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca";
    unsafe {
        let mut key = ptr::null_mut();
        assert_eq!(
            exv_vrf_secret_key_from_seed(seed.as_ptr(), 32, 5, 4, &mut key),
            ERROR
        );
        assert!(key.is_null());
        assert_eq!(
            exv_vrf_secret_key_from_seed(seed.as_ptr(), 32, 100, 199, &mut key),
            OK
        );

        let (mut first, mut last) = (0, 0);
        assert_eq!(exv_vrf_secret_key_slots(key, &mut first, &mut last), OK);
        assert_eq!((first, last), (100, 199));

        let mut buf = ExvBuffer::default();
        assert_eq!(exv_vrf_secret_key_to_bytes(key, &mut buf), OK);
        assert_eq!(take(buf), seed);

        let mut buf = ExvBuffer::default();
        assert_eq!(exv_vrf_secret_key_public_key(key, &mut buf), OK);
        let pk = take(buf);
        let pk_hex: String = pk.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(pk_hex, pinned_pk);

        let mut buf = ExvBuffer::default();
        assert_eq!(exv_vrf_secret_key_prove(key, 99, &mut buf), ERROR);
        assert_eq!(exv_vrf_secret_key_prove(key, 200, &mut buf), ERROR);
        assert_eq!(exv_vrf_secret_key_prove(key, 150, &mut buf), OK);
        let proof = take(buf);
        assert_eq!(proof.len(), eth_xmss_vrf::vrf::PROOF_LEN);

        assert_eq!(
            exv_vrf_verify(pk.as_ptr(), pk.len(), 150, proof.as_ptr(), proof.len()),
            OK
        );
        assert_eq!(
            exv_vrf_verify(pk.as_ptr(), pk.len(), 151, proof.as_ptr(), proof.len()),
            INVALID
        );
        assert_eq!(
            exv_vrf_verify(
                pk.as_ptr(),
                pk.len(),
                150 + (1u64 << 32),
                proof.as_ptr(),
                proof.len()
            ),
            INVALID
        );
        assert_eq!(
            exv_vrf_verify(pk.as_ptr(), pk.len(), 150, proof.as_ptr(), proof.len() - 1),
            ERROR
        );
        assert_eq!(exv_vrf_verify(ptr::null(), 40, 150, proof.as_ptr(), proof.len()), ERROR);
        assert_eq!(exv_vrf_verify(pk.as_ptr(), 39, 150, proof.as_ptr(), proof.len()), ERROR);
        assert_eq!(exv_vrf_verify(pk.as_ptr(), 40, 150, ptr::null(), proof.len()), ERROR);
        assert_eq!(exv_vrf_verify(ptr::null(), 0, 150, ptr::null(), 0), ERROR);

        let mut buf = ExvBuffer::default();
        assert_eq!(exv_vrf_secret_key_cache_to_bytes(key, &mut buf), OK);
        let cache = take(buf);

        let mut loaded = ptr::null_mut();
        assert_eq!(
            exv_vrf_secret_key_from_cache_bytes(
                seed.as_ptr(),
                32,
                pk.as_ptr(),
                pk.len(),
                cache.as_ptr(),
                cache.len(),
                &mut loaded,
            ),
            OK
        );
        let mut buf = ExvBuffer::default();
        assert_eq!(exv_vrf_secret_key_prove(loaded, 150, &mut buf), OK);
        assert_eq!(take(buf), proof);
        exv_vrf_secret_key_destroy(loaded);
        exv_vrf_secret_key_destroy(key);
    }
}

#[test]
fn native_abi_verifies_known_answer_and_rejects_bad_arguments() {
    let (pk, msg, sig) = known_answer();
    unsafe {
        assert_eq!(
            exv_xmss_verify(
                pk.as_ptr(),
                pk.len(),
                msg.as_ptr(),
                msg.len(),
                sig.as_ptr(),
                sig.len()
            ),
            OK
        );

        assert_eq!(exv_xmss_verify(ptr::null(), 40, msg.as_ptr(), 40, sig.as_ptr(), 2264), ERROR);
        assert_eq!(exv_xmss_verify(pk.as_ptr(), 39, msg.as_ptr(), 40, sig.as_ptr(), 2264), ERROR);
        assert_eq!(exv_xmss_verify(pk.as_ptr(), 40, ptr::null(), 40, sig.as_ptr(), 2264), ERROR);
        assert_eq!(exv_xmss_verify(pk.as_ptr(), 40, msg.as_ptr(), 39, sig.as_ptr(), 2264), ERROR);
        assert_eq!(exv_xmss_verify(pk.as_ptr(), 40, msg.as_ptr(), 40, ptr::null(), 2264), ERROR);
        assert_eq!(exv_xmss_verify(pk.as_ptr(), 40, msg.as_ptr(), 40, sig.as_ptr(), 2263), ERROR);
        assert_eq!(exv_xmss_verify(ptr::null(), 0, ptr::null(), 0, ptr::null(), 0), ERROR);

        assert_eq!(exv_xmss_secret_key_to_bytes(ptr::null_mut(), ptr::null_mut()), ERROR);
        assert_eq!(exv_xmss_secret_key_leaf_indices(ptr::null_mut(), ptr::null_mut(), ptr::null_mut()), ERROR);
        assert_eq!(exv_xmss_secret_key_prepare_subtree(ptr::null(), 0), ERROR);
        assert_eq!(exv_vrf_secret_key_slots(ptr::null_mut(), ptr::null_mut(), ptr::null_mut()), ERROR);
        exv_xmss_secret_key_destroy(ptr::null_mut());
        exv_vrf_secret_key_destroy(ptr::null_mut());
        exv_buffer_free(ptr::null_mut(), 0);
    }
}

#[test]
fn native_abi_vrf_known_answers_and_rejects() {
    let unhex = |s: &str| -> Vec<u8> {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    };
    let vrf_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/lean_vrf/");
    let valid_text = std::fs::read_to_string(format!("{vrf_dir}known_answer.hex")).unwrap();
    let valid_lines: Vec<&str> = valid_text.lines().collect();
    assert_eq!(valid_lines.len(), 4);
    for line in valid_lines {
        let p: Vec<&str> = line.split_whitespace().collect();
        let (name, seed, first, last, slot, expected_pk, expected_proof) = (
            p[0],
            unhex(p[1]),
            p[2].parse::<u32>().unwrap(),
            p[3].parse::<u32>().unwrap(),
            p[4].parse::<u32>().unwrap(),
            unhex(p[5]),
            unhex(p[6]),
        );
        unsafe {
            let mut key = ptr::null_mut();
            assert_eq!(
                exv_vrf_secret_key_from_seed(seed.as_ptr(), seed.len(), first, last, &mut key),
                OK,
                "{name}"
            );
            let mut buf = ExvBuffer::default();
            assert_eq!(exv_vrf_secret_key_public_key(key, &mut buf), OK, "{name}");
            assert_eq!(take(buf), expected_pk, "{name}");

            let mut buf = ExvBuffer::default();
            assert_eq!(exv_vrf_secret_key_prove(key, slot, &mut buf), OK, "{name}");
            let proof = take(buf);
            assert_eq!(proof, expected_proof, "{name}");
            assert_eq!(
                exv_vrf_verify(expected_pk.as_ptr(), expected_pk.len(), slot.into(), proof.as_ptr(), proof.len()),
                OK,
                "{name}"
            );

            let mut buf = ExvBuffer::default();
            assert_eq!(exv_vrf_secret_key_cache_to_bytes(key, &mut buf), OK, "{name}");
            let cache = take(buf);
            let mut loaded = ptr::null_mut();
            assert_eq!(
                exv_vrf_secret_key_from_cache_bytes(
                    seed.as_ptr(),
                    seed.len(),
                    expected_pk.as_ptr(),
                    expected_pk.len(),
                    cache.as_ptr(),
                    cache.len(),
                    &mut loaded,
                ),
                OK,
                "{name}"
            );
            let mut buf = ExvBuffer::default();
            assert_eq!(exv_vrf_secret_key_prove(loaded, slot, &mut buf), OK, "{name}");
            assert_eq!(take(buf), expected_proof, "{name}");
            exv_vrf_secret_key_destroy(loaded);
            exv_vrf_secret_key_destroy(key);
        }
    }

    let reject_text = std::fs::read_to_string(format!("{vrf_dir}known_answer_rejects.hex")).unwrap();
    let reject_lines: Vec<&str> = reject_text.lines().collect();
    assert_eq!(reject_lines.len(), 11);
    for line in reject_lines {
        let p: Vec<&str> = line.split_whitespace().collect();
        let (name, pk, slot, proof) = (p[0], unhex(p[1]), p[2].parse::<u64>().unwrap(), unhex(p[3]));
        unsafe {
            assert_eq!(
                exv_vrf_verify(pk.as_ptr(), pk.len(), slot, proof.as_ptr(), proof.len()),
                INVALID,
                "reject vector verified: {name}"
            );
        }
    }
}

#[test]
fn copied_c_headers_stay_in_sync() {
    let bindings_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let canonical = std::fs::read(bindings_dir.join("native/include/eth_xmss_vrf_native.h")).unwrap();
    for rel in [
        "go/internal/native/include/eth_xmss_vrf_native.h",
        "nim/include/eth_xmss_vrf_native.h",
        "zig/include/eth_xmss_vrf_native.h",
    ] {
        let copy = std::fs::read(bindings_dir.join(rel))
            .unwrap_or_else(|e| panic!("failed to read {rel}: {e}"));
        assert_eq!(
            copy, canonical,
            "{rel} drifted from native/include/eth_xmss_vrf_native.h"
        );
    }
}
