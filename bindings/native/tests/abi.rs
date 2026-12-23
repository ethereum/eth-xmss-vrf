use lean_xmss_native::*;
use std::ptr;

const OK: i32 = 0;
const ERROR: i32 = 1;
const INVALID_SIGNATURE: i32 = 3;

unsafe fn take(buffer: LxmssBuffer) -> Vec<u8> {
    unsafe {
        let bytes = std::slice::from_raw_parts(buffer.data, buffer.len).to_vec();
        lxmss_buffer_free(buffer.data, buffer.len);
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
fn native_abi_signs_and_verifies() {
    unsafe {
        assert_eq!(lxmss_protocol_version(), lean_xmss::PROTOCOL_VERSION);
        lxmss_abi_1();
        let message = [42u8; 40];
        let other = [43u8; 40];

        // A key pruned at 3 has leaf indices 0..=7. b = 33 fails.
        let mut key = ptr::null_mut();
        assert_eq!(
            lxmss_secret_key_from_bytes([7; 32].as_ptr(), 31, &mut key),
            ERROR
        );
        assert_eq!(
            lxmss_secret_key_from_seed_pruned([7; 32].as_ptr(), 32, 33, &mut key),
            ERROR
        );
        assert!(key.is_null());
        assert_eq!(
            lxmss_secret_key_from_seed_pruned([7; 32].as_ptr(), 32, 3, &mut key),
            OK
        );

        let (mut first, mut last) = (0, 0);
        assert_eq!(lxmss_secret_key_leaf_indices(key, &mut first, &mut last), OK);
        assert_eq!((first, last), (0, 7));

        let mut buffer = LxmssBuffer::default();
        assert_eq!(lxmss_secret_key_to_bytes(key, &mut buffer), OK);
        assert_eq!(take(buffer), [7; 32]);

        let mut buffer = LxmssBuffer::default();
        assert_eq!(lxmss_secret_key_public_key(key, &mut buffer), OK);
        let pk = take(buffer);
        assert_eq!(pk.len(), 40);

        // It signs at no leaf from 8 on.
        let mut buffer = LxmssBuffer::default();
        for outside in [8, u32::MAX] {
            assert_eq!(
                lxmss_secret_key_sign(key, message.as_ptr(), message.len(), outside, &mut buffer),
                ERROR
            );
        }

        assert_eq!(
            lxmss_secret_key_sign(key, message.as_ptr(), message.len(), 5, &mut buffer),
            OK
        );
        let sig = take(buffer);
        assert_eq!(sig.len(), lean_xmss::SIGNATURE_LEN);

        // The signature verifies at its leaf index only, which its first bytes hold.
        let mut moved = sig.clone();
        moved[..4].copy_from_slice(&6u32.to_be_bytes());
        for (signed, signature, expected) in [
            (&message, &sig, OK),
            (&other, &sig, INVALID_SIGNATURE),
            (&message, &moved, INVALID_SIGNATURE),
        ] {
            assert_eq!(
                lxmss_verify(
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

        let mut error = LxmssBuffer::default();
        assert_eq!(lxmss_last_error(&mut error), OK);
        assert!(!take(error).is_empty());

        // The key loads from its seed and its tree cache, and signs the same.
        let mut buffer = LxmssBuffer::default();
        assert_eq!(lxmss_secret_key_cache_to_bytes(key, &mut buffer), OK);
        let cache = take(buffer);
        let mut loaded = ptr::null_mut();
        assert_eq!(
            lxmss_secret_key_from_cache_bytes(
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
        let mut buffer = LxmssBuffer::default();
        assert_eq!(
            lxmss_secret_key_sign(loaded, message.as_ptr(), message.len(), 5, &mut buffer),
            OK
        );
        assert_eq!(take(buffer), sig);
        lxmss_secret_key_destroy(loaded);

        let mut rejected = ptr::null_mut();
        assert_eq!(
            lxmss_secret_key_from_cache_bytes(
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

        lxmss_secret_key_destroy(key);
    }
}

#[test]
fn native_abi_verifies_known_answer_and_rejects_bad_arguments() {
    let (pk, msg, sig) = known_answer();
    unsafe {
        assert_eq!(
            lxmss_verify(pk.as_ptr(), pk.len(), msg.as_ptr(), msg.len(), sig.as_ptr(), sig.len()),
            OK
        );

        // Null pointers with non-zero length and wrong lengths are rejected safely without dereferencing.
        assert_eq!(lxmss_verify(ptr::null(), 40, msg.as_ptr(), 40, sig.as_ptr(), 2264), ERROR);
        assert_eq!(lxmss_verify(pk.as_ptr(), 39, msg.as_ptr(), 40, sig.as_ptr(), 2264), ERROR);
        assert_eq!(lxmss_verify(pk.as_ptr(), 40, ptr::null(), 40, sig.as_ptr(), 2264), ERROR);
        assert_eq!(lxmss_verify(pk.as_ptr(), 40, msg.as_ptr(), 39, sig.as_ptr(), 2264), ERROR);
        assert_eq!(lxmss_verify(pk.as_ptr(), 40, msg.as_ptr(), 40, ptr::null(), 2264), ERROR);
        assert_eq!(lxmss_verify(pk.as_ptr(), 40, msg.as_ptr(), 40, sig.as_ptr(), 2263), ERROR);
        assert_eq!(lxmss_verify(ptr::null(), 0, ptr::null(), 0, ptr::null(), 0), ERROR);

        // Null handles & output pointers are rejected cleanly.
        assert_eq!(lxmss_secret_key_generate(ptr::null_mut()), ERROR);
        assert_eq!(lxmss_secret_key_to_bytes(ptr::null_mut(), ptr::null_mut()), ERROR);
        assert_eq!(lxmss_secret_key_leaf_indices(ptr::null_mut(), ptr::null_mut(), ptr::null_mut()), ERROR);
        lxmss_secret_key_destroy(ptr::null_mut());
        lxmss_buffer_free(ptr::null_mut(), 0);
    }
}

#[test]
fn copied_c_headers_stay_in_sync() {
    let bindings_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let canonical = std::fs::read(bindings_dir.join("native/include/lean_xmss_native.h")).unwrap();
    for rel in [
        "go/internal/native/include/lean_xmss_native.h",
        "nim/include/lean_xmss_native.h",
        "zig/include/lean_xmss_native.h",
    ] {
        let copy = std::fs::read(bindings_dir.join(rel))
            .unwrap_or_else(|e| panic!("failed to read {rel}: {e}"));
        assert_eq!(copy, canonical, "{rel} drifted from native/include/lean_xmss_native.h");
    }
}
