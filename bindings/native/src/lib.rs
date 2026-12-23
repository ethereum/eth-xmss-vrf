//! The internal C ABI of the Java, .NET, Go, Zig and Nim bindings over the `lean_xmss` facade:
//! opaque handles and owned buffers, not a public API.
#![allow(clippy::missing_safety_doc)] // Safety contract is documented in include/lean_xmss_native.h.

use lean_xmss::{Encoding, Error, PublicKey, SecretKey, Signature, MESSAGE_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use std::cell::RefCell;
use std::ffi::c_int;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::ptr::{self, NonNull};

pub const LXMSS_OK: c_int = 0;
pub const LXMSS_ERROR: c_int = 1;
pub const LXMSS_PANIC: c_int = 2;

thread_local! {
    static LAST_ERROR: RefCell<String> = const { RefCell::new(String::new()) };
}

#[repr(C)]
#[derive(Default)]
pub struct LxmssBuffer {
    pub data: *mut u8,
    pub len: usize,
}

/// Opaque ownership handle. Bindings only ever pass its address back to this library.
pub struct XmssSecretKeyHandle(SecretKey);

fn set_error(message: impl Into<String>) {
    LAST_ERROR.with(|error| *error.borrow_mut() = message.into());
}

fn ffi(operation: impl FnOnce() -> Result<(), String>) -> c_int {
    match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(Ok(())) => {
            set_error("");
            LXMSS_OK
        }
        Ok(Err(error)) => {
            set_error(error);
            LXMSS_ERROR
        }
        Err(panic) => {
            let reason = panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("");
            set_error(format!("native lean-xmss operation panicked: {reason}"));
            LXMSS_PANIC
        }
    }
}

unsafe fn bytes<'a>(data: *const u8, len: usize, name: &str) -> Result<&'a [u8], String> {
    if len == 0 {
        return Ok(&[]);
    }
    if data.is_null() {
        return Err(format!(
            "{name} must not be null when its length is non-zero"
        ));
    }
    if len > isize::MAX as usize {
        return Err(format!("{name} length overflow"));
    }
    // SAFETY: `len` is non-zero and at most `isize::MAX`, `data` is non-null, and the C ABI
    // requires `data` to point to `len` readable bytes for the duration of the call.
    Ok(std::slice::from_raw_parts(data, len))
}

unsafe fn array<const N: usize>(
    data: *const u8,
    len: usize,
    name: &str,
) -> Result<[u8; N], String> {
    if len != N {
        return Err(format!("{name} must be exactly {N} bytes, got {len}"));
    }
    Ok(bytes(data, len, name)?.try_into().expect("the length is N"))
}

unsafe fn handle<'a, T>(handle: *mut T, name: &str) -> Result<&'a T, String> {
    handle
        .as_ref()
        .ok_or_else(|| format!("{name} handle must not be null"))
}

/// The slot a constructor returns its handle in: checked first, since building a key can be slow.
unsafe fn handle_slot<T>(out: *mut *mut T, name: &str) -> Result<NonNull<*mut T>, String> {
    NonNull::new(out).ok_or_else(|| format!("{name} output pointer must not be null"))
}

unsafe fn put_handle<T>(out: NonNull<*mut T>, value: T) {
    out.as_ptr().write(Box::into_raw(Box::new(value)));
}

/// Writes through the raw pointer, as [`put_handle`] does: the caller's memory may be uninitialized,
/// so no reference to it is made.
unsafe fn put_buffer(out: *mut LxmssBuffer, mut value: Vec<u8>) -> Result<(), String> {
    let Some(out) = NonNull::new(out) else {
        lean_xmss_core::internals::wipe(&mut value);
        return Err("buffer output pointer must not be null".to_owned());
    };
    let len = value.len();
    let data = Box::into_raw(value.into_boxed_slice()).cast::<u8>();
    out.as_ptr().write(LxmssBuffer { data, len });
    Ok(())
}

unsafe fn destroy<T>(handle: *mut T) {
    if !handle.is_null() {
        drop(Box::from_raw(handle));
    }
}

/// The ABI revision marker, declared in the header: bump its name with every record or signature
/// change.
#[no_mangle]
pub extern "C" fn lxmss_abi_1() {}

#[no_mangle]
pub extern "C" fn lxmss_protocol_version() -> u32 {
    lean_xmss::PROTOCOL_VERSION
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_last_error(out: *mut LxmssBuffer) -> c_int {
    ffi(|| {
        let bytes = LAST_ERROR.with(|error| error.borrow().as_bytes().to_vec());
        put_buffer(out, bytes)
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_buffer_free(data: *mut u8, len: usize) {
    if !data.is_null() && len != 0 {
        let mut buffer = Box::from_raw(ptr::slice_from_raw_parts_mut(data, len));
        // A buffer can hold a secret key's seed: wiped, best effort.
        lean_xmss_core::internals::wipe(&mut buffer);
    }
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_generate(out: *mut *mut XmssSecretKeyHandle) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        put_handle(out, XmssSecretKeyHandle(SecretKey::generate()));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_from_bytes(
    data: *const u8,
    len: usize,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let key = SecretKey::from_bytes(bytes(data, len, "secret key")?)
            .map_err(|e| e.to_string())?;
        put_handle(out, XmssSecretKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_from_seed_pruned(
    seed: *const u8,
    seed_len: usize,
    b: u32,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let mut seed = array(seed, seed_len, "seed")?;
        let key = match SecretKey::pruned(seed, b) {
            Ok(key) => key,
            Err(e) => {
                lean_xmss_core::internals::wipe(&mut seed);
                return Err(e.to_string());
            }
        };
        lean_xmss_core::internals::wipe(&mut seed);
        put_handle(out, XmssSecretKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_to_bytes(
    key: *mut XmssSecretKeyHandle,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(key, "secret-key")?.0.to_bytes().to_vec()))
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_from_cache_bytes(
    seed: *const u8,
    seed_len: usize,
    public_key: *const u8,
    public_key_len: usize,
    cache: *const u8,
    cache_len: usize,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = handle_slot(out, "secret-key")?;
        let mut seed = array(seed, seed_len, "seed")?;
        let public_key = match PublicKey::from_bytes(bytes(public_key, public_key_len, "public key")?) {
            Ok(pk) => pk,
            Err(e) => {
                lean_xmss_core::internals::wipe(&mut seed);
                return Err(e.to_string());
            }
        };
        let cache = match bytes(cache, cache_len, "cache") {
            Ok(cache) => cache,
            Err(e) => {
                lean_xmss_core::internals::wipe(&mut seed);
                return Err(e);
            }
        };
        let key = match SecretKey::from_cache_bytes(seed, &public_key, cache) {
            Ok(key) => key,
            Err(e) => {
                lean_xmss_core::internals::wipe(&mut seed);
                return Err(e.to_string());
            }
        };
        lean_xmss_core::internals::wipe(&mut seed);
        put_handle(out, XmssSecretKeyHandle(key));
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_cache_to_bytes(
    key: *mut XmssSecretKeyHandle,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| put_buffer(out, handle(key, "secret-key")?.0.cache_to_bytes()))
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_public_key(
    key: *mut XmssSecretKeyHandle,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| {
        let public_key = handle(key, "secret-key")?.0.public_key().to_bytes();
        put_buffer(out, public_key.to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_leaf_indices(
    key: *mut XmssSecretKeyHandle,
    first: *mut u32,
    last: *mut u32,
) -> c_int {
    ffi(|| {
        let range = handle(key, "secret-key")?.0.leaf_indices();
        // Raw writes, not references: the two pointers may be uninitialized or the same.
        let (Some(first), Some(last)) = (NonNull::new(first), NonNull::new(last)) else {
            return Err("leaf-index output pointers must not be null".to_owned());
        };
        let (start, end) = range.into_inner();
        first.as_ptr().write(start);
        last.as_ptr().write(end);
        Ok(())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_sign(
    key: *mut XmssSecretKeyHandle,
    message: *const u8,
    message_len: usize,
    leaf_index: u32,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| {
        let key = handle(key, "secret-key")?;
        let message = array(message, message_len, "message")?;
        let signature = key
            .0
            .sign(&message, leaf_index)
            .map_err(|e| e.to_string())?;
        put_buffer(out, signature.to_bytes().to_vec())
    })
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_secret_key_destroy(key: *mut XmssSecretKeyHandle) {
    destroy(key)
}

#[no_mangle]
pub unsafe extern "C" fn lxmss_verify(
    public_key: *const u8,
    public_key_len: usize,
    message: *const u8,
    message_len: usize,
    signature: *const u8,
    signature_len: usize,
) -> c_int {
    ffi(|| {
        let result = proved_xmss::verify_raw(
            public_key,
            public_key_len,
            message,
            message_len,
            signature,
            signature_len,
        );
        use proved_xmss::RawVerifyResult::*;
        let null = |name: &str| {
            Err(format!(
                "{name} must not be null when its length is non-zero"
            ))
        };
        let length = |encoding, expected, actual| {
            Err(Error::InvalidLength {
                encoding,
                expected,
                actual,
            }
            .to_string())
        };
        match result {
            Valid => Ok(()),
            InvalidSignature => {
                // The lengths were checked, so the signature decodes: its leaf index names the failure.
                let sig = bytes(signature, signature_len, "signature")
                    .and_then(|b| Signature::from_bytes(b).map_err(|e| e.to_string()));
                match sig {
                    Ok(sig) => Err(Error::XmssVerify {
                        leaf_index: sig.leaf_index(),
                    }
                    .to_string()),
                    Err(error) => Err(error),
                }
            }
            PkNull => null("public key"),
            PkLen => length(Encoding::XmssPublicKey, PUBLIC_KEY_LEN, public_key_len),
            MsgNull => null("message"),
            MsgLen => Err(format!(
                "message must be exactly {MESSAGE_LEN} bytes, got {message_len}"
            )),
            SigNull => null("signature"),
            SigLen => length(Encoding::XmssSignature, SIGNATURE_LEN, signature_len),
        }
    })
}
