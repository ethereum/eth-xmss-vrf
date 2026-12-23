//! The internal C ABI of the Java, .NET, Go, Zig and Nim bindings over the `lean_xmss` facade:
//! opaque handles and owned buffers, not a public API.
#![allow(clippy::missing_safety_doc)] // Safety contract is documented in include/lean_xmss_native.h.

use lean_xmss::{
    Encoding, Error, PublicKey, SecretKey, Seed, MESSAGE_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN,
};
use std::cell::RefCell;
use std::ffi::c_int;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::{self, NonNull};

pub const LXMSS_OK: c_int = 0;
pub const LXMSS_ERROR: c_int = 1;
pub const LXMSS_PANIC: c_int = 2;
pub const LXMSS_INVALID_SIGNATURE: c_int = 3;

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
pub struct SecretKeyHandle(SecretKey);

/// Stack-allocated seed wiped automatically on drop (including early returns and unwinds).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        lean_xmss_core::internals::wipe(&mut self.0);
    }
}

fn set_error(message: impl Into<String>) {
    LAST_ERROR.with(|error| *error.borrow_mut() = message.into());
}

fn ffi_status(operation: impl FnOnce() -> Result<(), (c_int, String)>) -> c_int {
    match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(Ok(())) => {
            set_error("");
            LXMSS_OK
        }
        Ok(Err((code, error))) => {
            set_error(error);
            code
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

fn ffi(operation: impl FnOnce() -> Result<(), String>) -> c_int {
    ffi_status(|| operation().map_err(|msg| (LXMSS_ERROR, msg)))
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
    Ok(unsafe { std::slice::from_raw_parts(data, len) })
}

unsafe fn array<const N: usize>(
    data: *const u8,
    len: usize,
    name: &str,
) -> Result<[u8; N], String> {
    if len != N {
        return Err(format!("{name} must be exactly {N} bytes, got {len}"));
    }
    Ok(unsafe { bytes(data, len, name) }?
        .try_into()
        .expect("the length is N"))
}

unsafe fn secret_key<'a>(handle: *const SecretKeyHandle) -> Result<&'a SecretKey, String> {
    unsafe { handle.as_ref() }
        .map(|h| &h.0)
        .ok_or_else(|| "secret-key handle must not be null".to_owned())
}

/// The slot a constructor returns its handle in: checked first, since building a key can be slow.
unsafe fn key_slot(
    out: *mut *mut SecretKeyHandle,
) -> Result<NonNull<*mut SecretKeyHandle>, String> {
    NonNull::new(out).ok_or_else(|| "secret-key output pointer must not be null".to_owned())
}

unsafe fn put_key(out: NonNull<*mut SecretKeyHandle>, key: SecretKey) {
    unsafe { out.as_ptr().write(Box::into_raw(Box::new(SecretKeyHandle(key)))) };
}

/// Writes through the raw pointer, as [`put_key`] does: the caller's memory may be uninitialized,
/// so no reference to it is made.
unsafe fn put_buffer(out: *mut LxmssBuffer, mut value: Vec<u8>) -> Result<(), String> {
    let Some(out) = NonNull::new(out) else {
        lean_xmss_core::internals::wipe(&mut value);
        return Err("buffer output pointer must not be null".to_owned());
    };
    let len = value.len();
    let data = Box::into_raw(value.into_boxed_slice()).cast::<u8>();
    unsafe { out.as_ptr().write(LxmssBuffer { data, len }) };
    Ok(())
}

/// The ABI revision marker, declared in the header: bump its name with every record or signature
/// change.
#[unsafe(no_mangle)]
pub extern "C" fn lxmss_abi_1() {}

#[unsafe(no_mangle)]
pub extern "C" fn lxmss_protocol_version() -> u32 {
    lean_xmss::PROTOCOL_VERSION
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_last_error(out: *mut LxmssBuffer) -> c_int {
    ffi(|| {
        let bytes = LAST_ERROR.with(|error| error.borrow().as_bytes().to_vec());
        unsafe { put_buffer(out, bytes) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_buffer_free(data: *mut u8, len: usize) {
    if !data.is_null() && len != 0 {
        let mut buffer = unsafe { Box::from_raw(ptr::slice_from_raw_parts_mut(data, len)) };
        // A buffer can hold a secret key's seed: wiped, best effort.
        lean_xmss_core::internals::wipe(&mut buffer);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_generate(out: *mut *mut SecretKeyHandle) -> c_int {
    ffi(|| {
        let out = unsafe { key_slot(out) }?;
        unsafe { put_key(out, SecretKey::generate()) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_from_bytes(
    data: *const u8,
    len: usize,
    out: *mut *mut SecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { key_slot(out) }?;
        let key = SecretKey::from_bytes(unsafe { bytes(data, len, "secret key") }?)
            .map_err(|e| e.to_string())?;
        unsafe { put_key(out, key) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_from_seed_pruned(
    seed: *const u8,
    seed_len: usize,
    b: u32,
    out: *mut *mut SecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { key_slot(out) }?;
        let seed = ZeroizingSeed(unsafe { array(seed, seed_len, "seed") }?);
        let key = SecretKey::from_seed_pruned(seed.0, b).map_err(|e| e.to_string())?;
        unsafe { put_key(out, key) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_to_bytes(
    key: *const SecretKeyHandle,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| {
        let seed = ZeroizingSeed(unsafe { secret_key(key) }?.to_bytes());
        unsafe { put_buffer(out, seed.0.to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_from_cache_bytes(
    seed: *const u8,
    seed_len: usize,
    public_key: *const u8,
    public_key_len: usize,
    cache: *const u8,
    cache_len: usize,
    out: *mut *mut SecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { key_slot(out) }?;
        let seed = ZeroizingSeed(unsafe { array(seed, seed_len, "seed") }?);
        let public_key =
            PublicKey::from_bytes(unsafe { bytes(public_key, public_key_len, "public key") }?)
                .map_err(|e| e.to_string())?;
        let cache = unsafe { bytes(cache, cache_len, "cache") }?;
        let key =
            SecretKey::from_cache_bytes(seed.0, &public_key, cache).map_err(|e| e.to_string())?;
        unsafe { put_key(out, key) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_cache_to_bytes(
    key: *const SecretKeyHandle,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| {
        let cache = unsafe { secret_key(key) }?.cache_to_bytes();
        unsafe { put_buffer(out, cache) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_public_key(
    key: *const SecretKeyHandle,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| {
        let public_key = unsafe { secret_key(key) }?.public_key().to_bytes();
        unsafe { put_buffer(out, public_key.to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_leaf_indices(
    key: *const SecretKeyHandle,
    first: *mut u32,
    last: *mut u32,
) -> c_int {
    ffi(|| {
        let range = unsafe { secret_key(key) }?.leaf_indices();
        // Raw writes, not references: the two pointers may be uninitialized or the same.
        let (Some(first), Some(last)) = (NonNull::new(first), NonNull::new(last)) else {
            return Err("leaf-index output pointers must not be null".to_owned());
        };
        let (start, end) = range.into_inner();
        unsafe {
            first.as_ptr().write(start);
            last.as_ptr().write(end);
        }
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_sign(
    key: *const SecretKeyHandle,
    message: *const u8,
    message_len: usize,
    leaf_index: u32,
    out: *mut LxmssBuffer,
) -> c_int {
    ffi(|| {
        let key = unsafe { secret_key(key) }?;
        let message = unsafe { array(message, message_len, "message") }?;
        let signature = key
            .sign(&message, leaf_index)
            .map_err(|e| e.to_string())?;
        unsafe { put_buffer(out, signature.to_bytes().to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_secret_key_destroy(key: *mut SecretKeyHandle) {
    if !key.is_null() {
        drop(unsafe { Box::from_raw(key) });
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lxmss_verify(
    public_key: *const u8,
    public_key_len: usize,
    message: *const u8,
    message_len: usize,
    signature: *const u8,
    signature_len: usize,
) -> c_int {
    ffi_status(|| {
        let result = unsafe {
            proved_xmss::verify_raw(
                public_key,
                public_key_len,
                message,
                message_len,
                signature,
                signature_len,
            )
        };
        use proved_xmss::RawVerifyResult::{
            InvalidSignature, MsgLen, MsgNull, PkLen, PkNull, SigLen, SigNull, Valid,
        };
        match result {
            Valid => Ok(()),
            InvalidSignature => {
                // SAFETY: `verify_raw` already verified `signature` is non-null with length 2264 >= 4.
                let prefix = unsafe { std::slice::from_raw_parts(signature, 4) };
                let leaf_index = u32::from_be_bytes(prefix.try_into().expect("4 bytes"));
                Err((
                    LXMSS_INVALID_SIGNATURE,
                    Error::VerificationFailed { leaf_index }.to_string(),
                ))
            }
            PkNull => Err((LXMSS_ERROR, "public key must not be null when its length is non-zero".to_owned())),
            MsgNull => Err((LXMSS_ERROR, "message must not be null when its length is non-zero".to_owned())),
            SigNull => Err((LXMSS_ERROR, "signature must not be null when its length is non-zero".to_owned())),
            PkLen => Err((
                LXMSS_ERROR,
                Error::InvalidLength {
                    encoding: Encoding::PublicKey,
                    expected: PUBLIC_KEY_LEN,
                    actual: public_key_len,
                }
                .to_string(),
            )),
            MsgLen => Err((
                LXMSS_ERROR,
                format!("message must be exactly {MESSAGE_LEN} bytes, got {message_len}"),
            )),
            SigLen => Err((
                LXMSS_ERROR,
                Error::InvalidLength {
                    encoding: Encoding::Signature,
                    expected: SIGNATURE_LEN,
                    actual: signature_len,
                }
                .to_string(),
            )),
        }
    })
}
