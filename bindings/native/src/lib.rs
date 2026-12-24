//! The internal C ABI of the Java, Go, Zig, and Nim bindings over `eth_xmss_vrf`:
//! opaque handles and owned buffers, not a public API.
#![allow(clippy::missing_safety_doc)] // Safety contract is documented in include/eth_xmss_vrf_native.h.

use eth_xmss_vrf::{Encoding, Error, Seed, vrf, xmss};
use std::cell::RefCell;
use std::ffi::c_int;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::{self, NonNull};

pub const EXV_OK: c_int = 0;
pub const EXV_ERROR: c_int = 1;
pub const EXV_PANIC: c_int = 2;
pub const EXV_INVALID: c_int = 3;

thread_local! {
    static LAST_ERROR: RefCell<String> = const { RefCell::new(String::new()) };
}

#[repr(C)]
#[derive(Default)]
pub struct ExvBuffer {
    pub data: *mut u8,
    pub len: usize,
}

/// Opaque ownership handle for an XMSS secret key.
pub struct XmssSecretKeyHandle(xmss::SecretKey);

/// Opaque ownership handle for a VRF secret key.
pub struct VrfSecretKeyHandle(vrf::SecretKey);

/// Stack-allocated seed wiped automatically on drop (including early returns and unwinds).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        eth_xmss_vrf::internals::wipe(&mut self.0);
    }
}

fn set_error(message: impl Into<String>) {
    LAST_ERROR.with(|error| *error.borrow_mut() = message.into());
}

fn ffi_status(operation: impl FnOnce() -> Result<(), (c_int, String)>) -> c_int {
    match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(Ok(())) => {
            set_error("");
            EXV_OK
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
            set_error(format!("native eth-xmss-vrf operation panicked: {reason}"));
            EXV_PANIC
        }
    }
}

fn ffi(operation: impl FnOnce() -> Result<(), String>) -> c_int {
    ffi_status(|| operation().map_err(|msg| (EXV_ERROR, msg)))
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

unsafe fn handle_ref<'a, T>(handle: *const T, name: &str) -> Result<&'a T, String> {
    unsafe { handle.as_ref() }.ok_or_else(|| format!("{name} handle must not be null"))
}

unsafe fn handle_slot<T>(out: *mut *mut T, name: &str) -> Result<NonNull<*mut T>, String> {
    NonNull::new(out).ok_or_else(|| format!("{name} output pointer must not be null"))
}

unsafe fn put_handle<T>(out: NonNull<*mut T>, value: T) {
    unsafe { out.as_ptr().write(Box::into_raw(Box::new(value))) };
}

unsafe fn put_buffer(out: *mut ExvBuffer, mut value: Vec<u8>) -> Result<(), String> {
    let Some(out) = NonNull::new(out) else {
        eth_xmss_vrf::internals::wipe(&mut value);
        return Err("buffer output pointer must not be null".to_owned());
    };
    let len = value.len();
    let data = if len == 0 {
        ptr::null_mut()
    } else {
        Box::into_raw(value.into_boxed_slice()).cast::<u8>()
    };
    unsafe { out.as_ptr().write(ExvBuffer { data, len }) };
    Ok(())
}

/// The ABI revision marker, declared in the header: bump its name with every record or signature
/// change.
#[unsafe(no_mangle)]
pub extern "C" fn exv_abi_1() {}

#[unsafe(no_mangle)]
pub extern "C" fn exv_protocol_version() -> u32 {
    eth_xmss_vrf::PROTOCOL_VERSION
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_last_error(out: *mut ExvBuffer) -> c_int {
    ffi(|| {
        let bytes = LAST_ERROR.with(|error| error.borrow().as_bytes().to_vec());
        unsafe { put_buffer(out, bytes) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_buffer_free(data: *mut u8, len: usize) {
    if !data.is_null() && len != 0 {
        let mut buffer = unsafe { Box::from_raw(ptr::slice_from_raw_parts_mut(data, len)) };
        // A buffer can hold a secret key's seed: wiped, best effort.
        eth_xmss_vrf::internals::wipe(&mut buffer);
    }
}

// ---------------------------------------------------------------------------
// leanXMSS
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_generate(out: *mut *mut XmssSecretKeyHandle) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "XMSS secret-key") }?;
        unsafe { put_handle(out, XmssSecretKeyHandle(xmss::SecretKey::generate())) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_from_bytes(
    data: *const u8,
    len: usize,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "XMSS secret-key") }?;
        let key = xmss::SecretKey::from_bytes(unsafe { bytes(data, len, "secret key") }?)
            .map_err(|e| e.to_string())?;
        unsafe { put_handle(out, XmssSecretKeyHandle(key)) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_from_seed_pruned(
    seed: *const u8,
    seed_len: usize,
    b: u32,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "XMSS secret-key") }?;
        let seed = ZeroizingSeed(unsafe { array(seed, seed_len, "seed") }?);
        let key = xmss::SecretKey::from_seed_pruned(seed.0, b).map_err(|e| e.to_string())?;
        unsafe { put_handle(out, XmssSecretKeyHandle(key)) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_to_bytes(
    key: *const XmssSecretKeyHandle,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        let seed = ZeroizingSeed(unsafe { handle_ref(key, "XMSS secret-key") }?.0.to_bytes());
        unsafe { put_buffer(out, seed.0.to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_from_cache_bytes(
    seed: *const u8,
    seed_len: usize,
    public_key: *const u8,
    public_key_len: usize,
    cache: *const u8,
    cache_len: usize,
    out: *mut *mut XmssSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "XMSS secret-key") }?;
        let seed = ZeroizingSeed(unsafe { array(seed, seed_len, "seed") }?);
        let public_key =
            xmss::PublicKey::from_bytes(unsafe { bytes(public_key, public_key_len, "public key") }?)
                .map_err(|e| e.to_string())?;
        let cache = unsafe { bytes(cache, cache_len, "cache") }?;
        let key = xmss::SecretKey::from_cache_bytes(seed.0, &public_key, cache)
            .map_err(|e| e.to_string())?;
        unsafe { put_handle(out, XmssSecretKeyHandle(key)) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_cache_to_bytes(
    key: *const XmssSecretKeyHandle,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        let cache = unsafe { handle_ref(key, "XMSS secret-key") }?.0.cache_to_bytes();
        unsafe { put_buffer(out, cache) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_public_key(
    key: *const XmssSecretKeyHandle,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        let public_key = unsafe { handle_ref(key, "XMSS secret-key") }?
            .0
            .public_key()
            .to_bytes();
        unsafe { put_buffer(out, public_key.to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_leaf_indices(
    key: *const XmssSecretKeyHandle,
    first: *mut u32,
    last: *mut u32,
) -> c_int {
    ffi(|| {
        let range = unsafe { handle_ref(key, "XMSS secret-key") }?.0.leaf_indices();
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
pub unsafe extern "C" fn exv_xmss_secret_key_sign(
    key: *const XmssSecretKeyHandle,
    message: *const u8,
    message_len: usize,
    leaf_index: u32,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        if out.is_null() {
            return Err("buffer output pointer must not be null".to_owned());
        }
        let key = &unsafe { handle_ref(key, "XMSS secret-key") }?.0;
        let message = unsafe { array(message, message_len, "message") }?;
        let signature = key
            .sign(&message, leaf_index)
            .map_err(|e| e.to_string())?;
        unsafe { put_buffer(out, signature.to_bytes().to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_secret_key_destroy(key: *mut XmssSecretKeyHandle) {
    if !key.is_null() {
        drop(unsafe { Box::from_raw(key) });
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_xmss_verify(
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
                    EXV_INVALID,
                    Error::VerificationFailed { leaf_index }.to_string(),
                ))
            }
            PkNull => Err((
                EXV_ERROR,
                "public key must not be null when its length is non-zero".to_owned(),
            )),
            MsgNull => Err((
                EXV_ERROR,
                "message must not be null when its length is non-zero".to_owned(),
            )),
            SigNull => Err((
                EXV_ERROR,
                "signature must not be null when its length is non-zero".to_owned(),
            )),
            PkLen => Err((
                EXV_ERROR,
                Error::InvalidLength {
                    encoding: Encoding::XmssPublicKey,
                    expected: xmss::PUBLIC_KEY_LEN,
                    actual: public_key_len,
                }
                .to_string(),
            )),
            MsgLen => Err((
                EXV_ERROR,
                format!(
                    "message must be exactly {} bytes, got {message_len}",
                    xmss::MESSAGE_LEN
                ),
            )),
            SigLen => Err((
                EXV_ERROR,
                Error::InvalidLength {
                    encoding: Encoding::XmssSignature,
                    expected: xmss::SIGNATURE_LEN,
                    actual: signature_len,
                }
                .to_string(),
            )),
        }
    })
}

// ---------------------------------------------------------------------------
// leanVRF
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_generate(out: *mut *mut VrfSecretKeyHandle) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "VRF secret-key") }?;
        unsafe { put_handle(out, VrfSecretKeyHandle(vrf::SecretKey::generate())) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_from_bytes(
    data: *const u8,
    len: usize,
    out: *mut *mut VrfSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "VRF secret-key") }?;
        let key = vrf::SecretKey::from_bytes(unsafe { bytes(data, len, "VRF secret key") }?)
            .map_err(|e| e.to_string())?;
        unsafe { put_handle(out, VrfSecretKeyHandle(key)) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_from_seed_pruned(
    seed: *const u8,
    seed_len: usize,
    first: u32,
    last: u32,
    out: *mut *mut VrfSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "VRF secret-key") }?;
        let seed = ZeroizingSeed(unsafe { array(seed, seed_len, "seed") }?);
        let key =
            vrf::SecretKey::from_seed_pruned(seed.0, first..=last).map_err(|e| e.to_string())?;
        unsafe { put_handle(out, VrfSecretKeyHandle(key)) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_to_bytes(
    key: *const VrfSecretKeyHandle,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        let seed = ZeroizingSeed(unsafe { handle_ref(key, "VRF secret-key") }?.0.to_bytes());
        unsafe { put_buffer(out, seed.0.to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_from_cache_bytes(
    seed: *const u8,
    seed_len: usize,
    public_key: *const u8,
    public_key_len: usize,
    cache: *const u8,
    cache_len: usize,
    out: *mut *mut VrfSecretKeyHandle,
) -> c_int {
    ffi(|| {
        let out = unsafe { handle_slot(out, "VRF secret-key") }?;
        let seed = ZeroizingSeed(unsafe { array(seed, seed_len, "seed") }?);
        let public_key =
            vrf::PublicKey::from_bytes(unsafe { bytes(public_key, public_key_len, "VRF public key") }?)
                .map_err(|e| e.to_string())?;
        let cache = unsafe { bytes(cache, cache_len, "cache") }?;
        let key = vrf::SecretKey::from_cache_bytes(seed.0, &public_key, cache)
            .map_err(|e| e.to_string())?;
        unsafe { put_handle(out, VrfSecretKeyHandle(key)) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_cache_to_bytes(
    key: *const VrfSecretKeyHandle,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        let cache = unsafe { handle_ref(key, "VRF secret-key") }?.0.cache_to_bytes();
        unsafe { put_buffer(out, cache) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_public_key(
    key: *const VrfSecretKeyHandle,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        let public_key = unsafe { handle_ref(key, "VRF secret-key") }?
            .0
            .public_key()
            .to_bytes();
        unsafe { put_buffer(out, public_key.to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_slots(
    key: *const VrfSecretKeyHandle,
    first: *mut u32,
    last: *mut u32,
) -> c_int {
    ffi(|| {
        let range = unsafe { handle_ref(key, "VRF secret-key") }?.0.slots();
        let (Some(first), Some(last)) = (NonNull::new(first), NonNull::new(last)) else {
            return Err("slot output pointers must not be null".to_owned());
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
pub unsafe extern "C" fn exv_vrf_secret_key_prove(
    key: *const VrfSecretKeyHandle,
    slot: u32,
    out: *mut ExvBuffer,
) -> c_int {
    ffi(|| {
        if out.is_null() {
            return Err("buffer output pointer must not be null".to_owned());
        }
        let key = &unsafe { handle_ref(key, "VRF secret-key") }?.0;
        let proof = key.prove(slot).map_err(|e| e.to_string())?;
        unsafe { put_buffer(out, proof.to_bytes().to_vec()) }
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_secret_key_destroy(key: *mut VrfSecretKeyHandle) {
    if !key.is_null() {
        drop(unsafe { Box::from_raw(key) });
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn exv_vrf_verify(
    public_key: *const u8,
    public_key_len: usize,
    slot: u64,
    proof: *const u8,
    proof_len: usize,
) -> c_int {
    ffi_status(|| {
        let public_key = vrf::PublicKey::from_bytes(
            unsafe { bytes(public_key, public_key_len, "VRF public key") }
                .map_err(|e| (EXV_ERROR, e))?,
        )
        .map_err(|e| (EXV_ERROR, e.to_string()))?;
        let proof = vrf::Proof::from_bytes(
            unsafe { bytes(proof, proof_len, "VRF proof") }.map_err(|e| (EXV_ERROR, e))?,
        )
        .map_err(|e| (EXV_ERROR, e.to_string()))?;
        match public_key.verify(slot, &proof) {
            Ok(_) => Ok(()),
            Err(err) => Err((EXV_INVALID, err.to_string())),
        }
    })
}
