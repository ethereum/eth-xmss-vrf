//! Thin `no_std` FFI entry shim compiled by `formal/scripts/gen-asm.sh` for leanXMSS.
//!
//! Calls `eth_xmss_vrf::xmss::verify_bytes` directly (compiled in zero-dependency `no_std`
//! mode using `src/keccak/scalar.rs`) and wraps it with the checked C-ABI entrypoint
//! (`xmss_verify`), private unchecked core helper (`xmss_verify_unchecked`), and standalone
//! scalar `memcpy`/`memset`/`memcmp` (from `runtime.rs`) so `src/` keeps `#![forbid(unsafe_code)]`.
//!
//! NOTE: The currently pinned `signatures-{x86_64,aarch64}.s` and
//! `xmss-wrapper-{x86_64,aarch64}.s` files in this directory are still the proved upstream
//! `rustc 1.99.1` artifacts (hash-pinned in `SHA256SUMS`) and are NOT yet generated from this
//! file. They will be replaced once the Lean basic-block proofs in
//! `formal/EthXmss/Proofs/NativeRustc{X64,Arm}/` are ported to `gen-asm.sh`'s output.

#![no_std]

extern crate eth_xmss_vrf;

mod runtime;

use eth_xmss_vrf::xmss::{MESSAGE_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN, verify_bytes};

/// Private unchecked core verifier: returns `1` if valid, `0` if invalid.
///
/// # Safety
/// `pk`, `msg`, and `sig` must point to 40, 40, and 2264 readable bytes respectively.
#[inline(never)]
unsafe fn xmss_verify_unchecked(pk: *const u8, msg: *const u8, sig: *const u8) -> u64 {
    let pk = unsafe { &*pk.cast::<[u8; PUBLIC_KEY_LEN]>() };
    let msg = unsafe { &*msg.cast::<[u8; MESSAGE_LEN]>() };
    let sig = unsafe { &*sig.cast::<[u8; SIGNATURE_LEN]>() };
    u64::from(verify_bytes(pk, msg, sig).is_ok())
}

/// Checked C-ABI entry point matching `XmssAsm.Statement.checkedErrorCode`:
/// - `0`: valid signature
/// - `1`: invalid signature
/// - `2`: null `pk` (with non-zero `pk_len`)
/// - `3`: `pk_len != 40` (including `pk_len == 0`)
/// - `4`: null `msg` (with non-zero `msg_len`)
/// - `5`: `msg_len != 40` (including `msg_len == 0`)
/// - `6`: null `sig` (with non-zero `sig_len`)
/// - `7`: `sig_len != 2264` (including `sig_len == 0`)
///
/// # Safety
/// When all lengths match (`40, 40, 2264`) and all pointers are non-null, `pk`, `msg`, and `sig`
/// must point to readable buffers of those lengths. Otherwise no pointer is dereferenced.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmss_verify(
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> i32 {
    if pk_len == 0 {
        return 3;
    }
    if pk.is_null() {
        return 2;
    }
    if pk_len != PUBLIC_KEY_LEN {
        return 3;
    }
    if msg_len == 0 {
        return 5;
    }
    if msg.is_null() {
        return 4;
    }
    if msg_len != MESSAGE_LEN {
        return 5;
    }
    if sig_len == 0 {
        return 7;
    }
    if sig.is_null() {
        return 6;
    }
    if sig_len != SIGNATURE_LEN {
        return 7;
    }
    if unsafe { xmss_verify_unchecked(pk, msg, sig) } == 1 {
        0
    } else {
        1
    }
}
