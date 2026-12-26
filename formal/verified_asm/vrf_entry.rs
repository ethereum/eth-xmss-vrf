//! Thin `no_std` FFI entry shim compiled by `formal/scripts/gen-asm.sh` for leanVRF.
//!
//! Calls `eth_xmss_vrf::vrf::verify_bytes` directly (compiled in zero-dependency `no_std`
//! mode using `src/keccak/scalar.rs`) and wraps it with the C-ABI entrypoints (`vrf_verify`,
//! `vrf_verify_checked`) and standalone scalar `memcpy`/`memset`/`memcmp` so `src/` keeps
//! `#![forbid(unsafe_code)]`.

#![no_std]

extern crate eth_xmss_vrf;

use core::ffi::c_void;

use eth_xmss_vrf::vrf::{PROOF_LEN, PUBLIC_KEY_LEN, verify_bytes};

/// Core C-ABI verifier: returns `1` if valid, `0` if invalid.
///
/// # Safety
/// `pk` and `proof` must point to 40 and 1320 readable bytes respectively.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vrf_verify(pk: *const u8, slot: u64, proof: *const u8) -> u64 {
    let pk = unsafe { &*pk.cast::<[u8; PUBLIC_KEY_LEN]>() };
    let proof = unsafe { &*proof.cast::<[u8; PROOF_LEN]>() };
    u64::from(verify_bytes(pk, slot, proof).is_ok())
}

/// Checked C-ABI entry point matching `VrfAsm.Statement.checkedErrorCode`:
/// - `0`: valid proof (and the 40-byte VRF output is `proof[0..40]`)
/// - `1`: invalid proof
/// - `2`: null `pk` (with non-zero `pk_len`)
/// - `3`: `pk_len != 40` (including `pk_len == 0`)
/// - `4`: null `proof` (with non-zero `proof_len`)
/// - `5`: `proof_len != 1320` (including `proof_len == 0`)
///
/// # Safety
/// When `pk_len == 40`, `proof_len == 1320`, and both pointers are non-null, `pk` and `proof`
/// must point to readable buffers of those lengths. Otherwise no pointer is dereferenced.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vrf_verify_checked(
    pk: *const u8,
    pk_len: usize,
    slot: u64,
    proof: *const u8,
    proof_len: usize,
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
    if proof_len == 0 {
        return 5;
    }
    if proof.is_null() {
        return 4;
    }
    if proof_len != PROOF_LEN {
        return 5;
    }
    if unsafe { vrf_verify(pk, slot, proof) } == 1 {
        0
    } else {
        1
    }
}

/// Scalar byte-loop `memcpy` for standalone `no_std` assembly output.
///
/// # Safety
/// Standard C `memcpy` contract: `dst` and `src` must be valid for `n` bytes and non-overlapping.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let d = dst.cast::<u8>();
    let s = src.cast::<u8>();
    let mut i = 0;
    while i < n {
        unsafe {
            *d.add(i) = *s.add(i);
            core::arch::asm!("");
        }
        i += 1;
    }
    dst
}

/// Scalar byte-loop `memset` for standalone `no_std` assembly output.
///
/// # Safety
/// Standard C `memset` contract: `dst` must be valid for `n` bytes.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memset(dst: *mut c_void, val: i32, n: usize) -> *mut c_void {
    let d = dst.cast::<u8>();
    let byte = val as u8;
    let mut i = 0;
    while i < n {
        unsafe {
            *d.add(i) = byte;
            core::arch::asm!("");
        }
        i += 1;
    }
    dst
}

/// Scalar byte-loop `memcmp` for standalone `no_std` assembly output.
///
/// # Safety
/// Standard C `memcmp` contract: `a` and `b` must be valid for `n` bytes.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    let a = a.cast::<u8>();
    let b = b.cast::<u8>();
    let mut i = 0;
    while i < n {
        let ba = unsafe { *a.add(i) };
        let bb = unsafe { *b.add(i) };
        if ba != bb {
            return i32::from(ba) - i32::from(bb);
        }
        unsafe {
            core::arch::asm!("");
        }
        i += 1;
    }
    0
}

#[panic_handler]
fn panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!("ud2", options(noreturn, nostack));
    }
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("brk #1", options(noreturn, nostack));
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    loop {}
}
