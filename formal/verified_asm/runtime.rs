//! Shared scalar `no_std` runtime primitives (`memcpy`, `memset`, `memcmp`, and panic handler)
//! included by `xmss_entry.rs` and `vrf_entry.rs` when emitting standalone assembly via
//! `formal/scripts/gen-asm.sh`.

use core::ffi::c_void;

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
