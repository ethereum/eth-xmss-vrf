//! Links the shared library on Linux with `-Wl,--no-relax`, so that the linker keeps the proved
//! leanXMSS and leanVRF instructions as they are: GNU `ld` otherwise rewrites the x86-64 GOT loads
//! to `lea`, and `lld` rewrites AArch64 `adrp` and `add` pairs to `nop` and `adr`. The flag applies
//! to the `cdylib` only. A program that links the static library must pass the flag itself.
//!
//! `ETH_XMSS_VRF_LINK_RELAX=allow` leaves the flag out, for a linker that rejects it. The library
//! that linker writes does not hold the proved bytes when it relaxes them.

use std::env;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=ETH_XMSS_VRF_LINK_RELAX");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        if env::var("ETH_XMSS_VRF_LINK_RELAX").as_deref() != Ok("allow") {
            println!("cargo:rustc-cdylib-link-arg=-Wl,--no-relax");
        }
        if env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64") {
            println!("cargo:rustc-cdylib-link-arg=-Wl,-z,separate-code");
            println!("cargo:rustc-cdylib-link-arg=-Wl,-e,0");
        }
    }
}
