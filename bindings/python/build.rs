//! Links the extension module on Linux with `-Wl,--no-relax`, so that the linker keeps the proved
//! leanXMSS instructions as they are: GNU `ld` otherwise rewrites the x86-64 GOT loads to `lea`,
//! and `lld` rewrites AArch64 `adrp` and `add` pairs to `nop` and `adr`.
//!
//! `LEAN_XMSS_LINK_RELAX=allow` leaves the flag out, for a linker that rejects it.

use std::env;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=LEAN_XMSS_LINK_RELAX");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        if env::var("LEAN_XMSS_LINK_RELAX").as_deref() != Ok("allow") {
            println!("cargo:rustc-cdylib-link-arg=-Wl,--no-relax");
        }
        if env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64") {
            // Keep executable code pages isolated from read-only data/GOT and clear e_entry on
            // the shared library so static linkers/loaders treat it strictly as a DSO.
            println!("cargo:rustc-cdylib-link-arg=-Wl,-z,separate-code");
            println!("cargo:rustc-cdylib-link-arg=-Wl,-e,0");
        }
    }
}
