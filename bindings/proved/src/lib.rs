//! Internal bridge to the formally verified leanXMSS and leanVRF verifier assembly on Linux
//! (`x86_64` and `aarch64`), falling back to safe Rust on other targets.

/// Whether this target links and runs the formally verified Linux verifier assembly.
pub const USING_PROVED_ASM: bool = cfg!(proved_asm);

pub mod vrf;
pub mod xmss;
