//! Ethereum post-quantum validator primitives:
//!
//! - [`xmss`]: leanXMSS stateful hash-based signatures over Keccak-256 (height-32 Merkle tree over
//!   WOTS+C keys, conforming to the [leanXMSS specification](https://github.com/ethereum/lean-xmss-specs)).
//! - [`vrf`]: leanVRF slotted hash-based VRF over SHAKE256 (height-32 Merkle tree over 40-byte
//!   slot commitments, specified in `doc/lean_vrf/main.tex`).
//!
//! Both verifiers ([`xmss::PublicKey::verify`] and [`vrf::PublicKey::verify`]) work in `no_std`.

#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![cfg_attr(not(feature = "std"), allow(dead_code))]
#![cfg_attr(not(test), warn(unused_crate_dependencies))]

mod error;
mod keccak_hash;
#[cfg(any(not(feature = "std"), test))]
mod keccak_scalar;
pub mod vrf;
pub mod xmss;

pub use error::{Encoding, Error};

/// Wire-format protocol version. Artifacts interoperate only between builds with the same version.
pub const PROTOCOL_VERSION: u32 = 1;

/// Byte length of a [`Seed`], the whole secret material of an XMSS or VRF key.
pub const SEED_LEN: usize = 32;
/// 32-byte root secret seed `S`.
pub type Seed = [u8; SEED_LEN];

/// Internal parameters and building blocks exposed for tests and bindings.
#[doc(hidden)]
pub mod internals {
    pub use crate::keccak_hash::*;
    pub use crate::xmss::internals::*;
}
