//! Ethereum post-quantum validator primitives:
//!
//! - [`xmss`]: leanXMSS stateful hash-based signatures over Keccak-256 (height-32 Merkle tree over
//!   WOTS+C keys, conforming to the [leanXMSS specification](https://github.com/ethereum/lean-xmss-specs)).
//! - [`vrf`]: leanVRF slotted hash-based VRF over SHAKE256 (height-32 Merkle tree over 40-byte
//!   slot commitments, specified in `doc/lean_vrf/main.tex`).
//!
//! Both verifiers ([`xmss::PublicKey::verify`] / [`xmss::verify_bytes`] and
//! [`vrf::PublicKey::verify`] / [`vrf::verify_bytes`]) work in `no_std`.

#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![cfg_attr(not(feature = "std"), allow(dead_code))]
#![cfg_attr(not(any(test, feature = "cli")), warn(unused_crate_dependencies))]

mod error;
#[cfg(feature = "gpu")]
mod gpu;
mod keccak;
#[cfg(feature = "std")]
mod keygen;
pub mod vrf;
pub mod xmss;

pub use error::{Encoding, Error};
#[cfg(feature = "gpu")]
pub use gpu::GpuKeygen;
#[cfg(feature = "std")]
pub use keygen::{CancelToken, KeygenOptions};

/// Byte length of a [`Seed`], the whole secret material of an XMSS or VRF key.
pub const SEED_LEN: usize = 32;
/// 32-byte root secret seed `S`.
pub type Seed = [u8; SEED_LEN];
