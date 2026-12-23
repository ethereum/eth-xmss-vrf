//! Safe Rust API for leanXMSS post-quantum signatures.
//!
//! leanXMSS is stateful: a key signs at `2^32` leaf indices, and must never sign two different
//! messages at the same leaf index.
//!
//! - Public keys and messages are 40 bytes ([`PUBLIC_KEY_LEN`], [`MESSAGE_LEN`]).
//! - Secret keys are 32-byte seeds ([`SEED_LEN`]).
//! - Signatures are 2264 bytes ([`SIGNATURE_LEN`]), starting with a 4-byte big-endian leaf index.
//! - On Linux (`x86_64` and `aarch64`), verification runs the formally verified `xmss_verify`
//!   assembly; other targets use the pure Rust verifier.

#![forbid(unsafe_code)]
#![warn(missing_debug_implementations)]

mod error;
mod xmss;

pub use error::{Encoding, Error};
pub use xmss::{LeafIndex, PublicKey, SecretKey, Seed, Signature, LOG_LIFETIME, SEED_LEN, SIGNATURE_LEN};

/// Byte length of a message signed by leanXMSS.
pub const MESSAGE_LEN: usize = lean_xmss_core::MESSAGE_LEN;

/// Byte length of an encoded leanXMSS public key (`P || root`).
pub const PUBLIC_KEY_LEN: usize = lean_xmss_core::PUB_KEY_SIZE;

/// A fixed-length message.
pub type Message = [u8; MESSAGE_LEN];

/// Wire-format protocol version. Signatures interoperate only between builds with the same version.
pub const PROTOCOL_VERSION: u32 = 1;

/// Draws a 32-byte seed from the operating system's CSPRNG.
///
/// # Panics
///
/// Panics when the operating system cannot supply randomness.
pub(crate) fn random_seed() -> Seed {
    let mut seed = [0u8; SEED_LEN];
    getrandom::fill(&mut seed).expect("operating system failed to provide randomness");
    seed
}
