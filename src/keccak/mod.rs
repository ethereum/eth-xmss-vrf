//! Shared Ethereum Keccak-256 and FIPS 202 SHAKE256 primitives.
//!
//! Under `std`, backed by RustCrypto (`sha3`, `keccak`, `zeroize`) with parallel SIMD batching
//! (`hash_many`, `shake256_many`) via runtime-detected AVX-512, AVX2, or AArch64 SHA3 backends.
//! Under `no_std` (`--no-default-features`), backed by the zero-dependency scalar implementation
//! in `scalar`.

#[cfg(any(not(feature = "std"), test))]
mod scalar;
#[cfg(feature = "std")]
pub(crate) mod simd;

/// Full Keccak-256 digest length in bytes.
pub(crate) const OUT_LEN: usize = 32;
/// A 32-byte Keccak-256 digest.
pub(crate) type Hash = [u8; OUT_LEN];
/// Sponge rate in bytes for both Keccak-256 and SHAKE256: `(1600 - 2 * 256) / 8`.
pub(crate) const RATE: usize = 136;

#[cfg(not(feature = "std"))]
pub(crate) use scalar::{hash, hash_parts, shake256};
#[cfg(feature = "std")]
pub(crate) use simd::{hash, hash_many, hash_parts, shake256, shake256_many, wipe};
