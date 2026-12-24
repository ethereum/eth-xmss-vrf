//! leanXMSS over Keccak-256: one height-32 Merkle tree over WOTS+C keys, conforming to the
//! [leanXMSS specification](https://github.com/ethereum/lean-xmss-specs).
//!
//! leanXMSS is stateful: a key signs at `2^32` leaf indices, and must never sign two different
//! messages at the same leaf index.
//!
//! - Public keys and messages are 40 bytes ([`PUBLIC_KEY_LEN`], [`MESSAGE_LEN`]).
//! - Secret keys are 32-byte seeds ([`SEED_LEN`]).
//! - Signatures are 2,264 bytes ([`SIGNATURE_LEN`]), starting with a 4-byte big-endian leaf index.
//! - Verification runs 114 Keccak-256 calls (126 permutations) and works in `no_std`.

#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![cfg_attr(not(feature = "std"), allow(dead_code))]
#![cfg_attr(not(test), warn(unused_crate_dependencies))]

mod error;
#[cfg(feature = "gpu")]
mod gpu;
mod hash;
#[cfg(feature = "std")]
mod sign;
mod tree;
mod verify;
mod wots;

use hash::{N, PREFIX_LEN, PUBLIC_PARAM_LEN, RATE};
use wots::DIGEST_INPUT_LEN;

pub use error::{Encoding, Error};
#[cfg(feature = "gpu")]
pub use gpu::GpuKeygen;
#[cfg(feature = "std")]
pub use sign::SecretKey;
pub use verify::{PublicKey, Signature};

pub(crate) use internals::{CHAIN_LEN, RANDOMIZER_LEN, Randomizer, TARGET_SUM, V, W};

/// Wire-format protocol version. Signatures interoperate only between builds with the same version.
pub const PROTOCOL_VERSION: u32 = 1;

/// Byte length of a [`Seed`], the whole secret material of a key.
pub const SEED_LEN: usize = 32;
/// 32-byte root secret seed `S`.
pub type Seed = [u8; SEED_LEN];

/// Domain prefix for root key derivation (`key_values`).
pub(crate) const SEED_TAG: &[u8] = b"leanXMSS";

/// Byte length of a [`Message`] signed by leanXMSS.
pub const MESSAGE_LEN: usize = 40;
/// 40-byte message signed by leanXMSS.
pub type Message = [u8; MESSAGE_LEN];

/// Position of the one-time key a signature uses: a leaf of the tree.
pub type LeafIndex = u32;
pub(crate) const LEAF_INDEX_SIZE: usize = size_of::<LeafIndex>();

/// Height of the Merkle tree (`2^LOG_LIFETIME` leaves).
pub const LOG_LIFETIME: usize = 32;

/// Chain steps walked during verification.
pub(crate) const CHAIN_HASHES: usize = V * (CHAIN_LEN - 1) - TARGET_SUM;
/// Maximum randomizer trials per signature.
pub(crate) const MAX_RANDOMIZER_TRIALS: u64 = 1 << 32;

/// Byte length of an encoded [`PublicKey`]: `P | root` (40 bytes).
pub const PUBLIC_KEY_LEN: usize = PUBLIC_PARAM_LEN + N;
/// Byte length of an encoded [`Signature`]: `BE32(leaf_index) | R | chain_values | path` (2,264 B).
pub const SIGNATURE_LEN: usize = LEAF_INDEX_SIZE + RANDOMIZER_LEN + V * N + LOG_LIFETIME * N;

/// Internal parameters and building blocks exposed for tests and bindings.
#[doc(hidden)]
pub mod internals {
    pub use crate::hash::*;
    pub use crate::tree::{node, node_adrs};
    pub use crate::wots::*;

    /// Byte length of a signature randomizer.
    pub const RANDOMIZER_LEN: usize = N;
    /// 20-byte randomizer of a signature's message digest.
    pub type Randomizer = [u8; RANDOMIZER_LEN];
    /// Bits per WOTS+C digit (`w = 2^W = 4`).
    pub const W: usize = 2;
    /// Number of positions per WOTS+C hash chain (`w = 4`).
    pub const CHAIN_LEN: usize = 1 << W;
    /// Number of WOTS+C chains per one-time key (`v = 80`).
    pub const V: usize = 8 * N / W;
    /// Required sum of all `v` digits for a valid codeword (`T = 160`).
    pub const TARGET_SUM: usize = 160;
}

/// Number of Keccak-f\[1600\] permutations required to absorb `len` bytes.
const fn permutations(len: usize) -> usize {
    len / RATE + 1
}

/// Keccak-256 calls in one verification (digest + chains + WOTS leaf + Merkle path).
pub(crate) const VERIFY_CALLS: usize = 1 + CHAIN_HASHES + 1 + LOG_LIFETIME;
/// Keccak-f\[1600\] permutations in one verification.
pub(crate) const VERIFY_PERMUTATIONS: usize = permutations(DIGEST_INPUT_LEN)
    + CHAIN_HASHES * permutations(PREFIX_LEN + N)
    + permutations(PREFIX_LEN + V * N)
    + LOG_LIFETIME * permutations(PREFIX_LEN + 2 * N);

const _: () = assert!(V == 80 && TARGET_SUM < V * (CHAIN_LEN - 1));
const _: () = assert!(PUBLIC_KEY_LEN == 40 && SIGNATURE_LEN == 2264);
const _: () = assert!(VERIFY_CALLS == 114 && VERIFY_PERMUTATIONS == 126);
const _: () = assert!(LOG_LIFETIME == LeafIndex::BITS as usize);
