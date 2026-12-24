//! leanXMSS over Keccak-256: one height-32 Merkle tree over WOTS+C keys, conforming to the
//! [leanXMSS specification](https://github.com/ethereum/lean-xmss).
//!
//! - Public key: 40 bytes (`P | root`)
//! - Secret seed: 32 bytes
//! - Message: 40 bytes
//! - Signature: 2,264 bytes (`BE32(leaf_index) | randomizer | chain_values | path`)
//! - Verification: 114 Keccak-256 calls (126 permutations); works without `std`
//!
//! [`LeanXmssExpandedSecretKey::pruned`] derives a key over leaf indices `0..2^b` (`b <= 32`);
//! [`key_gen`] derives the full key (`b = 32`). Never reuse a seed across two values of `b`.

#![cfg_attr(not(any(feature = "std", test)), no_std)]
#![cfg_attr(not(feature = "std"), allow(dead_code))]
#![cfg_attr(not(test), warn(unused_crate_dependencies))]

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

#[cfg(feature = "gpu")]
pub use gpu::GpuKeygen;
#[cfg(feature = "gpu")]
pub use sign::key_gen_gpu;
#[cfg(feature = "std")]
pub use sign::{LeanXmssExpandedSecretKey, key_gen, sign};
pub use verify::{LeanXmssPublicKey, LeanXmssSignature, verify};

pub(crate) use internals::{CHAIN_LEN, RANDOMIZER_LEN, TARGET_SUM, V, W};

/// Byte length of a [`SecretKey`].
pub const SECRET_KEY_LEN: usize = 32;
/// 32-byte root secret seed `S`.
pub type SecretKey = [u8; SECRET_KEY_LEN];

/// Domain prefix for root key derivation (`key_values`).
pub(crate) const SEED_TAG: &[u8] = b"leanXMSS";

/// 20-byte randomizer of a signature's message digest.
pub type Randomizer = [u8; RANDOMIZER_LEN];

/// Byte length of a [`Message`].
pub const MESSAGE_LEN: usize = 40;
/// 40-byte message signed by leanXMSS.
pub type Message = [u8; MESSAGE_LEN];

/// Index of a leaf in the Merkle tree (and of its one-time key).
pub type LeafIndex = u32;
pub(crate) const LEAF_INDEX_SIZE: usize = size_of::<LeafIndex>();

/// Height of the Merkle tree (`2^32` leaves).
pub const LOG_LIFETIME: usize = 32;

/// Chain steps walked during verification.
pub(crate) const CHAIN_HASHES: usize = V * (CHAIN_LEN - 1) - TARGET_SUM;
/// Maximum randomizer trials per signature.
pub(crate) const MAX_RANDOMIZER_TRIALS: u64 = 1 << 32;

/// Byte length of a [`LeanXmssPublicKey`]: `P | root` (40 bytes).
pub const PUB_KEY_SIZE: usize = PUBLIC_PARAM_LEN + N;
/// Byte length of a [`LeanXmssSignature`]: `BE32(leaf_index) | R | chain_values | path` (2,264 B).
pub const SIG_SIZE: usize = LEAF_INDEX_SIZE + RANDOMIZER_LEN + V * N + LOG_LIFETIME * N;

/// Internal parameters and building blocks exposed for tests and bindings.
#[doc(hidden)]
pub mod internals {
    pub use crate::hash::*;
    pub use crate::tree::{node, node_adrs};
    pub use crate::wots::*;

    /// Byte length of a signature randomizer.
    pub const RANDOMIZER_LEN: usize = N;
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
const _: () = assert!(PUB_KEY_SIZE == 40 && SIG_SIZE == 2264);
const _: () = assert!(VERIFY_CALLS == 114 && VERIFY_PERMUTATIONS == 126);
const _: () = assert!(LOG_LIFETIME == 8 * LEAF_INDEX_SIZE);
