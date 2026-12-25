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
//!
//! ## Module layout
//!
//! - `primitives` (`no_std`): shared tweakable hash, FIPS 205 addressing, WOTS+C, and Merkle primitives.
//! - `verify` (`no_std`): `Verify`, [`PublicKey`], and [`Signature`].
//! - `keygen` (`std`): `KeyGen`, cached Merkle tree construction, and `SecretKey` storage/cache.
//! - `sign` (`std`): `Sign`, WOTS+C randomizer grinding, and Merkle authentication paths.
//! - `gpu` (`gpu`): optional `wgpu` accelerator for level-10 keygen subtrees.

#[cfg(feature = "gpu")]
mod gpu;
#[cfg(feature = "std")]
mod keygen;
mod primitives;
#[cfg(feature = "std")]
mod sign;
mod verify;

use crate::keccak_hash::RATE;
use primitives::DIGEST_INPUT_LEN;

#[cfg(feature = "gpu")]
pub use gpu::GpuKeygen;
#[cfg(feature = "std")]
pub use keygen::SecretKey;
pub use verify::{PublicKey, Signature};

pub use crate::{PROTOCOL_VERSION, SEED_LEN, Seed};

pub(crate) use internals::{
    ADRS_LEN, Adrs, CHAIN_LEN, Digest, N, PREFIX_LEN, PUBLIC_PARAM_LEN, PublicParam,
    RANDOMIZER_LEN, Randomizer, TARGET_SUM, V, W,
};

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
    #[cfg(feature = "std")]
    pub use super::keygen::{SkPrf, key_values};
    pub use super::primitives::*;
    #[cfg(feature = "std")]
    pub use super::sign::wots_sign;
    pub use super::verify::{chain_ends, wots_leaf};

    /// `n`: truncated hash digest and Merkle node length, in bytes (160 bits).
    pub const N: usize = 20;
    /// A 20-byte truncated Keccak-256 digest / Merkle node.
    pub type Digest = [u8; N];

    /// Byte length of the public parameter `P`.
    pub const PUBLIC_PARAM_LEN: usize = N;
    /// Public parameter `P`, unique per key.
    pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

    /// Byte length of a FIPS 205 compressed address `ADRS^c`.
    pub const ADRS_LEN: usize = 22;
    /// A 22-byte FIPS 205 compressed address (layer 0, tree 0).
    pub type Adrs = [u8; ADRS_LEN];

    /// Byte length of `P | A`, where the tweakable hash payload begins.
    pub const PREFIX_LEN: usize = PUBLIC_PARAM_LEN + ADRS_LEN;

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
