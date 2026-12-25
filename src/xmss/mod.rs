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
use internals::{Digest, N, PublicParam, RANDOMIZER_LEN, Randomizer, V};
use primitives::DIGEST_INPUT_LEN;

#[cfg(feature = "gpu")]
pub use gpu::GpuKeygen;
#[cfg(feature = "std")]
pub use keygen::SecretKey;
pub use verify::{PublicKey, Signature};

pub use crate::{PROTOCOL_VERSION, SEED_LEN, Seed};

/// Byte length of a [`Message`] signed by leanXMSS.
pub const MESSAGE_LEN: usize = 40;
/// 40-byte message signed by leanXMSS.
pub type Message = [u8; MESSAGE_LEN];

/// Position of the one-time key a signature uses: a leaf of the tree.
pub type LeafIndex = u32;

/// Height of the Merkle tree (`2^LOG_LIFETIME` leaves).
pub const LOG_LIFETIME: usize = 32;

/// Byte length of an encoded [`PublicKey`]: `P | root` (40 bytes).
pub const PUBLIC_KEY_LEN: usize = PUBLIC_PARAM_LEN + N;
/// Byte length of an encoded [`Signature`]: `BE32(leaf_index) | R | chain_values | path` (2,264 B).
pub const SIGNATURE_LEN: usize = LEAF_INDEX_SIZE + RANDOMIZER_LEN + V * N + LOG_LIFETIME * N;

/// Domain prefix for root key derivation (`key_values`).
const SEED_TAG: &[u8] = b"leanXMSS";
const LEAF_INDEX_SIZE: usize = size_of::<LeafIndex>();

/// Byte length of the public parameter `P`.
const PUBLIC_PARAM_LEN: usize = N;
/// Byte length of a FIPS 205 compressed address `ADRS^c`.
const ADRS_LEN: usize = 22;
/// A 22-byte FIPS 205 compressed address (layer 0, tree 0).
type Adrs = [u8; ADRS_LEN];
/// Byte length of `P | A`, where the tweakable hash payload begins.
const PREFIX_LEN: usize = PUBLIC_PARAM_LEN + ADRS_LEN;

/// Bits per WOTS+C digit (`w = 2^W = 4`).
const W: usize = 2;
/// Number of positions per WOTS+C hash chain (`w = 4`).
const CHAIN_LEN: usize = 1 << W;
/// Required sum of all `v` digits for a valid codeword (`T = 160`).
const TARGET_SUM: usize = 160;

/// Chain steps walked during verification.
const CHAIN_HASHES: usize = V * (CHAIN_LEN - 1) - TARGET_SUM;
/// Maximum randomizer trials per signature.
const MAX_RANDOMIZER_TRIALS: u64 = 1 << 32;

/// Internal parameters and building blocks exposed for integration tests.
#[doc(hidden)]
pub mod internals {
    #[cfg(feature = "std")]
    pub use super::keygen::key_values;
    pub use super::primitives::{
        adrs, chain, chain_step, codeword, digits, message_digest, node, wots_pk,
    };
    #[cfg(feature = "std")]
    pub use super::sign::wots_sign;

    /// `n`: truncated hash digest and Merkle node length, in bytes (160 bits).
    pub const N: usize = 20;
    /// A 20-byte truncated Keccak-256 digest / Merkle node.
    pub type Digest = [u8; N];
    /// Public parameter `P`, unique per key.
    pub type PublicParam = [u8; super::PUBLIC_PARAM_LEN];
    /// Byte length of a signature randomizer.
    pub const RANDOMIZER_LEN: usize = N;
    /// 20-byte randomizer of a signature's message digest.
    pub type Randomizer = [u8; RANDOMIZER_LEN];
    /// Number of WOTS+C chains per one-time key (`v = 80`).
    pub const V: usize = 8 * N / super::W;
}

/// Number of Keccak-f\[1600\] permutations required to absorb `len` bytes.
const fn permutations(len: usize) -> usize {
    len / RATE + 1
}

/// Keccak-256 calls in one verification (digest + chains + WOTS leaf + Merkle path).
const VERIFY_CALLS: usize = 1 + CHAIN_HASHES + 1 + LOG_LIFETIME;
/// Keccak-f\[1600\] permutations in one verification.
const VERIFY_PERMUTATIONS: usize = permutations(DIGEST_INPUT_LEN)
    + CHAIN_HASHES * permutations(PREFIX_LEN + N)
    + permutations(PREFIX_LEN + V * N)
    + LOG_LIFETIME * permutations(PREFIX_LEN + 2 * N);

const _: () = assert!(V == 80 && TARGET_SUM < V * (CHAIN_LEN - 1));
const _: () = assert!(PUBLIC_KEY_LEN == 40 && SIGNATURE_LEN == 2264);
const _: () = assert!(VERIFY_CALLS == 114 && VERIFY_PERMUTATIONS == 126);
const _: () = assert!(LOG_LIFETIME == LeafIndex::BITS as usize);
