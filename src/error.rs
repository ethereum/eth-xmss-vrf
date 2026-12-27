//! Errors returned by [`crate`].

use core::fmt;

use crate::vrf::Slot;
use crate::xmss::LeafIndex;

/// An error from XMSS or VRF key construction, decoding, signing/proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A byte slice did not have the fixed length required for its type.
    InvalidLength {
        /// What the bytes were being decoded as.
        encoding: Encoding,
        /// The required byte length.
        expected: usize,
        /// The byte length given.
        actual: usize,
    },

    /// A leanXMSS key was requested with `log_lifetime > 32`.
    InvalidLogLifetime {
        /// The `log_lifetime` passed to `xmss::SecretKey::from_seed`.
        log_lifetime: u32,
    },

    /// A VRF key was asked to cover an empty slot range (`first > last`).
    InvalidVrfRange {
        /// The first slot requested.
        first: Slot,
        /// The last slot requested.
        last: Slot,
    },

    /// Bytes handed to `from_cache_bytes` are not this key's tree cache: malformed, or not
    /// matching its public key.
    InvalidCache,

    /// XMSS signing was requested at a leaf index outside the key's range.
    InvalidLeafIndex {
        /// The leaf index asked for.
        leaf_index: LeafIndex,
    },

    /// VRF proving was requested at a slot outside the key's range.
    InvalidVrfSlot {
        /// The slot asked for.
        slot: Slot,
    },

    /// A leanXMSS signature did not verify.
    VerificationFailed {
        /// The leaf index the signature carries.
        leaf_index: LeafIndex,
    },

    /// A VRF proof did not verify.
    VrfVerificationFailed {
        /// The slot verified against.
        slot: u64,
    },

    /// Key generation was cancelled via [`crate::CancelToken`] or
    /// [`crate::KeygenOptions::with_cancel_check`].
    #[cfg(feature = "std")]
    Cancelled,

    /// A GPU initialization or compute error.
    #[cfg(feature = "gpu")]
    Gpu(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidLength {
                encoding,
                expected,
                actual,
            } => write!(f, "{encoding} must be {expected} bytes, got {actual}"),
            Self::InvalidLogLifetime { log_lifetime } => {
                write!(f, "leanXMSS log_lifetime = {log_lifetime} is above 32")
            }
            Self::InvalidVrfRange { first, last } => {
                write!(f, "VRF slot range from {first} to {last} is empty")
            }
            Self::InvalidCache => f.write_str("not this key's tree cache"),
            Self::InvalidLeafIndex { leaf_index } => {
                write!(f, "leanXMSS leaf index {leaf_index} is outside the key's range")
            }
            Self::InvalidVrfSlot { slot } => {
                write!(f, "VRF slot {slot} is outside the key's range")
            }
            Self::VerificationFailed { leaf_index } => {
                write!(f, "leanXMSS signature at leaf index {leaf_index} does not verify")
            }
            Self::VrfVerificationFailed { slot } => {
                write!(f, "VRF proof for slot {slot} does not verify")
            }
            #[cfg(feature = "std")]
            Self::Cancelled => f.write_str("key generation was cancelled"),
            #[cfg(feature = "gpu")]
            Self::Gpu(message) => write!(f, "GPU error: {message}"),
        }
    }
}

impl core::error::Error for Error {}

/// A fixed-length byte encoding this crate decodes.
///
/// It names the culprit of a length error.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Encoding {
    /// A 40-byte leanXMSS public key.
    XmssPublicKey,
    /// A 2264-byte leanXMSS signature.
    XmssSignature,
    /// A 40-byte VRF public key (root).
    VrfPublicKey,
    /// A 1320-byte VRF proof.
    VrfProof,
}

impl fmt::Display for Encoding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::XmssPublicKey => "leanXMSS public key",
            Self::XmssSignature => "leanXMSS signature",
            Self::VrfPublicKey => "VRF public key",
            Self::VrfProof => "VRF proof",
        })
    }
}
