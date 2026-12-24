//! Errors returned by [`crate`].

use core::fmt;

use crate::LeafIndex;

/// An error from leanXMSS key construction, decoding, signing, or verification.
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

    /// A leanXMSS key was asked to prune with `b > 32`.
    InvalidPruning {
        /// The `b` passed to [`SecretKey::from_seed_pruned`](crate::SecretKey::from_seed_pruned).
        b: u32,
    },

    /// Bytes handed to [`SecretKey::from_cache_bytes`](crate::SecretKey::from_cache_bytes) are not
    /// this key's tree cache: malformed, or not matching its public key.
    InvalidCache,

    /// Signing was requested at a leaf index outside the key's range.
    InvalidLeafIndex {
        /// The leaf index asked for.
        leaf_index: LeafIndex,
    },

    /// A leanXMSS signature did not verify.
    VerificationFailed {
        /// The leaf index the signature carries.
        leaf_index: LeafIndex,
    },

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
            Self::InvalidPruning { b } => write!(f, "leanXMSS pruning b = {b} is above 32"),
            Self::InvalidCache => f.write_str("not this leanXMSS key's tree cache"),
            Self::InvalidLeafIndex { leaf_index } => {
                write!(f, "leanXMSS leaf index {leaf_index} is outside the key's range")
            }
            Self::VerificationFailed { leaf_index } => {
                write!(f, "leanXMSS signature at leaf index {leaf_index} does not verify")
            }
            #[cfg(feature = "gpu")]
            Self::Gpu(message) => write!(f, "leanXMSS GPU error: {message}"),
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
    PublicKey,
    /// A 32-byte leanXMSS secret key, its seed.
    SecretKey,
    /// A 2264-byte leanXMSS signature.
    Signature,
}

impl fmt::Display for Encoding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::PublicKey => "leanXMSS public key",
            Self::SecretKey => "leanXMSS secret key",
            Self::Signature => "leanXMSS signature",
        })
    }
}
