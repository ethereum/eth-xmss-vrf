//! Errors returned by [`crate`].

use std::fmt;

use thiserror::Error;

use crate::LeafIndex;

/// An error from leanXMSS key construction, decoding, signing, or verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
#[non_exhaustive]
pub enum Error {
    /// A byte slice did not have the fixed length required for its type.
    #[error("{encoding} must be {expected} bytes, got {actual}")]
    InvalidLength {
        /// What the bytes were being decoded as.
        encoding: Encoding,
        /// The required byte length.
        expected: usize,
        /// The byte length given.
        actual: usize,
    },

    /// A leanXMSS key was asked to prune with `b > 32`.
    #[error("leanXMSS pruning b = {b} is above 32")]
    InvalidPruning {
        /// The `b` passed to [`SecretKey::from_seed_pruned`](crate::SecretKey::from_seed_pruned).
        b: u32,
    },

    /// Bytes handed to [`SecretKey::from_cache_bytes`](crate::SecretKey::from_cache_bytes) are not
    /// this key's tree cache: malformed, or not matching its public key.
    #[error("not this leanXMSS key's tree cache")]
    InvalidCache,

    /// Signing was requested at a leaf index outside the key's range.
    #[error("leanXMSS leaf index {leaf_index} is outside the key's range")]
    InvalidLeafIndex {
        /// The leaf index asked for.
        leaf_index: LeafIndex,
    },

    /// A leanXMSS signature did not verify.
    #[error("leanXMSS signature at leaf index {leaf_index} does not verify")]
    VerificationFailed {
        /// The leaf index the signature carries.
        leaf_index: LeafIndex,
    },
}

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
