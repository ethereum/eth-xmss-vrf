//! leanVRF: a Merkle tree of depth 32 over SHAKE256 with one leaf per slot, specified in
//! `doc/lean_vrf/main.tex`.
//!
//! `SecretKey::from_seed` builds the tree over an inclusive range of slots (`0..=Slot::MAX` for
//! the full `2^32`-slot tree, or a sub-range for testnets): each subtree with no slot in the range
//! is replaced by a deterministic surrogate, so the root depends on the range as well. Never reuse
//! one seed with two different slot ranges.
//!
//! Every value is 40 bytes ([`VALUE_LEN`]), and `SHAKE256_40` is the first 40 bytes of FIPS 202
//! SHAKE256 (`i`, `b`, and `j` as 8 little-endian bytes, `h` as 1 byte):
//!
//! ```text
//!     secret batch b   SHAKE256("VRF_SECRET" | seed | b) squeezed to 1024 * 40 bytes
//!     secret i         the 40 bytes at 40 * (i mod 1024) of secret batch floor(i / 1024)
//!     leaf i           SHAKE256_40("VRF_LEAF" | secret i | i)
//!     node             SHAKE256_40(left | right)
//!     surrogate        SHAKE256_40("VRF_SURROGATE" | seed | j | h)
//! ```
//!
//! Verification ([`PublicKey::verify`] / [`verify_bytes`]) runs 33 SHAKE256 permutations and works in
//! `no_std`.

use core::fmt;

use crate::keccak::{RATE, shake256};
use crate::{Encoding, Error};

pub use crate::{SEED_LEN, Seed};

/// Depth of the VRF Merkle tree (`2^32` slots, every `u32`).
pub const TREE_DEPTH: usize = 32;

/// Byte length of a VRF tree value (secret/output, leaf, internal node, surrogate, or root).
pub const VALUE_LEN: usize = 40;

/// Byte length of an encoded [`PublicKey`] (the 40-byte Merkle root).
pub const PUBLIC_KEY_LEN: usize = VALUE_LEN;

/// Byte length of a VRF [`Output`] (the slot's revealed 40-byte secret).
pub const OUTPUT_LEN: usize = VALUE_LEN;

/// Byte length of an encoded [`Proof`]: 40-byte secret followed by 32 × 40-byte siblings (1,320 B).
pub const PROOF_LEN: usize = VALUE_LEN * (TREE_DEPTH + 1);

/// A slot index (leaf of the VRF tree).
pub type Slot = u32;

/// A 40-byte secret, leaf, internal node, or surrogate of the VRF tree.
pub type Value = [u8; VALUE_LEN];

/// A 40-byte VRF output (the revealed slot secret).
pub type Output = [u8; OUTPUT_LEN];

const VRF_SECRET_DOMAIN: &[u8] = b"VRF_SECRET";
const VRF_LEAF_DOMAIN: &[u8] = b"VRF_LEAF";
const VRF_SURROGATE_DOMAIN: &[u8] = b"VRF_SURROGATE";
const SECRET_INPUT_LEN: usize = VRF_SECRET_DOMAIN.len() + SEED_LEN + 8;
const LEAF_INPUT_LEN: usize = VRF_LEAF_DOMAIN.len() + VALUE_LEN + 8;
const NODE_INPUT_LEN: usize = 2 * VALUE_LEN;
const SURROGATE_INPUT_LEN: usize = VRF_SURROGATE_DOMAIN.len() + SEED_LEN + 8 + 1;

// Input lengths are pairwise distinct (domain separation) and each fits in one SHAKE256 block.
const _: () = assert!(
    SECRET_INPUT_LEN == 50
        && SURROGATE_INPUT_LEN == 54
        && LEAF_INPUT_LEN == 56
        && NODE_INPUT_LEN == 80
);
const _: () = assert!(SURROGATE_INPUT_LEN < RATE && NODE_INPUT_LEN < RATE);
const _: () = assert!(PUBLIC_KEY_LEN == 40 && PROOF_LEN == 1320);

/// `SHAKE256_40` of `parts` concatenated.
fn shake40(parts: &[&[u8]]) -> Value {
    let mut out = [0u8; VALUE_LEN];
    shake256(parts, &mut out);
    out
}

fn verify_parts(root: &Value, slot: u64, secret: &Output, path: &[Value; TREE_DEPTH]) -> Result<Output, Error> {
    let mut current = shake40(&[VRF_LEAF_DOMAIN, secret, &slot.to_le_bytes()]);
    let mut index = slot;
    for sibling in path {
        let [left, right] = if index & 1 == 0 {
            [&current, sibling]
        } else {
            [sibling, &current]
        };
        index >>= 1;
        current = shake40(&[left, right]);
    }
    if current == *root {
        Ok(*secret)
    } else {
        Err(Error::VrfVerificationFailed { slot })
    }
}

/// A leanVRF public key: the 40-byte Merkle root of the slot commitment tree.
///
/// Keys order by their encoded bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicKey {
    root: Value,
}

impl PublicKey {
    /// Decodes a 40-byte VRF public key (root). Every 40-byte slice is a well-formed key.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 40`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array: &[u8; PUBLIC_KEY_LEN] = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::VrfPublicKey,
            expected: PUBLIC_KEY_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self::from(*array))
    }

    /// Encodes the VRF public key as its 40-byte Merkle root.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_LEN] {
        self.root
    }

    /// Verifies that `proof` opens `slot` under this public key and returns the 40-byte VRF output.
    ///
    /// The leaf commits to all 64 bits of `slot`, while its 32 low bits choose the Merkle path.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::VrfVerificationFailed`] when the proof does not open `slot`.
    pub fn verify(&self, slot: u64, proof: &Proof) -> Result<Output, Error> {
        verify_parts(&self.root, slot, &proof.secret, &proof.path)
    }
}

impl From<[u8; PUBLIC_KEY_LEN]> for PublicKey {
    fn from(root: [u8; PUBLIC_KEY_LEN]) -> Self {
        Self { root }
    }
}

impl From<PublicKey> for [u8; PUBLIC_KEY_LEN] {
    fn from(key: PublicKey) -> Self {
        key.root
    }
}

impl TryFrom<&[u8]> for PublicKey {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

/// A leanVRF proof for one slot: the 40-byte slot secret (output) followed by 32 × 40-byte Merkle
/// siblings, bottom-up (1,320 bytes).
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Proof {
    secret: Output,
    path: [Value; TREE_DEPTH],
}

impl Proof {
    /// Returns the 40-byte VRF output (the slot's revealed secret).
    #[must_use]
    pub fn output(&self) -> Output {
        self.secret
    }

    /// Encodes the proof as 1,320 bytes: 40-byte secret followed by 32 siblings.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PROOF_LEN] {
        let mut out = [0u8; PROOF_LEN];
        out[..VALUE_LEN].copy_from_slice(&self.secret);
        out[VALUE_LEN..].copy_from_slice(self.path.as_flattened());
        out
    }

    /// Decodes a 1,320-byte VRF proof ([`Self::to_bytes`]).
    ///
    /// # Errors
    ///
    /// Fails with [`Error::InvalidLength`] when `bytes.len() != 1320`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let array: &[u8; PROOF_LEN] = bytes.try_into().map_err(|_| Error::InvalidLength {
            encoding: Encoding::VrfProof,
            expected: PROOF_LEN,
            actual: bytes.len(),
        })?;
        Ok(Self::from(*array))
    }
}

impl From<[u8; PROOF_LEN]> for Proof {
    fn from(bytes: [u8; PROOF_LEN]) -> Self {
        let (chunks, []) = bytes.as_chunks::<VALUE_LEN>() else {
            unreachable!("PROOF_LEN is (TREE_DEPTH + 1) * VALUE_LEN")
        };
        let secret = chunks[0];
        let path: [Value; TREE_DEPTH] = chunks[1..].try_into().unwrap();
        Self { secret, path }
    }
}

impl From<Proof> for [u8; PROOF_LEN] {
    fn from(proof: Proof) -> Self {
        proof.to_bytes()
    }
}

impl TryFrom<&[u8]> for Proof {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

impl fmt::Debug for Proof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Proof")
            .field("output", &self.secret)
            .finish_non_exhaustive()
    }
}

/// Verifies encoded `proof` bytes for `slot` under encoded `public_key` bytes without decoding a
/// [`PublicKey`] or [`Proof`] copy onto the stack, returning the 40-byte VRF output.
///
/// Works in `no_std`. Returns the exact same result as [`PublicKey::verify`].
/// The leaf commits to all 64 bits of `slot`, while its 32 low bits choose the Merkle path.
///
/// # Errors
///
/// Fails with [`Error::VrfVerificationFailed`] when the proof does not open `slot`.
pub fn verify_bytes(public_key: &[u8; PUBLIC_KEY_LEN], slot: u64, proof: &[u8; PROOF_LEN]) -> Result<Output, Error> {
    let (chunks, []) = proof.as_chunks::<VALUE_LEN>() else {
        return Err(Error::VrfVerificationFailed { slot });
    };
    let Some((secret, path)) = chunks.split_first() else {
        return Err(Error::VrfVerificationFailed { slot });
    };
    let Some((path, [])) = path.split_first_chunk::<TREE_DEPTH>() else {
        return Err(Error::VrfVerificationFailed { slot });
    };
    verify_parts(public_key, slot, secret, path)
}

#[cfg(test)]
mod verify_tests {
    use super::*;

    fn unhex(hex: &str) -> Vec<u8> {
        let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
        (0..hex.len()).step_by(2).map(byte).collect()
    }

    #[test]
    fn verify_bytes_matches_known_answer_vectors() {
        let cases = include_str!("../../tests/lean_vrf/known_answer.hex");
        assert_eq!(cases.lines().count(), 4);
        for line in cases.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let name = parts[0];
            let slot: u64 = parts[4].parse().unwrap();
            let pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(parts[5]).try_into().unwrap();
            let proof_bytes: [u8; PROOF_LEN] = unhex(parts[6]).try_into().unwrap();
            let pk = PublicKey::from(pk_bytes);
            let proof = Proof::from(proof_bytes);
            let expected = pk.verify(slot, &proof);
            assert_eq!(expected, Ok(proof.output()), "{name}");
            assert_eq!(verify_bytes(&pk_bytes, slot, &proof_bytes), expected, "{name}");
        }
    }

    #[test]
    fn verify_bytes_matches_known_answer_rejects() {
        let cases = include_str!("../../tests/lean_vrf/known_answer_rejects.hex");
        assert_eq!(cases.lines().count(), 11);
        for line in cases.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let name = parts[0];
            let pk_bytes: [u8; PUBLIC_KEY_LEN] = unhex(parts[1]).try_into().unwrap();
            let slot: u64 = parts[2].parse().unwrap();
            let proof_bytes: [u8; PROOF_LEN] = unhex(parts[3]).try_into().unwrap();
            let pk = PublicKey::from(pk_bytes);
            let proof = Proof::from(proof_bytes);
            let expected = pk.verify(slot, &proof);
            assert_eq!(expected, Err(Error::VrfVerificationFailed { slot }), "{name}");
            assert_eq!(verify_bytes(&pk_bytes, slot, &proof_bytes), expected, "{name}");
        }
    }
}

#[cfg(feature = "gpu")]
pub use crate::GpuKeygen;
#[cfg(feature = "std")]
pub use proving::SecretKey;

#[cfg(feature = "std")]
mod proving {
    use core::ops::{Range, RangeInclusive};

    use zeroize::Zeroizing;

    use super::{
        LEAF_INPUT_LEN, NODE_INPUT_LEN, Proof, PublicKey, SECRET_INPUT_LEN, Seed, Slot, TREE_DEPTH,
        VALUE_LEN, VRF_LEAF_DOMAIN, VRF_SECRET_DOMAIN, VRF_SURROGATE_DOMAIN, Value, shake40,
    };
    use crate::keccak::{shake256_many, wipe};
    #[cfg(feature = "gpu")]
    use crate::keygen::BatchProgress;
    use crate::keygen::par_fill_chunks;
    use crate::{Error, KeygenOptions};

    /// Height of the subtree one secret batch covers: `2^SECRET_BATCH_LOG` = 1,024 secrets.
    const SECRET_BATCH_LOG: usize = 10;

    /// `2^CHUNK_LOG` is the least number of slots hashed together per work unit.
    const CHUNK_LOG: usize = 16;

    /// A leanVRF secret key holding its 32-byte seed, inclusive slot range, and cached upper tree.
    ///
    /// Caches one layer of about `sqrt(R)` nodes for a range of `R` slots and all levels above it.
    /// Dropping wipes the seed, best effort.
    #[derive(Clone)]
    pub struct SecretKey {
        seed: Seed,
        /// The range of covered slots, end exclusive.
        slots: Range<u64>,
        /// Height of the cached layer.
        level: usize,
        /// Levels from the cached layer up to the root (left-to-right nodes covering `slots`).
        upper: Vec<Vec<Value>>,
    }

    impl Drop for SecretKey {
        fn drop(&mut self) {
            wipe(&mut self.seed);
        }
    }

    impl core::fmt::Debug for SecretKey {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("SecretKey")
                .field("slots", &self.slots())
                .field("public_key", &self.public_key())
                .finish_non_exhaustive()
        }
    }

    impl SecretKey {
        /// Derives a key over `slots` (inclusive) from its 32-byte seed.
        ///
        /// Pass `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key
        /// whose root depends on the range. Never reuse one seed with two different slot ranges.
        /// Building hashes every slot of the range once (in parallel across CPU cores when large):
        /// save its cache via [`Self::cache_to_bytes`] and reload it with
        /// [`Self::from_cache_bytes`].
        ///
        /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
        /// longer needed.
        ///
        /// # Errors
        ///
        /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty.
        pub fn from_seed(seed: &Seed, slots: RangeInclusive<Slot>) -> Result<Self, Error> {
            Self::from_seed_with_options(seed, slots, KeygenOptions::new())
        }

        /// Derives a key over `slots` (inclusive) from its 32-byte seed using custom
        /// [`KeygenOptions`] (thread count, cooperative cancellation, and/or calling-thread
        /// progress callback).
        ///
        /// Pass `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key
        /// whose root depends on the range. Never reuse one seed with two different slot ranges.
        ///
        /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
        /// longer needed.
        ///
        /// # Errors
        ///
        /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty, or [`Error::Cancelled`] if
        /// cancelled via [`KeygenOptions::with_cancel`] or [`KeygenOptions::with_cancel_check`].
        pub fn from_seed_with_options(
            seed: &Seed,
            slots: RangeInclusive<Slot>,
            mut options: KeygenOptions<'_>,
        ) -> Result<Self, Error> {
            let Some(range) = span(&slots) else {
                return Err(Error::InvalidVrfRange {
                    first: *slots.start(),
                    last: *slots.end(),
                });
            };
            options.check_cancelled()?;
            let (level, first, last) = layer(&range);
            let count = (last + 1 - first) as usize;
            // A chunk of cached nodes at a time, so batched SHAKE256 fills SIMD lanes.
            let chunk = (1usize << CHUNK_LOG >> level).max(1);
            let mut cache = vec![[0u8; VALUE_LEN]; count];
            let range_ref = &range;
            let mut progress = par_fill_chunks(&mut cache, chunk, options, |chunk_idx, dst| {
                let j = first + (chunk_idx * chunk) as u64;
                let below = j << level..(j + dst.len() as u64) << level;
                let (_, mut levels) = subtrees(seed, range_ref, below, level);
                dst.copy_from_slice(&levels.pop().expect("a subtree has a top level"));
            })?;
            progress.check_cancelled()?;
            let key = Self::cached(*seed, range, level, cache);
            progress.finish()?;
            Ok(key)
        }

        /// Derives a key over `slots` (inclusive) from its 32-byte seed using the GPU for full
        /// cached subtrees when `slots` spans enough slots to benefit from GPU execution.
        ///
        /// Produces the exact same public key and cache bytes as [`Self::from_seed`]. Pass
        /// `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key whose
        /// root depends on the range. Never reuse one seed with two different slot ranges.
        ///
        /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
        /// longer needed.
        ///
        /// # Errors
        ///
        /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty, or [`Error::Gpu`] if GPU
        /// execution fails.
        #[cfg(feature = "gpu")]
        pub fn from_seed_gpu(
            gpu: &crate::GpuKeygen,
            seed: &Seed,
            slots: RangeInclusive<Slot>,
        ) -> Result<Self, Error> {
            Self::from_seed_gpu_with_options(gpu, seed, slots, KeygenOptions::new())
        }

        /// Derives a key over `slots` (inclusive) on the GPU using custom [`KeygenOptions`]
        /// (cooperative cancellation and/or calling-thread progress callback checked between GPU
        /// batches; `with_threads` applies only if a small range falls back to CPU).
        ///
        /// Pass `0..=Slot::MAX` for the full `2^32`-slot tree; smaller ranges build a pruned key
        /// whose root depends on the range. Never reuse one seed with two different slot ranges.
        ///
        /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
        /// longer needed.
        ///
        /// # Errors
        ///
        /// Fails with [`Error::InvalidVrfRange`] if `slots` is empty, [`Error::Cancelled`] if
        /// cancelled via [`KeygenOptions::with_cancel`] or [`KeygenOptions::with_cancel_check`],
        /// or [`Error::Gpu`] if GPU execution fails.
        #[cfg(feature = "gpu")]
        pub fn from_seed_gpu_with_options(
            gpu: &crate::GpuKeygen,
            seed: &Seed,
            slots: RangeInclusive<Slot>,
            mut options: KeygenOptions<'_>,
        ) -> Result<Self, Error> {
            let Some(range) = span(&slots) else {
                return Err(Error::InvalidVrfRange {
                    first: *slots.start(),
                    last: *slots.end(),
                });
            };
            options.check_cancelled()?;
            let (level, first, last) = layer(&range);
            // When `level < SECRET_BATCH_LOG` (range <= 2^18 slots), each cached node is smaller
            // than one 1,024-slot secret batch and CPU construction already finishes in
            // milliseconds.
            if level < SECRET_BATCH_LOG {
                return Self::from_seed_with_options(seed, slots, options);
            }

            let end = last + 1;
            let count = (end - first) as usize;
            let mut progress = BatchProgress::new(count as u64, options)?;

            // A cached node `j` contains no surrogates iff `[j << level, (j + 1) << level)` lies
            // wholly inside `range`. Only the first and last cached nodes can be partial.
            let left_partial = (first << level) < range.start;
            let right_partial = ((last + 1) << level) > range.end;
            let full_first = first + u64::from(left_partial);
            let full_end = end - u64::from(right_partial);

            let mut cache = vec![[0u8; VALUE_LEN]; count];

            let compute_cpu_node = |j: u64| -> Value {
                let below = j << level..(j + 1) << level;
                let (_secs, mut levels) = subtrees(seed, &range, below, level);
                levels.pop().expect("a subtree has a top level")[0]
            };
            if left_partial {
                progress.check_cancelled()?;
                cache[0] = compute_cpu_node(first);
                progress.advance(1)?;
            }

            if full_first < full_end {
                let full_count = (full_end - full_first) as usize;
                let fold_steps = level - SECRET_BATCH_LOG;
                debug_assert!(fold_steps <= 6);
                let dst_start = (full_first - first) as usize;
                let gpu_nodes = gpu.compute_vrf_cached_level(
                    seed,
                    full_first,
                    full_count,
                    fold_steps,
                    &mut progress,
                    dst_start as u64,
                )?;
                cache[dst_start..dst_start + full_count].copy_from_slice(&gpu_nodes);
            }

            if right_partial && last > first {
                progress.check_cancelled()?;
                cache[count - 1] = compute_cpu_node(last);
            }

            progress.check_cancelled()?;
            let key = Self::cached(*seed, range, level, cache);
            progress.into_final().finish()?;
            Ok(key)
        }

        /// Rebuilds a key from its 32-byte seed, authentic 40-byte public key (root), and cache
        /// bytes from [`Self::cache_to_bytes`], without hashing the slot range.
        ///
        /// The caller retains ownership of `seed` and is responsible for zeroizing it when no
        /// longer needed.
        ///
        /// # Errors
        ///
        /// Fails with [`Error::InvalidCache`] if the cache is malformed or does not lead to
        /// `public_key`.
        pub fn from_cache_bytes(
            seed: &Seed,
            public_key: &PublicKey,
            bytes: &[u8],
        ) -> Result<Self, Error> {
            let parsed = (|| -> Option<Self> {
                let (first, rest) = bytes.split_first_chunk::<4>()?;
                let (last, nodes) = rest.split_first_chunk::<4>()?;
                let (first_slot, last_slot) =
                    (u32::from_le_bytes(*first), u32::from_le_bytes(*last));
                let slots = span(&(first_slot..=last_slot))?;
                let (level, first, last) = layer(&slots);
                let (nodes, []) = nodes.as_chunks::<VALUE_LEN>() else {
                    return None;
                };
                if nodes.len() != (last - first + 1) as usize {
                    return None;
                }
                let key = Self::cached(*seed, slots, level, nodes.to_vec());
                // The root pins the cached nodes, not where the range ends inside the first and
                // last cached subtrees: verify both boundary slots open under `public_key`.
                let opens = |slot: u32| {
                    key.prove(slot)
                        .is_ok_and(|proof| public_key.verify(slot.into(), &proof).is_ok())
                };
                (key.public_key() == *public_key && opens(first_slot) && opens(last_slot))
                    .then_some(key)
            })();
            parsed.ok_or(Error::InvalidCache)
        }

        /// Encodes the key as its 32-byte secret seed.
        #[must_use]
        pub fn to_bytes(&self) -> Seed {
            self.seed
        }

        /// Encodes the cache: the range's first and last slot (4 little-endian bytes each), then
        /// the cached layer (about `40 * sqrt(R)` bytes). Holds no secret material.
        #[must_use]
        pub fn cache_to_bytes(&self) -> Vec<u8> {
            let (first, last) = self.slots().into_inner();
            [
                &first.to_le_bytes(),
                &last.to_le_bytes(),
                self.upper[0].as_flattened(),
            ]
            .concat()
        }

        /// Returns the 40-byte VRF public key (root of the tree).
        #[must_use]
        pub fn public_key(&self) -> PublicKey {
            PublicKey::from(self.upper[TREE_DEPTH - self.level][0])
        }

        /// Returns the inclusive slot range covered by this key.
        #[must_use]
        pub fn slots(&self) -> RangeInclusive<Slot> {
            (self.slots.start as Slot)..=((self.slots.end - 1) as Slot)
        }

        /// Produces the 1,320-byte VRF proof for `slot` (its 40-byte secret plus 32 siblings).
        ///
        /// Rebuilds the slot's cached subtree in about `2 * sqrt(R)` permutations plus at most
        /// 302 permutations per secret batch in that subtree.
        ///
        /// # Errors
        ///
        /// Fails with [`Error::InvalidVrfSlot`] if `slot` is outside the key's range.
        pub fn prove(&self, slot: Slot) -> Result<Proof, Error> {
            if !self.slots.contains(&u64::from(slot)) {
                return Err(Error::InvalidVrfSlot { slot });
            }
            let (slot_u64, level) = (u64::from(slot), self.level);
            let below = (slot_u64 >> level) << level..((slot_u64 >> level) + 1) << level;
            let (secs, levels) = subtrees(&self.seed, &self.slots, below.clone(), level);
            let secret = secs[(slot_u64 - below.start) as usize];
            drop(secs);
            let mut path = [[0u8; VALUE_LEN]; TREE_DEPTH];
            for z in 0..TREE_DEPTH {
                let sibling = (slot_u64 >> z) ^ 1;
                path[z] = if z < level {
                    levels[z][(sibling - (below.start >> z)) as usize]
                } else {
                    self.node(z, sibling)
                };
            }
            Ok(Proof { secret, path })
        }

        fn cached(seed: Seed, slots: Range<u64>, level: usize, cache: Vec<Value>) -> Self {
            let mut key = Self {
                seed,
                slots,
                level,
                upper: vec![cache],
            };
            for z in level + 1..=TREE_DEPTH {
                let pairs: Vec<[u8; NODE_INPUT_LEN]> = (key.slots.start >> z
                    ..=(key.slots.end - 1) >> z)
                    .map(|j| {
                        concat::<NODE_INPUT_LEN>(&[
                            &key.node(z - 1, 2 * j),
                            &key.node(z - 1, 2 * j + 1),
                        ])
                    })
                    .collect();
                key.upper.push(shake40_each(&pairs));
            }
            key
        }

        fn node(&self, level: usize, index: u64) -> Value {
            if outside(&self.slots, level, index) {
                return surrogate(&self.seed, level, index);
            }
            self.upper[level - self.level][(index - (self.slots.start >> level)) as usize]
        }
    }

    /// Secrets of `below` and levels `0..=height` over them, with pruned nodes replaced by
    /// surrogates. Secrets are wrapped in [`Zeroizing`] so they wipe automatically on drop.
    fn subtrees(
        seed: &Seed,
        range: &Range<u64>,
        below: Range<u64>,
        height: usize,
    ) -> (Zeroizing<Vec<Value>>, Vec<Vec<Value>>) {
        let secs = secrets(seed, below.clone());
        let leaves: Zeroizing<Vec<[u8; LEAF_INPUT_LEN]>> = Zeroizing::new(
            below
                .clone()
                .zip(secs.iter())
                .map(|(i, secret)| {
                    concat::<LEAF_INPUT_LEN>(&[VRF_LEAF_DOMAIN, secret, &i.to_le_bytes()])
                })
                .collect(),
        );
        let mut levels = vec![shake40_each(&leaves)];
        drop(leaves);
        for z in 0..=height {
            if z > 0 {
                levels.push(shake40_each(
                    levels[z - 1].as_flattened().as_chunks::<NODE_INPUT_LEN>().0,
                ));
            }
            for (j, value) in (below.start >> z..).zip(&mut levels[z]) {
                if outside(range, z, j) {
                    *value = surrogate(seed, z, j);
                }
            }
        }
        (secs, levels)
    }

    /// Whether the subtree at `(level, index)` holds no slot of `range`.
    fn outside(range: &Range<u64>, level: usize, index: u64) -> bool {
        let below = index << level..(index + 1) << level;
        below.end <= range.start || below.start >= range.end
    }

    fn surrogate(seed: &Seed, level: usize, index: u64) -> Value {
        shake40(&[
            VRF_SURROGATE_DOMAIN,
            seed,
            &index.to_le_bytes(),
            &[level as u8],
        ])
    }

    /// Secrets for non-empty `slots`, squeezing each covering 1024-slot batch in lockstep.
    fn secrets(seed: &Seed, slots: Range<u64>) -> Zeroizing<Vec<Value>> {
        let batches = slots.start >> SECRET_BATCH_LOG..((slots.end - 1) >> SECRET_BATCH_LOG) + 1;
        let per_batch = if batches.end - batches.start > 1 {
            1 << SECRET_BATCH_LOG
        } else {
            (slots.end - (batches.start << SECRET_BATCH_LOG)) as usize
        };
        let len = VALUE_LEN * per_batch;
        let mut inputs = Zeroizing::new(Vec::with_capacity(
            (batches.end - batches.start) as usize * SECRET_INPUT_LEN,
        ));
        for b in batches.clone() {
            inputs.extend_from_slice(VRF_SECRET_DOMAIN);
            inputs.extend_from_slice(seed);
            inputs.extend_from_slice(&b.to_le_bytes());
        }
        let mut stream = Zeroizing::new(vec![0u8; (batches.end - batches.start) as usize * len]);
        shake256_many(&inputs, SECRET_INPUT_LEN, &mut stream, len);
        drop(inputs);
        let values = stream.as_chunks::<VALUE_LEN>().0;
        Zeroizing::new(
            slots
                .map(|s| {
                    let batch = (s >> SECRET_BATCH_LOG) - batches.start;
                    values[batch as usize * per_batch + (s % (1 << SECRET_BATCH_LOG)) as usize]
                })
                .collect(),
        )
    }

    fn shake40_each<const N: usize>(inputs: &[[u8; N]]) -> Vec<Value> {
        let mut out = vec![[0u8; VALUE_LEN]; inputs.len()];
        shake256_many(
            inputs.as_flattened(),
            N,
            out.as_flattened_mut(),
            VALUE_LEN,
        );
        out
    }

    fn concat<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
        let mut out = [0u8; N];
        let mut at = 0;
        for part in parts {
            out[at..at + part.len()].copy_from_slice(part);
            at += part.len();
        }
        debug_assert_eq!(at, N);
        out
    }

    fn span(slots: &RangeInclusive<Slot>) -> Option<Range<u64>> {
        (!slots.is_empty()).then(|| u64::from(*slots.start())..u64::from(*slots.end()) + 1)
    }

    /// Cached layer height (~half the range's subtree height) and first/last node indices.
    fn layer(slots: &Range<u64>) -> (usize, u64, u64) {
        let level = (slots.end - slots.start)
            .next_power_of_two()
            .ilog2()
            .div_ceil(2) as usize;
        (level, slots.start >> level, (slots.end - 1) >> level)
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use std::cell::RefCell;
    use std::ops::{Range, RangeInclusive};

    use super::{SecretKey, TREE_DEPTH, Value};
    use crate::Error;
    use crate::keccak::{hash, shake256};

    const HIGH: u32 = u32::MAX - 2999;

    const RANGES: [RangeInclusive<u32>; 9] = [
        0..=0,
        0..=1023,
        5..=5,
        3..=999,
        700..=1700,
        1023..=1024,
        (1 << 31) - 3..=(1 << 31) + 2,
        HIGH..=HIGH + 1999,
        u32::MAX - 4..=u32::MAX,
    ];

    const ROOTS: [&str; 9] = [
        "b21394cc8ae2c395cfbb6a4e95b0797eff67b7f9bf9cfb400690aae48cbd52c1584aae4ae3b0e691",
        "c1ca81441b463b03d6f9ab54e692637c18279265b9bc3ce03f40a63e4c63d347c1db9b425108149f",
        "ac5340712811b71e34e47adf17e4a65706451bccfd2a52efd5a6d91933b773b68ae3e9dbdc39cf54",
        "609a86e82fa32c4359b418c3d510a9c514e56efe3c0ec4b4c633985d838e5851f6f71f9f26202b38",
        "a15bca7202a459294a7bd73941849ff98b6535bcd60c9432a396ecb760ce13babea6b0c0f38a1eef",
        "2ee5c79df70d71f385d5d79a3736420c02d2dcb26b8f2724806d3837ddc4df028726d0db25c03f4b",
        "6405e59729dec5164b0e05beff7045899cf075a9b11331203621f67cb19f77964edea0bd16dc9d75",
        "b7b1e30a1687181181e8439646d1c5abcfd85d1e9cb0e34c7eff9238d1bc859bcc8c4abcc8b4c60f",
        "295413220c0280a4d38e9e5ce22a6ca0ab81bb3c3d4aea5350194657fdadd68b3ee5a7c405698b1a",
    ];

    fn seed() -> [u8; 32] {
        hash(b"leanxmss vrf test")
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    /// The tree as `doc/lean_vrf/main.tex` defines it, one hash at a time.
    struct Spec {
        seed: [u8; 32],
        slots: Range<u64>,
        batch: RefCell<(u64, Vec<u8>)>,
    }

    impl Spec {
        fn new(seed: [u8; 32], slots: RangeInclusive<u32>) -> Self {
            let slots = u64::from(*slots.start())..u64::from(*slots.end()) + 1;
            Self {
                seed,
                slots,
                batch: RefCell::new((u64::MAX, Vec::new())),
            }
        }

        fn shake40(parts: &[&[u8]]) -> Value {
            let mut out = [0u8; 40];
            shake256(parts, &mut out);
            out
        }

        fn secret(&self, slot: u64) -> Value {
            let mut batch = self.batch.borrow_mut();
            if batch.0 != slot / 1024 {
                let mut bytes = vec![0u8; 1024 * 40];
                shake256(
                    &[b"VRF_SECRET", &self.seed, &(slot / 1024).to_le_bytes()],
                    &mut bytes,
                );
                *batch = (slot / 1024, bytes);
            }
            batch.1[40 * (slot % 1024) as usize..][..40]
                .try_into()
                .unwrap()
        }

        fn node(&self, height: usize, index: u64) -> Value {
            let below = index << height..(index + 1) << height;
            if below.end <= self.slots.start || below.start >= self.slots.end {
                return Self::shake40(&[
                    b"VRF_SURROGATE",
                    &self.seed,
                    &index.to_le_bytes(),
                    &[height as u8],
                ]);
            }
            if height == 0 {
                return Self::shake40(&[b"VRF_LEAF", &self.secret(index), &index.to_le_bytes()]);
            }
            Self::shake40(&[
                &self.node(height - 1, 2 * index),
                &self.node(height - 1, 2 * index + 1),
            ])
        }
    }

    #[test]
    fn vrf_ranges_match_spec_and_pinned_roots() {
        assert_eq!(
            seed(),
            [
                0xae, 0x8a, 0xd4, 0x09, 0x1d, 0xca, 0x43, 0x64, 0x1a, 0x47, 0xec, 0xcc, 0x40, 0x10,
                0xf7, 0xf8, 0x4a, 0x6e, 0x9c, 0x8f, 0x2d, 0xf7, 0xf4, 0xee, 0x92, 0x96, 0x38, 0xeb,
                0xfc, 0xfa, 0xd0, 0x26,
            ]
        );
        for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
            let key = SecretKey::from_seed(&seed(), slots.clone()).unwrap();
            let pk = key.public_key();
            let spec = Spec::new(seed(), slots.clone());
            assert_eq!(pk.to_bytes(), spec.node(TREE_DEPTH, 0), "{slots:?}");
            assert_eq!(hex(&pk.to_bytes()), expected, "{slots:?}");
            assert_eq!(key.slots(), slots);
            for slot in slots.clone() {
                let proof = key.prove(slot).unwrap();
                assert_eq!(proof.output(), spec.secret(slot.into()), "{slots:?}, slot {slot}");
                let output = pk.verify(slot.into(), &proof).unwrap();
                assert_eq!(output, proof.output());
            }
            let (before, after) = (slots.start().wrapping_sub(1), slots.end().wrapping_add(1));
            assert_eq!(
                key.prove(before).unwrap_err(),
                Error::InvalidVrfSlot { slot: before }
            );
            assert_eq!(
                key.prove(after).unwrap_err(),
                Error::InvalidVrfSlot { slot: after }
            );
        }
    }

    #[test]
    fn vrf_many_cached_nodes_matches_spec() {
        let slots = 12_345..=162_344;
        let key = SecretKey::from_seed(&seed(), slots.clone()).unwrap();
        assert_eq!(
            key.public_key().to_bytes(),
            Spec::new(seed(), slots).node(TREE_DEPTH, 0)
        );
    }

    #[test]
    fn cancel_before_upper_tree_folding_aborts_vrf_keygen() {
        let mut checks = 0usize;
        let mut saw_final = false;
        let opts = crate::KeygenOptions::new()
            .with_threads(core::num::NonZeroUsize::new(1).unwrap())
            .with_cancel_check(|| {
                checks += 1;
                // Call 1 is preflight; call 2 is the pre-folding check after the single chunk.
                checks >= 2
            })
            .with_progress(|done, total| {
                if done == total {
                    saw_final = true;
                }
            });
        let err = SecretKey::from_seed_with_options(&seed(), 0..=15, opts).unwrap_err();
        assert_eq!(err, Error::Cancelled);
        assert_eq!(checks, 2);
        assert!(!saw_final);
    }
}
