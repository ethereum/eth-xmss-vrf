//! WOTS+C one-time signatures: `v = 80` hash chains of `w - 1 = 3` steps with a target-sum code
//! (`T = 160`) in place of a Winternitz checksum.
//!
//! The message digest for leaf `e` is `Keccak256(R | P | root | FRAME | M | BE32(e))`, whose first
//! `n = 20` bytes are read as `v = 80` base-4 digits (MSB first). It is a valid codeword when the
//! digits sum to `T = 160`. Signing grinds `R = R_0 + c` until a codeword is found.

use super::hash::{
    ADRS_CHAIN, ADRS_WOTS_PK, Adrs, Digest, N, PUBLIC_PARAM_LEN, PublicParam, adrs, frame, th,
    th_digests,
};
#[cfg(feature = "std")]
use super::hash::{ADRS_WOTS_PRF, PREFIX_LEN, secrets, truncate};
use super::{
    CHAIN_LEN, LEAF_INDEX_SIZE, LeafIndex, MESSAGE_LEN, Message, RANDOMIZER_LEN, Randomizer,
    TARGET_SUM, V, W,
};
#[cfg(feature = "std")]
use super::Seed;
use crate::keccak_hash::{Hash, RATE, hash};
#[cfg(feature = "std")]
use crate::keccak_hash::{OUT_LEN, hash_many};

/// Domain context string: `leanXMSS:160-v1` padded with 3 zero bytes (18 bytes).
pub const CONTEXT: [u8; 18] = *b"leanXMSS:160-v1\0\0\0";
/// FIPS 205 pure-mode framing: `0x00 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = frame(&CONTEXT);
/// Byte length of the message digest input `R | P | root | FRAME | M | BE32(e)` (124 bytes < 136).
pub const DIGEST_INPUT_LEN: usize =
    RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE;
const _: () = assert!(DIGEST_INPUT_LEN == 124 && DIGEST_INPUT_LEN < RATE);

/// Derives the `v` WOTS chain secrets for leaf `e` directly into `out` (caller wipes `out`).
#[cfg(feature = "std")]
pub(crate) fn wots_secrets(pp: &PublicParam, seed: &Seed, e: LeafIndex, out: &mut [Digest; V]) {
    secrets(pp, seed, &adrs(ADRS_WOTS_PRF, e, 0, 0), out);
}

/// One step of chain `i` for leaf `e`, from position `j` to `j + 1`.
pub fn chain_step(pp: &PublicParam, e: LeafIndex, i: usize, j: usize, value: &Digest) -> Digest {
    th(pp, &chain_adrs(e, i, j), value)
}

/// Walks `steps` steps of chain `i` for leaf `e`, starting at position `start`.
pub fn chain(
    pp: &PublicParam,
    e: LeafIndex,
    i: usize,
    start: usize,
    steps: usize,
    mut value: Digest,
) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    for j in start..start + steps {
        value = chain_step(pp, e, i, j, &value);
    }
    value
}

/// Address of chain `i`, step `j` for leaf `e`.
pub fn chain_adrs(e: LeafIndex, i: usize, j: usize) -> Adrs {
    adrs(ADRS_CHAIN, e, i as u32, j as u32)
}

/// Address of leaf `e`'s WOTS public key compression.
pub fn wots_pk_adrs(e: LeafIndex) -> Adrs {
    adrs(ADRS_WOTS_PK, e, 0, 0)
}

/// Compresses the `v` WOTS chain ends into leaf `e`'s Merkle leaf digest.
pub fn wots_pk(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &wots_pk_adrs(e), ends)
}

/// Builds the 124-byte message digest input `R | P | root | FRAME | M | BE32(e)`.
pub fn digest_input(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0u8; DIGEST_INPUT_LEN];
    let parts: [&[u8]; 6] = [randomizer, pp, root, &FRAME, message, &e.to_be_bytes()];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    out
}

/// Message digest `Keccak256(R | P | root | FRAME | M | BE32(e))`.
pub fn message_digest(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> Hash {
    hash(&digest_input(randomizer, pp, root, e, message))
}

/// Adds `offset` to the 160-bit big-endian randomizer `base` modulo `2^160`.
pub(crate) fn randomizer_plus(base: &Randomizer, offset: u64) -> Randomizer {
    let high_bytes: [u8; 4] = base[..4].try_into().unwrap();
    let low_bytes: [u8; 16] = base[4..].try_into().unwrap();
    let (low, carry) = u128::from_be_bytes(low_bytes).overflowing_add(u128::from(offset));
    let high = u32::from_be_bytes(high_bytes).wrapping_add(u32::from(carry));

    let mut out = [0u8; RANDOMIZER_LEN];
    out[..4].copy_from_slice(&high.to_be_bytes());
    out[4..].copy_from_slice(&low.to_be_bytes());
    out
}
const _: () = assert!(RANDOMIZER_LEN == 4 + 16);

/// Extracts the `v = 80` base-4 digits from the first 20 bytes of `digest` (MSB first).
pub fn digits(digest: &Hash) -> [u8; V] {
    const _: () = assert!(W == 2);
    core::array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// Returns the digits of `digest` if they sum to `TARGET_SUM`, else `None`.
pub fn codeword(digest: &Hash) -> Option<[u8; V]> {
    let x = digits(digest);
    let sum: usize = x.iter().map(|&d| usize::from(d)).sum();
    (sum == TARGET_SUM).then_some(x)
}

/// `Ots.leaf`: recovers the WOTS Merkle leaf from a signature, or `None` if not a codeword.
pub fn wots_leaf(
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
    randomizer: &Randomizer,
    values: &[Digest; V],
) -> Option<Digest> {
    let x = codeword(&message_digest(randomizer, pp, root, e, message))?;
    Some(wots_pk(pp, e, &chain_ends(pp, e, &x, values)))
}

/// Completes each WOTS chain from position `x[i]` to the end (`CHAIN_LEN - 1`).
///
/// Under `std`, batches active chains on the stack through SIMD `hash_many` with zero heap
/// allocation; under `no_std`, walks each chain with the scalar [`chain`] loop.
pub fn chain_ends(
    pp: &PublicParam,
    e: LeafIndex,
    x: &[u8; V],
    values: &[Digest; V],
) -> [Digest; V] {
    #[cfg(feature = "std")]
    {
        const INPUT_LEN: usize = PREFIX_LEN + N;
        let mut ends = *values;
        let mut active = [0usize; V];
        let mut inputs = [[0u8; INPUT_LEN]; V];
        let mut digests = [[0u8; OUT_LEN]; V];

        for step in 0..CHAIN_LEN - 1 {
            let mut count = 0;
            for i in 0..V {
                if usize::from(x[i]) <= step {
                    active[count] = i;
                    let buf = &mut inputs[count];
                    buf[..PUBLIC_PARAM_LEN].copy_from_slice(pp);
                    buf[PUBLIC_PARAM_LEN..PREFIX_LEN].copy_from_slice(&chain_adrs(e, i, step));
                    buf[PREFIX_LEN..].copy_from_slice(&ends[i]);
                    count += 1;
                }
            }
            hash_many(
                inputs[..count].as_flattened(),
                INPUT_LEN,
                digests[..count].as_flattened_mut(),
            );
            for k in 0..count {
                ends[active[k]] = truncate(digests[k]);
            }
        }
        ends
    }
    #[cfg(not(feature = "std"))]
    {
        core::array::from_fn(|i| {
            let start = usize::from(x[i]);
            let steps = (CHAIN_LEN - 1).saturating_sub(start);
            chain(pp, e, i, start, steps, values[i])
        })
    }
}

#[cfg(feature = "std")]
pub use signing::wots_sign;
#[cfg(feature = "std")]
pub(crate) use signing::wots_public_leaves;
#[cfg(all(test, feature = "std"))]
pub(crate) use signing::wots_open;

#[cfg(feature = "std")]
mod signing {
    use super::super::hash::{SkPrf, first_randomizer, th_many};
    use super::super::{MAX_RANDOMIZER_TRIALS, SEED_LEN};
    use super::*;
    use crate::keccak_hash::{shake256_many, wipe};

    /// Candidate randomizers hashed per SIMD batch while grinding.
    pub(super) const GRIND_BATCH: usize = 64;

    /// Finds the smallest `c < MAX_RANDOMIZER_TRIALS` such that `base + c` produces a valid codeword.
    pub(super) fn least_trial(
        template: &[u8; DIGEST_INPUT_LEN],
        base: &Randomizer,
    ) -> Option<(u64, [u8; V])> {
        let mut batch_inputs = [*template; GRIND_BATCH];
        let mut batch_digests = [[0u8; OUT_LEN]; GRIND_BATCH];

        let mut first = 0u64;
        while first < MAX_RANDOMIZER_TRIALS {
            let count = (MAX_RANDOMIZER_TRIALS - first).min(GRIND_BATCH as u64) as usize;
            for (i, input) in batch_inputs[..count].iter_mut().enumerate() {
                input[..RANDOMIZER_LEN].copy_from_slice(&randomizer_plus(base, first + i as u64));
            }
            hash_many(
                batch_inputs[..count].as_flattened(),
                DIGEST_INPUT_LEN,
                batch_digests[..count].as_flattened_mut(),
            );
            for (i, digest) in batch_digests[..count].iter().enumerate() {
                if let Some(x) = codeword(digest) {
                    return Some((first + i as u64, x));
                }
            }
            first += count as u64;
        }
        None
    }

    /// Opens each WOTS chain of leaf `e` to position `x[i]`, wiping the secret chain starts.
    pub(crate) fn wots_open(
        pp: &PublicParam,
        seed: &Seed,
        e: LeafIndex,
        x: &[u8; V],
    ) -> [Digest; V] {
        let mut chain_starts = [[0u8; N]; V];
        wots_secrets(pp, seed, e, &mut chain_starts);
        let opened =
            core::array::from_fn(|i| chain(pp, e, i, 0, usize::from(x[i]), chain_starts[i]));
        wipe(&mut chain_starts);
        opened
    }

    /// `Ots.sign`: grinds the deterministic randomizer `R_0 + c` and opens the WOTS chains.
    pub fn wots_sign(
        pp: &PublicParam,
        root: &Digest,
        seed: &Seed,
        sk_prf: &SkPrf,
        e: LeafIndex,
        message: &Message,
    ) -> Option<(Randomizer, [Digest; V])> {
        let base = first_randomizer(sk_prf, pp, e, message);
        let template = digest_input(&[0; RANDOMIZER_LEN], pp, root, e, message);
        let (c, x) = least_trial(&template, &base)?;
        Some((randomizer_plus(&base, c), wots_open(pp, seed, e, &x)))
    }

    /// Computes `n` consecutive WOTS Merkle leaves starting at `first`, batching secret derivation,
    /// chain steps, and public key compression across all `n` leaves.
    pub(crate) fn wots_public_leaves(
        pp: &PublicParam,
        seed: &Seed,
        first: LeafIndex,
        n: usize,
    ) -> Vec<Digest> {
        let mut values = wots_secrets_many(pp, seed, first, n);
        for step in 0..CHAIN_LEN - 1 {
            let inputs = values.iter().enumerate().map(|(idx, &val)| {
                let leaf = first + (idx / V) as u32;
                let chain_idx = idx % V;
                (chain_adrs(leaf, chain_idx, step), [val])
            });
            let next = th_many(pp, inputs);
            wipe(&mut values);
            values = next;
        }

        let pk_inputs = values
            .as_chunks::<V>()
            .0
            .iter()
            .enumerate()
            .map(|(k, &ends)| (wots_pk_adrs(first + k as u32), ends));
        let leaves = th_many(pp, pk_inputs);
        wipe(&mut values);
        leaves
    }

    fn wots_secrets_many(
        pp: &PublicParam,
        seed: &Seed,
        first: LeafIndex,
        n: usize,
    ) -> Vec<Digest> {
        const INPUT_LEN: usize = PREFIX_LEN + SEED_LEN;
        let mut inputs = Vec::with_capacity(n * INPUT_LEN);
        for k in 0..n as u32 {
            inputs.extend_from_slice(pp);
            inputs.extend_from_slice(&adrs(ADRS_WOTS_PRF, first + k, 0, 0));
            inputs.extend_from_slice(seed);
        }
        let mut out = vec![[0u8; N]; n * V];
        shake256_many(&inputs, INPUT_LEN, out.as_flattened_mut(), V * N);
        wipe(&mut inputs);
        out
    }
}

#[cfg(all(test, feature = "std"))]
pub(crate) mod tests {
    use super::super::hash::{SkPrf, first_randomizer, key_values};
    use super::signing::{GRIND_BATCH, least_trial};
    use super::*;

    pub(crate) fn one_key_leaf(pp: &PublicParam, seed: &Seed, e: LeafIndex) -> Digest {
        let mut chain_starts = [[0; N]; V];
        wots_secrets(pp, seed, e, &mut chain_starts);
        let ends = core::array::from_fn(|i| chain(pp, e, i, 0, CHAIN_LEN - 1, chain_starts[i]));
        wots_pk(pp, e, &ends)
    }

    pub(crate) fn randomizer_of_sum(
        pp: &PublicParam,
        root: &Digest,
        e: LeafIndex,
        message: &Message,
        sum: usize,
    ) -> (Randomizer, [u8; V]) {
        for c in 0u64.. {
            let r = randomizer_plus(&[0; RANDOMIZER_LEN], c);
            let x = digits(&message_digest(&r, pp, root, e, message));
            if x.iter().map(|&d| usize::from(d)).sum::<usize>() == sum {
                return (r, x);
            }
        }
        unreachable!()
    }

    fn least_trial_key() -> (SkPrf, PublicParam, Digest, LeafIndex) {
        let (pp, sk_prf) = key_values(&[7; 32], &(0..=u32::MAX));
        (sk_prf, pp, [0x5a; N], 5)
    }

    fn least_trial_message(k: u32) -> Message {
        let mut message = [0; MESSAGE_LEN];
        message[..4].copy_from_slice(&k.to_le_bytes());
        message
    }

    #[test]
    fn sign_takes_the_least_trial() {
        let (sk_prf, pp, root, e) = least_trial_key();
        let message = least_trial_message(1716);
        let base = first_randomizer(&sk_prf, &pp, e, &message);
        let trial = |c: u64| {
            codeword(&message_digest(
                &randomizer_plus(&base, c),
                &pp,
                &root,
                e,
                &message,
            ))
        };
        let (least, x) = least_trial(
            &digest_input(&[0; RANDOMIZER_LEN], &pp, &root, e, &message),
            &base,
        )
        .unwrap();
        assert_eq!(trial(least), Some(x));
        assert!((0..least).all(|c| trial(c).is_none()));
        let batch_end = (least / GRIND_BATCH as u64 + 1) * GRIND_BATCH as u64;
        assert!(
            (least + 1..batch_end).any(|c| trial(c).is_some()),
            "two codewords in one batch"
        );
        assert_eq!(
            wots_sign(&pp, &root, &[7; 32], &sk_prf, e, &message)
                .unwrap()
                .0,
            randomizer_plus(&base, least)
        );
    }

    #[test]
    fn first_randomizer_binds_the_leaf_index() {
        let (sk_prf, pp, _, e) = least_trial_key();
        let message = least_trial_message(0);
        assert_ne!(
            first_randomizer(&sk_prf, &pp, e, &message),
            first_randomizer(&sk_prf, &pp, e + 1, &message)
        );
    }

    #[test]
    fn randomizer_plus_carries() {
        let mut base = [0xff; RANDOMIZER_LEN];
        let mut expected = [0; RANDOMIZER_LEN];
        expected[RANDOMIZER_LEN - 1] = 1;
        assert_eq!(randomizer_plus(&base, 2), expected);

        base[..4].copy_from_slice(&[0, 0, 0, 7]);
        let mut expected = [0; RANDOMIZER_LEN];
        expected[3] = 8;
        assert_eq!(randomizer_plus(&base, 1), expected);
    }

    #[test]
    fn batched_leaves_match_one_key() {
        let seed = [7; 32];
        let (pp, _) = key_values(&seed, &(0..=u32::MAX));
        for (first, n) in [(3, 1), (0x1_0005, 18), (u32::MAX - 4, 5)] {
            let leaves = wots_public_leaves(&pp, &seed, first, n);
            assert_eq!(leaves.len(), n);
            for (k, &leaf) in leaves.iter().enumerate() {
                let e = first + k as u32;
                assert_eq!(leaf, one_key_leaf(&pp, &seed, e), "key {e}");
            }
        }
    }
}
