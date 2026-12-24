use crate::unhex;
use eth_xmss_vrf::Error;
use eth_xmss_vrf::internals::*;
use eth_xmss_vrf::xmss::*;
use rand::{Rng, SeedableRng, rngs::StdRng};

fn test_message() -> Message {
    std::array::from_fn(|i| (i * 3 + 7) as u8)
}

fn pruned(seed: &Seed, b: u32) -> SecretKey {
    SecretKey::from_seed_pruned(*seed, b).unwrap()
}

/// `from_seed_pruned` matches the specification's test vectors: public keys for `b = 0, 1, 2`, and
/// a signature at leaf 3 for `b = 2`. `b = 33` fails.
#[test]
fn pruned_is_the_specifications_key() {
    let lines: Vec<Vec<u8>> = include_str!("spec.hex")
        .lines()
        .skip(1)
        .map(unhex)
        .collect();
    let seed: Seed = std::array::from_fn(|i| 0x80 + i as u8);
    for b in 0..3 {
        let sk = SecretKey::from_seed_pruned(seed, b).unwrap();
        assert_eq!(
            sk.public_key().to_bytes()[..],
            lines[b as usize][..],
            "b = {b}"
        );
        assert_eq!(sk.leaf_indices(), 0..=(1 << b) - 1);
    }
    let sk = SecretKey::from_seed_pruned(seed, 2).unwrap();
    let message: Message = lines[3][..].try_into().unwrap();
    let signature = sk.sign(&message, 3).unwrap();
    assert_eq!(signature.to_bytes()[..], lines[4][..]);
    sk.public_key().verify(&message, &signature).unwrap();
    assert_eq!(
        SecretKey::from_seed_pruned(seed, LOG_LIFETIME as u32 + 1).unwrap_err(),
        Error::InvalidPruning {
            b: LOG_LIFETIME as u32 + 1
        }
    );
    // `b = 11`, two nodes at the cached level. Checked against an independent implementation of the specification.
    let pk = pruned(&seed, 11).public_key().to_bytes();
    let pinned = "3c5d7a8eb0e41f036aed1ec76e185e723f21e830e9e506e18562281c6583b70c4f58673ca9ad16a4";
    assert_eq!(pk[..], unhex(pinned)[..]);
}

/// `signature` of `message` verifies under `pk`, and not when anything changes: its leaf index moved to a neighbour,
/// the message, one bit of the randomizer, of the first or the last chain value, of the first or the last path node, or
/// of the public key's parameter or the root's first or last byte.
fn verifies_and_binds(pk: &PublicKey, message: &Message, signature: &Signature) {
    let e = signature.leaf_index();
    assert!(pk.verify(message, signature).is_ok(), "at {e}");
    let mut bytes = signature.to_bytes();
    assert_eq!(Signature::from(bytes), *signature);
    bytes[..4].copy_from_slice(&(e ^ 1).to_be_bytes());
    assert!(pk.verify(message, &Signature::from(bytes)).is_err());
    let mut other_message = *message;
    other_message[0] ^= 1;
    assert!(pk.verify(&other_message, signature).is_err());
    let chains = 4 + RANDOMIZER_LEN;
    let path = SIGNATURE_LEN - LOG_LIFETIME * N;
    for at in [4, chains - 1, chains, path - 1, path, SIGNATURE_LEN - 1] {
        let mut bytes = signature.to_bytes();
        bytes[at] ^= 1;
        assert!(
            pk.verify(message, &Signature::from(bytes)).is_err(),
            "signature byte {at}"
        );
    }
    for at in [0, N, PUBLIC_KEY_LEN - 1] {
        let mut bytes = pk.to_bytes();
        bytes[at] ^= 1;
        assert!(
            PublicKey::from(bytes).verify(message, signature).is_err(),
            "public key byte {at}"
        );
    }
}

/// A pruned key signs at its first, middle and last leaf index, for `b` below, at and above the cached level.
#[test]
fn signatures_verify_and_bind() {
    let message = test_message();
    for b in [0, 1, 2, 10, 11] {
        let sk = pruned(&[b as u8; SEED_LEN], b);
        let last = (1 << b) - 1;
        for e in [0, last / 2, last] {
            let signature = sk.sign(&message, e).unwrap();
            assert_eq!(
                sk.sign(&message, e).unwrap(),
                signature,
                "signing is deterministic"
            );
            verifies_and_binds(&sk.public_key(), &message, &signature);
        }
    }
}

/// A key signs at no leaf index from `2^b` on.
#[test]
fn key_does_not_sign_outside_its_range() {
    let sk = pruned(&[0; SEED_LEN], 2);
    assert_eq!(
        sk.sign(&test_message(), 4),
        Err(Error::InvalidLeafIndex { leaf_index: 4 })
    );
}

/// One seed at two values of `b` gives two different keys: a signature of one doesn't verify under the other.
#[test]
fn keys_of_one_seed_have_their_own_parameters() {
    let (seed, message) = ([4; SEED_LEN], test_message());
    let (sk, other) = (pruned(&seed, 2), pruned(&seed, 3));
    let (pk, other_pk) = (sk.public_key(), other.public_key());
    let params: [PublicParam; 3] = [
        pk.to_bytes()[..N].try_into().unwrap(),
        other_pk.to_bytes()[..N].try_into().unwrap(),
        key_values(&seed, &(0..=LeafIndex::MAX)).0,
    ];
    assert!(params[0] != params[1] && params[0] != params[2] && params[1] != params[2]);
    assert_ne!(pk.to_bytes()[N..], other_pk.to_bytes()[N..]);
    let signature = sk.sign(&message, 3).unwrap();
    pk.verify(&message, &signature).unwrap();
    assert!(other_pk.verify(&message, &signature).is_err());
}

/// Public keys are ordered as their bytes, which order the claims of an aggregate: by `P`, then by the root.
#[test]
fn public_keys_are_ordered_as_their_bytes() {
    let key = |p: u8, root: u8| {
        PublicKey::from(std::array::from_fn(|i| if i < N { p } else { root }))
    };
    let keys = [key(1, 2), key(2, 1), key(1, 1), key(2, 2)];
    for a in &keys {
        for b in &keys {
            assert_eq!(a.cmp(b), a.to_bytes().cmp(&b.to_bytes()));
        }
    }
}

/// A key loaded from its cache signs like the original. A wrong cache is refused.
#[test]
fn cache_round_trip() {
    let seed = [2; SEED_LEN];
    let leaf_indices = 0..=4095;
    let sk = pruned(&seed, 12);
    assert_eq!(sk.leaf_indices(), leaf_indices);
    let pk = sk.public_key();
    let bytes = sk.cache_to_bytes();
    let loaded = SecretKey::from_cache_bytes(seed, &pk, &bytes).unwrap();
    assert_eq!(loaded.public_key(), pk);
    assert_eq!(loaded.leaf_indices(), leaf_indices);
    assert_eq!(loaded.cache_to_bytes(), bytes);
    for leaf_index in [0, 2047, 4095] {
        assert_eq!(
            loaded.sign(&test_message(), leaf_index).unwrap(),
            sk.sign(&test_message(), leaf_index).unwrap()
        );
    }
    for cut in [
        &bytes[1..],
        &bytes[8..],
        &bytes[..bytes.len() - 1],
        &bytes[..8],
        &bytes[..7],
        &[],
    ] {
        assert_eq!(
            SecretKey::from_cache_bytes(seed, &pk, cut).unwrap_err(),
            Error::InvalidCache
        );
    }
    // One node too many.
    let longer = [&bytes[..], &[0; N]].concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &longer).unwrap_err(),
        Error::InvalidCache
    );

    // One bit flipped in the leaf indices or in any of the four nodes.
    assert_eq!(bytes.len(), 8 + 4 * N);
    for at in [0, 1, 4, 5, 8, 8 + N, 8 + 2 * N, bytes.len() - 1] {
        let mut tampered = bytes.clone();
        tampered[at] ^= 1;
        assert_eq!(
            SecretKey::from_cache_bytes(seed, &pk, &tampered).unwrap_err(),
            Error::InvalidCache,
            "byte {at}"
        );
    }
    // Leaf indices that aren't `0..=2^b - 1`: `0..=2^13 - 2` (same number of one bits as `2^12 - 1`), swapped ends,
    // `0..=2^32 - 1`.
    let not_pruned = [
        &0u32.to_le_bytes()[..],
        &0x1FFEu32.to_le_bytes(),
        &bytes[8..],
    ]
    .concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &not_pruned).unwrap_err(),
        Error::InvalidCache
    );
    let swapped = [&bytes[4..8], &bytes[..4], &bytes[8..]].concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &swapped).unwrap_err(),
        Error::InvalidCache
    );
    let whole = [&0u32.to_le_bytes()[..], &u32::MAX.to_le_bytes(), &bytes[8..]].concat();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &pk, &whole).unwrap_err(),
        Error::InvalidCache
    );
    // Another key's cache.
    let other_pk = pruned(&[9; 32], 12).public_key();
    assert_eq!(
        SecretKey::from_cache_bytes(seed, &other_pk, &bytes).unwrap_err(),
        Error::InvalidCache
    );
}

/// The hash inputs byte by byte, from the layout alone, through `keccak256` directly: a chain step, a tree node, a
/// one-time public key and the message digest with its digits, then a whole verification of a signature, with the
/// key's derivation, the first randomizer and the revealed chain starts.
#[test]
fn hash_layout() {
    let pp: PublicParam = std::array::from_fn(|i| i as u8 + 1);
    let th = |input: &[u8]| -> Digest { hash(input)[..N].try_into().unwrap() };
    // `P | layer 0 | tree 0 | type | keypair | word2 | word3`, big endian.
    let prefix = |pp: &[u8], typ: u8, keypair: u32, word2: u32, word3: u32| {
        [
            pp,
            &[0; 9],
            &[typ],
            &keypair.to_be_bytes(),
            &word2.to_be_bytes(),
            &word3.to_be_bytes(),
        ]
        .concat()
    };
    assert_eq!(
        adrs(2, 0x0102_0304, 0x0506_0708, 0x090a_0b0c),
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    );

    let (e, value) = (0x89ab_cdef, [9u8; N]);
    let input = [prefix(&pp, 0, e, 17, 2), value.to_vec()].concat();
    assert_eq!(input.len(), 62);
    assert_eq!(chain_step(&pp, e, 17, 2, &value), th(&input));
    let steps = chain(&pp, e, 17, 1, 2, value);
    let one = th(&[prefix(&pp, 0, e, 17, 1), value.to_vec()].concat());
    assert_eq!(
        steps,
        th(&[prefix(&pp, 0, e, 17, 2), one.to_vec()].concat())
    );

    let (left, right) = ([3u8; N], [4u8; N]);
    let input = [
        prefix(&pp, 2, 0, 5, 0x0123_4567),
        left.to_vec(),
        right.to_vec(),
    ]
    .concat();
    assert_eq!(input.len(), 82);
    assert_eq!(node(&pp, 5, 0x0123_4567, &[left, right]), th(&input));

    let ends: [Digest; V] = std::array::from_fn(|i| [i as u8; N]);
    let input = [prefix(&pp, 1, e, 0, 0), ends.as_flattened().to_vec()].concat();
    assert_eq!(input.len(), 1642);
    assert_eq!(wots_pk(&pp, e, &ends), th(&input));

    let (r, root): (Randomizer, Digest) = ([0x11; N], [0x22; N]);
    let message: Message = std::array::from_fn(|i| i as u8);
    let context = b"leanXMSS:160-v1\0\0\0";
    let input = [
        &r[..],
        &pp,
        &root,
        &[0x00, 0x12],
        context,
        &message,
        &e.to_be_bytes(),
    ]
    .concat();
    assert_eq!(input.len(), 124);
    let digest = hash(&input);
    assert_eq!(message_digest(&r, &pp, &root, e, &message), digest);
    let msb_first: Vec<u8> = digest[..N]
        .iter()
        .flat_map(|b| [b >> 6, (b >> 4) & 3, (b >> 2) & 3, b & 3])
        .collect();
    assert_eq!(digits(&digest).to_vec(), msb_first);

    // A whole verification by the layout, with the key's derivation, its first randomizer and its revealed secrets.
    let seed = [6; SEED_LEN];
    let sk = pruned(&seed, 2);
    let (pk, leaf_index) = (sk.public_key().to_bytes(), 2u32);
    let bytes = sk.sign(&test_message(), leaf_index).unwrap().to_bytes();
    let (pp, root) = (&pk[..N], &pk[N..]);
    assert_eq!(bytes[..4], leaf_index.to_be_bytes());
    let shake = |parts: &[&[u8]], len: usize| {
        let mut out = vec![0; len];
        shake256(parts, &mut out);
        out
    };
    // `P | SK.prf`: SHAKE256 of `"leanXMSS" | 0^4 | BE32(first) | BE32(last)`, the `KEYS` address, then the seed.
    let block = [
        &b"leanXMSS"[..],
        &[0; 4],
        &0u32.to_be_bytes(),
        &3u32.to_be_bytes(),
    ]
    .concat();
    let keys = shake(&[&block, &prefix(pp, 9, 0, 0, 0)[N..], &seed], N + 32);
    assert_eq!(keys[..N], *pp);
    // `R = R_0 + i`, big endian, `R_0` the first `n` bytes of Keccak-256(SK.prf | P | FRAME | M | BE32(e)), `i < 2^32`.
    let r_0 = [
        &keys[N..],
        pp,
        &[0x00, 0x12],
        context,
        &test_message(),
        &leaf_index.to_be_bytes(),
    ]
    .concat();
    assert_eq!(r_0.len(), 116);
    let r_0 = hash(&r_0);
    let r = &bytes[4..4 + N];
    assert_eq!(r[..4], r_0[..4]);
    let r_lo = u128::from_be_bytes(r[4..].try_into().unwrap());
    let r_0_lo = u128::from_be_bytes(r_0[4..N].try_into().unwrap());
    assert!(r_lo.wrapping_sub(r_0_lo) < 1 << 32);

    let starts = shake(&[&prefix(pp, 5, leaf_index, 0, 0), &seed], V * N);
    let input = [
        r,
        pp,
        root,
        &[0x00, 0x12],
        context,
        &test_message(),
        &leaf_index.to_be_bytes(),
    ]
    .concat();
    let digest = hash(&input);
    let x: Vec<u32> = digest[..N]
        .iter()
        .flat_map(|b| [b >> 6, (b >> 4) & 3, (b >> 2) & 3, b & 3])
        .map(u32::from)
        .collect();
    assert_eq!(x.iter().sum::<u32>(), 160);

    let (chains, path) = bytes[4 + N..].split_at(V * N);
    let mut ends = Vec::with_capacity(V * N);
    for (i, value) in chains.as_chunks::<N>().0.iter().enumerate() {
        // A chain opened at digit 0 reveals its start.
        if x[i] == 0 {
            assert_eq!(value, &starts[i * N..][..N]);
        }
        let mut current = value.to_vec();
        for j in x[i]..3 {
            current = th(&[prefix(pp, 0, leaf_index, i as u32, j), current].concat()).to_vec();
        }
        ends.extend_from_slice(&current);
    }

    let mut current = th(&[prefix(pp, 1, leaf_index, 0, 0), ends].concat());
    for (step, sibling) in path.as_chunks::<N>().0.iter().enumerate() {
        let z = step as u32 + 1;
        let idx = u64::from(leaf_index) >> step;
        let pair = if idx & 1 == 0 {
            [&current[..], sibling].concat()
        } else {
            [sibling, &current[..]].concat()
        };
        current = th(&[prefix(pp, 2, 0, z, (idx >> 1) as u32), pair].concat());
    }
    assert_eq!(current, root);
}

/// Detect changes to the encoding predicate through its grinding cost.
#[test]
#[ignore]
fn encoding_grinding_bits() {
    let n = 1 << 26;
    let mut rng = StdRng::seed_from_u64(0);
    let hits = (0..n).filter(|_| codeword(&rng.random()).is_some()).count();
    let bits = (n as f64 / hits as f64).log2();
    println!("Average grinding bits: {bits:.1}");
    assert!(
        (15.9..16.9).contains(&bits),
        "grinding cost moved: {bits:.2} bits"
    );
}
