//! Known-answer tests from the reference implementation (<https://github.com/ethereum/lean-xmss-specs>),
//! stored in `tests/lean_xmss/reference.hex`.

use crate::unhex;
use eth_xmss_vrf::internals::{N, RANDOMIZER_LEN, V, key_values, wots_sign};
use eth_xmss_vrf::xmss::{LeafIndex, Message, PublicKey, SEED_LEN, SecretKey, Signature};

struct Case {
    name: String,
    accept: bool,
    fields: [Vec<u8>; 3],
}

fn cases() -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    for line in include_str!("reference.hex")
        .lines()
        .filter(|l| !l.starts_with('#'))
    {
        let tokens: Vec<&str> = line.split(' ').collect();
        let fields = match tokens[2].strip_prefix('@') {
            None => [unhex(tokens[2]), unhex(tokens[3]), unhex(tokens[4])],
            Some(base) => {
                let mut fields = cases
                    .iter()
                    .find(|c| c.name == base)
                    .unwrap()
                    .fields
                    .clone();
                for (field, patch) in fields.iter_mut().zip(&tokens[3..]) {
                    if *patch == "-" {
                        continue;
                    }
                    for run in patch.split(',') {
                        let (offset, hex) = run.split_once(':').unwrap();
                        let offset = usize::from_str_radix(offset, 16).unwrap();
                        field[offset..offset + hex.len() / 2].copy_from_slice(&unhex(hex));
                    }
                }
                fields
            }
        };
        cases.push(Case {
            name: tokens[0].into(),
            accept: tokens[1] == "accept",
            fields,
        });
    }
    cases
}

fn parts(c: &Case) -> (PublicKey, Message, Signature) {
    let [pk, m, sig] = &c.fields;
    (
        PublicKey::from_bytes(pk).unwrap(),
        m[..].try_into().unwrap(),
        Signature::from_bytes(sig).unwrap(),
    )
}

#[test]
fn reference_verdicts() {
    let cases = cases();
    assert_eq!(
        (cases.len(), cases.iter().filter(|c| c.accept).count()),
        (33, 6)
    );
    for c in &cases {
        let (pk, message, signature) = parts(c);
        assert_eq!(pk.verify(&message, &signature).is_ok(), c.accept, "{}", c.name);
        assert_eq!(pk.to_bytes()[..], c.fields[0][..], "{}", c.name);
        assert_eq!(signature.to_bytes()[..], c.fields[2][..], "{}", c.name);
    }
}

#[test]
fn reference_keys_and_signatures() {
    let cases = cases();
    let sk = SecretKey::from_seed_pruned([9; SEED_LEN], 10).unwrap();
    for name in ["python_key0_0", "python_key0_1"] {
        let (pk, message, reference) = parts(cases.iter().find(|c| c.name == name).unwrap());
        assert_eq!(sk.public_key(), pk, "{name}");
        assert_eq!(
            sk.sign(&message, reference.leaf_index())
                .unwrap()
                .to_bytes()[..],
            reference.to_bytes()[..],
            "{name}"
        );
    }
    for (seed, leaves, names) in [
        (
            7,
            LeafIndex::MAX - 1023..=LeafIndex::MAX,
            &["python_key1_2", "python_key1_3"][..],
        ),
        (5, 0x0403_0000..=0x0403_03ff, &["python_key2_4"][..]),
    ] {
        let seed = [seed; SEED_LEN];
        let (pp, sk_prf) = key_values(&seed, &leaves);
        for &name in names {
            let (pk, message, reference) = parts(cases.iter().find(|c| c.name == name).unwrap());
            let pk_bytes = pk.to_bytes();
            let (pk_pp, root) = pk_bytes.split_at(N);
            assert_eq!(pk_pp, &pp, "{name}");
            let (randomizer, chain_values) = wots_sign(
                &pp,
                root.try_into().unwrap(),
                &seed,
                &sk_prf,
                reference.leaf_index(),
                &message,
            )
            .unwrap();
            let sig_bytes = reference.to_bytes();
            assert_eq!(&sig_bytes[4..4 + RANDOMIZER_LEN], &randomizer, "{name}");
            assert_eq!(
                &sig_bytes[4 + RANDOMIZER_LEN..4 + RANDOMIZER_LEN + V * N],
                chain_values.as_flattened(),
                "{name}"
            );
        }
    }
}
