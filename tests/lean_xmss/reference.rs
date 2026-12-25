//! Known-answer tests from the reference implementation (<https://github.com/ethereum/lean-xmss-specs>),
//! stored in `tests/lean_xmss/reference.hex`.

use crate::unhex;
use eth_xmss_vrf::xmss::{
    Message, PUBLIC_KEY_LEN, PublicKey, SEED_LEN, SIGNATURE_LEN, SecretKey, Signature, verify_bytes,
};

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
        let pk_arr: &[u8; PUBLIC_KEY_LEN] = c.fields[0].as_slice().try_into().unwrap();
        let sig_arr: &[u8; SIGNATURE_LEN] = c.fields[2].as_slice().try_into().unwrap();
        let verdict = pk.verify(&message, &signature);
        assert_eq!(verdict.is_ok(), c.accept, "{}", c.name);
        assert_eq!(verify_bytes(pk_arr, &message, sig_arr), verdict, "{}", c.name);
        assert_eq!(pk.to_bytes()[..], c.fields[0][..], "{}", c.name);
        assert_eq!(signature.to_bytes()[..], c.fields[2][..], "{}", c.name);
    }
}

#[test]
fn reference_keys_and_signatures() {
    let cases = cases();
    let sk = SecretKey::from_seed(&[9; SEED_LEN], 10).unwrap();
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
}
