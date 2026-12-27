//! Persistent line-oriented pure-Rust helper for cross-implementation interop tests.
//!
//! Reads one space-separated command per line from stdin and writes one response line to stdout:
//! - `xmss_keygen <seed_hex> <b_u32>` -> `OK <pk_hex>`
//! - `xmss_sign <seed_hex> <b_u32> <leaf1>:<msg1_hex> [<leaf2>:<msg2_hex> ...]` -> `OK <pk_hex> <sig1_hex> ...`
//! - `xmss_verify <pk_hex> <msg_hex> <sig_hex>` -> `VALID` | `INVALID`
//! - `vrf_keygen <seed_hex> <first_u32> <last_u32>` -> `OK <pk_hex>`
//! - `vrf_prove <seed_hex> <first_u32> <last_u32> <slot1,slot2,...>` -> `OK <pk_hex> <proof1_hex> ...`
//! - `vrf_verify <pk_hex> <slot_u64> <proof_hex>` -> `VALID <output_hex>` | `INVALID`
//!
//! Errors are reported as `ERR <message>` so the caller receives structured diagnostics.

use std::fmt::Write as _;
use std::io::{self, BufRead, Write};

use eth_xmss_vrf::{SEED_LEN, Seed, vrf, xmss};
use zeroize::Zeroizing;

fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn decode_hex(hex: &str) -> Result<Vec<u8>, String> {
    if !hex.is_ascii() {
        return Err("non-ASCII hex input".to_owned());
    }
    if !hex.len().is_multiple_of(2) {
        return Err(format!("odd hex length: {}", hex.len()));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    for i in (0..hex.len()).step_by(2) {
        let byte = u8::from_str_radix(&hex[i..i + 2], 16)
            .map_err(|e| format!("invalid hex at offset {i}: {e}"))?;
        out.push(byte);
    }
    Ok(out)
}

fn decode_fixed<const N: usize>(hex: &str, name: &str) -> Result<[u8; N], String> {
    let raw = decode_hex(hex)?;
    raw.as_slice()
        .try_into()
        .map_err(|_| format!("{name} must be {N} bytes, got {}", raw.len()))
}

fn decode_seed(hex: &str) -> Result<Zeroizing<Seed>, String> {
    if !hex.is_ascii() {
        return Err("non-ASCII hex input".to_owned());
    }
    if hex.len() != SEED_LEN * 2 {
        return Err(format!(
            "seed must be {SEED_LEN} bytes ({} hex chars), got {} chars",
            SEED_LEN * 2,
            hex.len()
        ));
    }
    let mut seed = Zeroizing::new([0u8; SEED_LEN]);
    for (idx, slot) in seed.iter_mut().enumerate() {
        let offset = idx * 2;
        *slot = u8::from_str_radix(&hex[offset..offset + 2], 16)
            .map_err(|e| format!("invalid hex at offset {offset}: {e}"))?;
    }
    Ok(seed)
}

fn parse_u32_list(csv: &str, name: &str) -> Result<Vec<u32>, String> {
    csv.split(',')
        .map(|s| {
            s.parse::<u32>()
                .map_err(|e| format!("invalid {name} '{s}': {e}"))
        })
        .collect()
}

fn handle_command(line: &str) -> Result<String, String> {
    let parts: Vec<&str> = line.split_whitespace().collect();
    let Some((&cmd, args)) = parts.split_first() else {
        return Err("empty command".to_owned());
    };

    match cmd {
        "xmss_keygen" => {
            if args.len() != 2 {
                return Err("usage: xmss_keygen <seed_hex> <b_u32>".to_owned());
            }
            let seed = decode_seed(args[0])?;
            let b: u32 = args[1]
                .parse()
                .map_err(|e| format!("invalid b '{}': {e}", args[1]))?;
            let key = xmss::SecretKey::from_seed(&seed, b).map_err(|e| e.to_string())?;
            Ok(format!("OK {}", encode_hex(&key.public_key().to_bytes())))
        }
        "xmss_sign" => {
            if args.len() < 3 {
                return Err(
                    "usage: xmss_sign <seed_hex> <b_u32> <leaf1>:<msg1_hex> [...]".to_owned(),
                );
            }
            let seed = decode_seed(args[0])?;
            let b: u32 = args[1]
                .parse()
                .map_err(|e| format!("invalid b '{}': {e}", args[1]))?;
            let mut pairs = Vec::with_capacity(args.len() - 2);
            for item in &args[2..] {
                let (leaf_s, msg_hex) = item
                    .split_once(':')
                    .ok_or_else(|| format!("expected <leaf>:<msg_hex>, got '{item}'"))?;
                let leaf: u32 = leaf_s
                    .parse()
                    .map_err(|e| format!("invalid leaf_index '{leaf_s}': {e}"))?;
                let msg: xmss::Message =
                    decode_fixed::<{ xmss::MESSAGE_LEN }>(msg_hex, "message")?;
                pairs.push((leaf, msg));
            }
            let key = xmss::SecretKey::from_seed(&seed, b).map_err(|e| e.to_string())?;
            let mut out = format!("OK {}", encode_hex(&key.public_key().to_bytes()));
            for (leaf, msg) in pairs {
                let sig = key.sign(&msg, leaf).map_err(|e| e.to_string())?;
                out.push(' ');
                out.push_str(&encode_hex(&sig.to_bytes()));
            }
            Ok(out)
        }
        "xmss_verify" => {
            if args.len() != 3 {
                return Err("usage: xmss_verify <pk_hex> <msg_hex> <sig_hex>".to_owned());
            }
            let pk_bytes = decode_fixed::<{ xmss::PUBLIC_KEY_LEN }>(args[0], "public_key")?;
            let msg = decode_fixed::<{ xmss::MESSAGE_LEN }>(args[1], "message")?;
            let sig_bytes = decode_fixed::<{ xmss::SIGNATURE_LEN }>(args[2], "signature")?;
            let pk = xmss::PublicKey::from(pk_bytes);
            let sig = xmss::Signature::from(sig_bytes);
            let via_type = pk.verify(&msg, &sig);
            let via_bytes = xmss::verify_bytes(&pk_bytes, &msg, &sig_bytes);
            if via_type != via_bytes {
                return Err(format!(
                    "pure-Rust XMSS verify disagreement: type={via_type:?} bytes={via_bytes:?}"
                ));
            }
            Ok(if via_type.is_ok() {
                "VALID".to_owned()
            } else {
                "INVALID".to_owned()
            })
        }
        "vrf_keygen" => {
            if args.len() != 3 {
                return Err("usage: vrf_keygen <seed_hex> <first_u32> <last_u32>".to_owned());
            }
            let seed = decode_seed(args[0])?;
            let first: u32 = args[1]
                .parse()
                .map_err(|e| format!("invalid first '{}': {e}", args[1]))?;
            let last: u32 = args[2]
                .parse()
                .map_err(|e| format!("invalid last '{}': {e}", args[2]))?;
            let key = vrf::SecretKey::from_seed(&seed, first..=last).map_err(|e| e.to_string())?;
            Ok(format!("OK {}", encode_hex(&key.public_key().to_bytes())))
        }
        "vrf_prove" => {
            if args.len() != 4 {
                return Err(
                    "usage: vrf_prove <seed_hex> <first_u32> <last_u32> <slot1,slot2,...>"
                        .to_owned(),
                );
            }
            let seed = decode_seed(args[0])?;
            let first: u32 = args[1]
                .parse()
                .map_err(|e| format!("invalid first '{}': {e}", args[1]))?;
            let last: u32 = args[2]
                .parse()
                .map_err(|e| format!("invalid last '{}': {e}", args[2]))?;
            let slots = parse_u32_list(args[3], "slot")?;
            let key = vrf::SecretKey::from_seed(&seed, first..=last).map_err(|e| e.to_string())?;
            let mut out = format!("OK {}", encode_hex(&key.public_key().to_bytes()));
            for slot in slots {
                let proof = key.prove(slot).map_err(|e| e.to_string())?;
                out.push(' ');
                out.push_str(&encode_hex(&proof.to_bytes()));
            }
            Ok(out)
        }
        "vrf_verify" => {
            if args.len() != 3 {
                return Err("usage: vrf_verify <pk_hex> <slot_u64> <proof_hex>".to_owned());
            }
            let pk_bytes = decode_fixed::<{ vrf::PUBLIC_KEY_LEN }>(args[0], "public_key")?;
            let slot: u64 = args[1]
                .parse()
                .map_err(|e| format!("invalid slot '{}': {e}", args[1]))?;
            let proof_bytes = decode_fixed::<{ vrf::PROOF_LEN }>(args[2], "proof")?;
            let pk = vrf::PublicKey::from(pk_bytes);
            let proof = vrf::Proof::from(proof_bytes);
            let via_type = pk.verify(slot, &proof);
            let via_bytes = vrf::verify_bytes(&pk_bytes, slot, &proof_bytes);
            if via_type != via_bytes {
                return Err(format!(
                    "pure-Rust VRF verify disagreement: type={via_type:?} bytes={via_bytes:?}"
                ));
            }
            match via_type {
                Ok(output) => Ok(format!("VALID {}", encode_hex(&output))),
                Err(_) => Ok("INVALID".to_owned()),
            }
        }
        other => Err(format!("unknown command '{other}'")),
    }
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    for line in stdin.lock().lines() {
        let line = match line {
            Ok(l) => l,
            Err(err) => {
                let _ = writeln!(out, "ERR stdin read error: {err}");
                let _ = out.flush();
                std::process::exit(1);
            }
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let response = match handle_command(trimmed) {
            Ok(resp) => resp,
            Err(err) => format!("ERR {err}"),
        };
        if writeln!(out, "{response}").is_err() || out.flush().is_err() {
            break;
        }
    }
}
