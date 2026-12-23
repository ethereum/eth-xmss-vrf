//! Benchmark comparing `proved_xmss` (verified Linux assembly) vs pure Rust `lean_xmss_core::verify`.

use std::hint::black_box;
use std::time::{Duration, Instant};

use lean_xmss::{PublicKey, SecretKey, Signature};

fn bench(name: &str, warmup: usize, iters: u32, mut f: impl FnMut()) {
    for _ in 0..warmup {
        f();
    }
    let count = iters as usize;
    let mut samples = Vec::with_capacity(count);
    for _ in 0..count {
        let start = Instant::now();
        f();
        samples.push(start.elapsed());
    }
    samples.sort();
    let total: Duration = samples.iter().copied().sum();
    let mean = total.as_secs_f64() / f64::from(iters);
    let median = samples[count / 2].as_secs_f64();
    let min = samples[0].as_secs_f64();
    let ops = 1.0 / mean;
    println!(
        "  {name:<38} mean {:7.2} us  median {:7.2} us  min {:7.2} us  ({ops:9.1} ops/s)",
        mean * 1e6,
        median * 1e6,
        min * 1e6
    );
}

fn main() {
    println!(
        "leanXMSS bindings verify benchmark (USING_PROVED_ASM = {})",
        proved_xmss::USING_PROVED_ASM
    );
    let sk = SecretKey::from_seed_pruned([0x11; 32], 4).unwrap();
    let pk = sk.public_key();
    let msg = [0x5Au8; 40];
    let sig = sk.sign(&msg, 0).unwrap();

    let pk_bytes = pk.to_bytes();
    let sig_bytes = sig.to_bytes();
    let core_pk = lean_xmss_core::LeanXmssPublicKey::from_bytes(&pk_bytes);
    let core_sig = lean_xmss_core::LeanXmssSignature::from_bytes(&sig_bytes);

    bench("core lean_xmss::verify (pure Rust)", 200, 10_000, || {
        assert!(lean_xmss_core::verify(
            black_box(&core_pk),
            black_box(&msg),
            black_box(&core_sig)
        ));
    });

    bench("proved_xmss::verify_bytes (asm)", 200, 10_000, || {
        assert!(proved_xmss::verify_bytes(
            black_box(&pk_bytes),
            black_box(&msg),
            black_box(&sig_bytes)
        ));
    });

    bench("lean_xmss::PublicKey::verify (API)", 200, 10_000, || {
        pk.verify(black_box(&msg), black_box(&sig)).unwrap();
    });

    bench("PublicKey/Sig decode + verify (API)", 200, 10_000, || {
        let pk = PublicKey::from_bytes(black_box(&pk_bytes)).unwrap();
        let sig = Signature::from_bytes(black_box(&sig_bytes)).unwrap();
        pk.verify(black_box(&msg), &sig).unwrap();
    });
}
