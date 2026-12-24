//! Benchmark comparing `proved_xmss` (verified Linux assembly) vs pure Rust `lean_xmss::PublicKey::verify`.

use std::hint::black_box;
use std::time::{Duration, Instant};

use eth_xmss_vrf::xmss::{PublicKey, SecretKey, Signature};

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

    bench("lean_xmss::PublicKey::verify (Rust)", 200, 10_000, || {
        black_box(&pk)
            .verify(black_box(&msg), black_box(&sig))
            .unwrap();
    });

    bench("proved_xmss::verify_bytes (asm)", 200, 10_000, || {
        assert!(proved_xmss::verify_bytes(
            black_box(&pk_bytes),
            black_box(&msg),
            black_box(&sig_bytes)
        ));
    });

    bench("proved_xmss::verify (typed API)", 200, 10_000, || {
        proved_xmss::verify(black_box(&pk), black_box(&msg), black_box(&sig)).unwrap();
    });

    bench("PublicKey/Sig decode + proved verify", 200, 10_000, || {
        let pk = PublicKey::from_bytes(black_box(&pk_bytes)).unwrap();
        let sig = Signature::from_bytes(black_box(&sig_bytes)).unwrap();
        proved_xmss::verify(&pk, black_box(&msg), &sig).unwrap();
    });
}
