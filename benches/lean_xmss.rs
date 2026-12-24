use std::hint::black_box;
use std::time::{Duration, Instant};

use lean_xmss::{MESSAGE_LEN, Message, PublicKey, SEED_LEN, SecretKey, Signature};

fn bench(name: &str, warmup: usize, iters: usize, mut f: impl FnMut()) {
    for _ in 0..warmup {
        f();
    }
    let mut samples = Vec::with_capacity(iters);
    for _ in 0..iters {
        let start = Instant::now();
        f();
        samples.push(start.elapsed());
    }
    samples.sort();
    let total: Duration = samples.iter().copied().sum();
    let mean = total.as_secs_f64() / iters as f64;
    let median = samples[iters / 2].as_secs_f64();
    let min = samples[0].as_secs_f64();
    let ops = 1.0 / mean;
    if mean >= 1e-3 {
        println!(
            "  {name:<34} mean {:8.3} ms  median {:8.3} ms  min {:8.3} ms  ({ops:10.1} ops/s)",
            mean * 1e3,
            median * 1e3,
            min * 1e3
        );
    } else {
        println!(
            "  {name:<34} mean {:8.2} us  median {:8.2} us  min {:8.2} us  ({ops:10.1} ops/s)",
            mean * 1e6,
            median * 1e6,
            min * 1e6
        );
    }
}

fn main() {
    println!(
        "leanXMSS core benchmark (Keccak SIMD lanes = {})",
        lean_xmss::internals::lanes()
    );
    let seed = [0x11u8; SEED_LEN];
    let message: Message = [0x5Au8; MESSAGE_LEN];

    for b in [8u32, 10, 12, 14, 16] {
        let (warmup, iters) = match b {
            8 => (2, 20),
            10 => (2, 10),
            12 => (2, 5),
            14 => (1, 3),
            _ => (1, 2),
        };
        let label = format!("keygen pruned b={b} (2^{b} leaves)");
        bench(&label, warmup, iters, || {
            black_box(SecretKey::from_seed_pruned(black_box(seed), b).unwrap());
        });
    }

    let sk10 = SecretKey::from_seed_pruned(seed, 10).unwrap();
    let pk10 = sk10.public_key();
    let cache10 = sk10.cache_to_bytes();

    bench("cache load b=10", 5, 100, || {
        black_box(
            SecretKey::from_cache_bytes(black_box(seed), black_box(&pk10), black_box(&cache10))
                .unwrap(),
        );
    });

    let mut leaf = 0u32;
    bench("sign (b=10)", 10, 200, || {
        let sig = black_box(&sk10)
            .sign(black_box(&message), leaf & 1023)
            .unwrap();
        black_box(sig);
        leaf = leaf.wrapping_add(1);
    });

    let sig = sk10.sign(&message, 0).unwrap();
    pk10.verify(&message, &sig).unwrap();

    bench("verify (pure Rust)", 100, 10_000, || {
        black_box(&pk10)
            .verify(black_box(&message), black_box(&sig))
            .unwrap();
    });

    let pk_bytes = pk10.to_bytes();
    let sig_bytes = sig.to_bytes();
    bench("verify + decode (pure Rust)", 100, 10_000, || {
        let pk = PublicKey::from_bytes(black_box(&pk_bytes)).unwrap();
        let sig = Signature::from_bytes(black_box(&sig_bytes)).unwrap();
        pk.verify(black_box(&message), &sig).unwrap();
    });
}
