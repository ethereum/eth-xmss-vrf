use std::hint::black_box;
use std::num::NonZeroUsize;
use std::time::{Duration, Instant};

use eth_xmss_vrf::{KeygenOptions, SEED_LEN, vrf, xmss};

fn keygen_options(threads: Option<NonZeroUsize>) -> KeygenOptions<'static> {
    match threads {
        Some(n) => KeygenOptions::new().with_threads(n),
        None => KeygenOptions::new(),
    }
}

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
            "  {name:<36} mean {:8.3} ms  median {:8.3} ms  min {:8.3} ms  ({ops:10.1} ops/s)",
            mean * 1e3,
            median * 1e3,
            min * 1e3
        );
    } else {
        println!(
            "  {name:<36} mean {:8.2} us  median {:8.2} us  min {:8.2} us  ({ops:10.1} ops/s)",
            mean * 1e6,
            median * 1e6,
            min * 1e6
        );
    }
}

fn main() {
    let threads: Option<NonZeroUsize> = std::env::var("ETH_XMSS_VRF_BENCH_THREADS")
        .ok()
        .map(|v| {
            v.parse::<NonZeroUsize>()
                .expect("ETH_XMSS_VRF_BENCH_THREADS must be a positive integer")
        });
    match threads {
        Some(n) => println!("eth-xmss-vrf core benchmark (threads={n})"),
        None => println!("eth-xmss-vrf core benchmark (default threads)"),
    }
    let seed = [0x11u8; SEED_LEN];
    let message: xmss::Message = [0x5Au8; xmss::MESSAGE_LEN];

    println!("\n[XMSS]");
    for b in [8u32, 10, 13, 14, 16] {
        let (warmup, iters) = match b {
            8 => (2, 20),
            10 => (2, 10),
            13 => (2, 5),
            14 => (1, 5),
            _ => (1, 5),
        };
        let label = format!("xmss keygen pruned b={b} (2^{b} leaves)");
        bench(&label, warmup, iters, || {
            black_box(
                xmss::SecretKey::from_seed_with_options(
                    black_box(&seed),
                    b,
                    keygen_options(threads),
                )
                .unwrap(),
            );
        });
    }

    let sk13 = xmss::SecretKey::from_seed(&seed, 13).unwrap();
    let pk13 = sk13.public_key();
    let cache13 = sk13.cache_to_bytes();

    bench("xmss cache load b=13", 5, 100, || {
        black_box(
            xmss::SecretKey::from_cache_bytes(
                black_box(&seed),
                black_box(&pk13),
                black_box(&cache13),
            )
            .unwrap(),
        );
    });

    let mut leaf = 0u32;
    bench("xmss sign warm (b=13, cached)", 5, 200, || {
        let sig = black_box(&sk13)
            .sign(black_box(&message), leaf & 8191)
            .unwrap();
        black_box(sig);
        leaf = leaf.wrapping_add(1);
    });

    let sk14 = xmss::SecretKey::from_seed(&seed, 14).unwrap();
    sk14.prepare_subtree(0).unwrap();
    sk14.prepare_subtree(8192).unwrap();
    let mut prepared_toggle = 0u32;
    bench("xmss sign prepared (b=14, 2-slot)", 5, 200, || {
        let leaf = ((prepared_toggle & 1) << 13) | ((prepared_toggle >> 1) & 8191);
        let sig = black_box(&sk14)
            .sign(black_box(&message), leaf)
            .unwrap();
        black_box(sig);
        prepared_toggle = prepared_toggle.wrapping_add(1);
    });

    let sk15 = xmss::SecretKey::from_seed(&seed, 15).unwrap();
    let mut subtree_cycle = 0u32;
    bench("xmss sign cold (b=15, subtree miss)", 1, 30, || {
        let leaf = ((subtree_cycle % 3) << 13) | ((subtree_cycle / 3) & 8191);
        let sig = black_box(&sk15)
            .sign(black_box(&message), leaf)
            .unwrap();
        black_box(sig);
        subtree_cycle = subtree_cycle.wrapping_add(1);
    });

    let sig = sk13.sign(&message, 0).unwrap();
    pk13.verify(&message, &sig).unwrap();

    bench("xmss verify (pure Rust)", 100, 10_000, || {
        black_box(&pk13)
            .verify(black_box(&message), black_box(&sig))
            .unwrap();
    });

    println!("\n[VRF]");
    for b in [16u32, 20, 21] {
        let last = (1u32 << b) - 1;
        let label = format!("vrf keygen pruned 2^{b} slots");
        bench(&label, 1, 5, || {
            black_box(
                vrf::SecretKey::from_seed_with_options(
                    black_box(&seed),
                    0..=last,
                    keygen_options(threads),
                )
                .unwrap(),
            );
        });
    }
    let vrf20 = vrf::SecretKey::from_seed(&seed, 0..=(1u32 << 20) - 1).unwrap();
    let vrf_pk = vrf20.public_key();
    let mut slot = 0u32;
    bench("vrf prove (2^20 slots)", 5, 50, || {
        black_box(black_box(&vrf20).prove(slot).unwrap());
        slot = (slot + 1) & ((1 << 20) - 1);
    });
    let proof = vrf20.prove(42).unwrap();
    vrf_pk.verify(42, &proof).unwrap();
    bench("vrf verify (pure Rust)", 100, 10_000, || {
        black_box(black_box(&vrf_pk).verify(42, black_box(&proof)).unwrap());
    });
}
