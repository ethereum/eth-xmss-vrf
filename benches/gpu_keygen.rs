use std::hint::black_box;
use std::time::Instant;

use eth_xmss_vrf::{GpuKeygen, SEED_LEN, vrf, xmss};

fn main() {
    let gpu = GpuKeygen::new().expect("GPU adapter");
    println!(
        "GPU keygen benchmark ({} via {})",
        gpu.adapter_name(),
        gpu.backend_name()
    );
    let seed = [0x11u8; SEED_LEN];

    println!("\nleanXMSS:");
    // Warmup
    black_box(xmss::SecretKey::from_seed_gpu(&gpu, &seed, 12).unwrap());

    for b in [12u32, 14, 16, 18, 20, 22, 24] {
        let iters = match b {
            12 | 14 => 5,
            16 | 18 => 3,
            20 => 2,
            _ => 1,
        };
        let mut total = 0.0;
        for _ in 0..iters {
            let start = Instant::now();
            let sk = xmss::SecretKey::from_seed_gpu(&gpu, black_box(&seed), b).unwrap();
            total += start.elapsed().as_secs_f64();
            black_box(sk);
        }
        let mean_s = total / iters as f64;
        let leaves = (1u64 << b) as f64;
        let leaves_per_s = leaves / mean_s;
        let est_b30_s = mean_s * ((1u64 << 30) as f64 / leaves);
        let est_b32_s = mean_s * ((1u64 << 32) as f64 / leaves);
        println!(
            "  xmss keygen GPU b={b:<2} (2^{b:<2} leaves)  {:8.3} ms  ({:10.0} leaves/s)  est b=30: {:5.1} s  est b=32: {:5.1} s",
            mean_s * 1e3,
            leaves_per_s,
            est_b30_s,
            est_b32_s
        );
    }

    println!("\nleanVRF:");
    // Warmup
    black_box(vrf::SecretKey::from_seed_gpu(&gpu, &seed, 0..=(1 << 20) - 1).unwrap());

    for bits in [20u32, 24, 28, 32] {
        let last = ((1u64 << bits) - 1) as u32;
        let iters = match bits {
            20 => 3,
            24 => 2,
            _ => 1,
        };
        let mut total = 0.0;
        for _ in 0..iters {
            let start = Instant::now();
            let sk = vrf::SecretKey::from_seed_gpu(&gpu, black_box(&seed), 0..=last).unwrap();
            total += start.elapsed().as_secs_f64();
            black_box(sk);
        }
        let mean_s = total / iters as f64;
        let slots = (1u64 << bits) as f64;
        let slots_per_s = slots / mean_s;
        let est_full_s = mean_s * ((1u64 << 32) as f64 / slots);
        println!(
            "  vrf  keygen GPU 2^{bits:<2} slots          {:8.3} ms  ({:12.0} slots/s)  est 2^32: {:5.2} s",
            mean_s * 1e3,
            slots_per_s,
            est_full_s
        );
    }
}
