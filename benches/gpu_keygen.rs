use std::hint::black_box;
use std::time::Instant;

use lean_xmss::{GpuKeygen, LeanXmssExpandedSecretKey, SECRET_KEY_LEN};

fn main() {
    let gpu = GpuKeygen::new().expect("GPU adapter");
    println!(
        "leanXMSS GPU keygen benchmark ({} via {})",
        gpu.adapter_name(),
        gpu.backend_name()
    );
    let seed = [0x11u8; SECRET_KEY_LEN];

    // Warmup
    black_box(LeanXmssExpandedSecretKey::pruned_gpu(&gpu, &seed, 12).unwrap().unwrap());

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
            let sk = LeanXmssExpandedSecretKey::pruned_gpu(&gpu, black_box(&seed), b)
                .unwrap()
                .unwrap();
            total += start.elapsed().as_secs_f64();
            black_box(sk);
        }
        let mean_s = total / iters as f64;
        let leaves = (1u64 << b) as f64;
        let leaves_per_s = leaves / mean_s;
        let est_b30_s = mean_s * ((1u64 << 30) as f64 / leaves);
        let est_b32_s = mean_s * ((1u64 << 32) as f64 / leaves);
        println!(
            "  keygen GPU b={b:<2} (2^{b:<2} leaves)  {:8.3} ms  ({:10.0} leaves/s)  est b=30: {:5.1} s  est b=32: {:5.1} s",
            mean_s * 1e3,
            leaves_per_s,
            est_b30_s,
            est_b32_s
        );
    }
}
