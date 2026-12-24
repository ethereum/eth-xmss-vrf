//! Minimal key generation CLI for leanXMSS.
//!
//! Writes `seed.bin` (32 bytes, mode `0600` on Unix), `public_key.bin` (40 bytes), and
//! `cache.bin` (tree cache for `SecretKey::from_cache_bytes`) into `--out <DIR>`, ready to be
//! loaded by the Rust crate or any language binding.

use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use lean_xmss::internals::wipe;
use lean_xmss::{LOG_LIFETIME, SEED_LEN, SecretKey, Seed};

const USAGE: &str = "\
Usage:
  lean-xmss keygen --out <DIR> [--b <0..=32>] [--seed-file <PATH>] [--gpu] [--force]

Options:
  --out <DIR>         Output directory for seed.bin, public_key.bin, and cache.bin
  --b <0..=32>        Tree pruning height (2^b leaves; default: 32)
  --seed-file <PATH>  Read a 32-byte raw seed from PATH instead of generating one
  --gpu               Use wgpu GPU acceleration (requires building with --features gpu)
  --force             Overwrite existing files in --out
  -h, --help          Show this help message";

struct KeygenArgs {
    out_dir: PathBuf,
    b: u32,
    seed_file: Option<PathBuf>,
    gpu: bool,
    force: bool,
}

fn parse_keygen_args(mut args: impl Iterator<Item = String>) -> Result<KeygenArgs, String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut b: u32 = LOG_LIFETIME as u32;
    let mut seed_file: Option<PathBuf> = None;
    let mut gpu = false;
    let mut force = false;

    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--out" => {
                let val = args.next().ok_or("--out requires a directory path")?;
                out_dir = Some(PathBuf::from(val));
            }
            "--b" => {
                let val = args.next().ok_or("--b requires an integer in 0..=32")?;
                b = val
                    .parse::<u32>()
                    .map_err(|_| format!("invalid --b value '{val}': expected 0..=32"))?;
                if b > LOG_LIFETIME as u32 {
                    return Err(format!("--b must be at most {LOG_LIFETIME}, got {b}"));
                }
            }
            "--seed-file" => {
                let val = args.next().ok_or("--seed-file requires a file path")?;
                seed_file = Some(PathBuf::from(val));
            }
            "--gpu" => gpu = true,
            "--force" => force = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                std::process::exit(0);
            }
            other => return Err(format!("unknown argument: {other}")),
        }
    }

    let out_dir = out_dir.ok_or("missing required --out <DIR>")?;
    Ok(KeygenArgs {
        out_dir,
        b,
        seed_file,
        gpu,
        force,
    })
}

fn write_file(path: &Path, data: &[u8], secret: bool, force: bool) -> Result<(), String> {
    let mut opts = OpenOptions::new();
    opts.write(true);
    if force {
        opts.create(true).truncate(true);
    } else {
        opts.create_new(true);
    }
    #[cfg(unix)]
    if secret {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let _ = secret;

    let mut file = opts
        .open(path)
        .map_err(|e| format!("failed to open {}: {e}", path.display()))?;
    file.write_all(data)
        .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    file.sync_all()
        .map_err(|e| format!("failed to sync {}: {e}", path.display()))
}

fn read_seed(path: &Path) -> Result<Seed, String> {
    let mut raw =
        fs::read(path).map_err(|e| format!("failed to read seed {}: {e}", path.display()))?;
    let seed: Result<Seed, _> = raw.as_slice().try_into();
    let len = raw.len();
    wipe(&mut raw);
    seed.map_err(|_| format!("seed file {} must be {SEED_LEN} bytes, got {len}", path.display()))
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn generate_key(args: &KeygenArgs, seed: Option<Seed>) -> Result<SecretKey, String> {
    if args.gpu {
        #[cfg(feature = "gpu")]
        {
            let gpu = lean_xmss::GpuKeygen::new().map_err(|e| e.to_string())?;
            eprintln!(
                "Generating leanXMSS key (b={}, 2^{} leaves) on GPU ({} via {})...",
                args.b,
                args.b,
                gpu.adapter_name(),
                gpu.backend_name()
            );
            let res = match seed {
                Some(mut s) => {
                    let r = SecretKey::from_seed_pruned_gpu(&gpu, s, args.b);
                    wipe(&mut s);
                    r
                }
                None => SecretKey::generate_pruned_gpu(&gpu, args.b),
            };
            res.map_err(|e| e.to_string())
        }
        #[cfg(not(feature = "gpu"))]
        {
            let _ = seed;
            Err(
                "--gpu requires building with --features gpu (e.g. `cargo run --release --features gpu -- keygen ...`)"
                    .to_owned(),
            )
        }
    } else {
        let threads = std::thread::available_parallelism().map_or(1, usize::from);
        eprintln!(
            "Generating leanXMSS key (b={}, 2^{} leaves) on CPU ({threads} threads)...",
            args.b, args.b
        );
        let res = match seed {
            Some(mut s) => {
                let r = SecretKey::from_seed_pruned(s, args.b);
                wipe(&mut s);
                r
            }
            None => SecretKey::generate_pruned(args.b),
        };
        res.map_err(|e| e.to_string())
    }
}

fn run_keygen(args: KeygenArgs) -> Result<(), String> {
    fs::create_dir_all(&args.out_dir)
        .map_err(|e| format!("failed to create {}: {e}", args.out_dir.display()))?;

    let seed_path = args.out_dir.join("seed.bin");
    let pk_path = args.out_dir.join("public_key.bin");
    let cache_path = args.out_dir.join("cache.bin");

    if !args.force {
        for path in [&seed_path, &pk_path, &cache_path] {
            if path.exists() {
                return Err(format!(
                    "{} already exists (pass --force to overwrite)",
                    path.display()
                ));
            }
        }
    }

    let mut seed = match &args.seed_file {
        Some(path) => Some(read_seed(path)?),
        None => None,
    };

    let start = Instant::now();
    let key = generate_key(&args, seed.take())?;
    let elapsed = start.elapsed();

    let mut key_seed = key.to_bytes();
    let pk_bytes = key.public_key().to_bytes();
    let cache_bytes = key.cache_to_bytes();

    let write_res = write_file(&seed_path, &key_seed, true, args.force)
        .and_then(|()| write_file(&pk_path, &pk_bytes, false, args.force))
        .and_then(|()| write_file(&cache_path, &cache_bytes, false, args.force));
    wipe(&mut key_seed);
    write_res?;

    let (first, last) = key.leaf_indices().into_inner();
    println!("public_key:   {}", hex(&pk_bytes));
    println!("leaf_indices: {first}..={last}");
    println!("elapsed:      {:.3}s", elapsed.as_secs_f64());
    println!("seed_file:    {}", seed_path.display());
    println!("pubkey_file:  {}", pk_path.display());
    println!("cache_file:   {} ({} bytes)", cache_path.display(), cache_bytes.len());
    Ok(())
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let Some(cmd) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };

    let result = match cmd.as_str() {
        "keygen" => parse_keygen_args(args).and_then(run_keygen),
        "-h" | "--help" => {
            println!("{USAGE}");
            Ok(())
        }
        other => Err(format!("unknown subcommand '{other}'\n\n{USAGE}")),
    };

    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}
