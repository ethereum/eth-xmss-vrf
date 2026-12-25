//! Minimal key generation CLI for `eth-xmss-vrf` (leanXMSS + leanVRF).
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

use eth_xmss_vrf::{SEED_LEN, Seed, vrf, xmss};
use zeroize::Zeroize;

const USAGE: &str = "\
Usage:
  eth-xmss-vrf xmss keygen --out <DIR> [--b <0..=32>] [--seed-file <PATH>] [--gpu] [--force]
  eth-xmss-vrf vrf  keygen --out <DIR> [--first <u32> --last <u32>] [--seed-file <PATH>] [--force]

XMSS options:
  --out <DIR>         Output directory for seed.bin, public_key.bin, and cache.bin
  --b <0..=32>        Tree pruning height (2^b leaves; default: 32)
  --seed-file <PATH>  Read a 32-byte raw seed from PATH instead of generating one
  --gpu               Use wgpu GPU acceleration (requires building with --features gpu)
  --force             Overwrite existing files in --out

VRF options:
  --out <DIR>         Output directory for seed.bin, public_key.bin, and cache.bin
  --first <u32>       First slot covered (inclusive; must be paired with --last)
  --last <u32>        Last slot covered (inclusive; must be paired with --first)
  --seed-file <PATH>  Read a 32-byte raw seed from PATH instead of generating one
  --force             Overwrite existing files in --out

  -h, --help          Show this help message";

/// Stack-allocated seed wiped automatically on drop (including early returns).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

struct XmssKeygenArgs {
    out_dir: PathBuf,
    b: u32,
    seed_file: Option<PathBuf>,
    gpu: bool,
    force: bool,
}

struct VrfKeygenArgs {
    out_dir: PathBuf,
    first: u32,
    last: u32,
    seed_file: Option<PathBuf>,
    force: bool,
}

fn parse_xmss_keygen_args(mut args: impl Iterator<Item = String>) -> Result<XmssKeygenArgs, String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut b: u32 = xmss::LOG_LIFETIME as u32;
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
                if b > xmss::LOG_LIFETIME as u32 {
                    return Err(format!("--b must be at most {}, got {b}", xmss::LOG_LIFETIME));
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
    Ok(XmssKeygenArgs {
        out_dir,
        b,
        seed_file,
        gpu,
        force,
    })
}

fn parse_vrf_keygen_args(mut args: impl Iterator<Item = String>) -> Result<VrfKeygenArgs, String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut first: Option<u32> = None;
    let mut last: Option<u32> = None;
    let mut seed_file: Option<PathBuf> = None;
    let mut force = false;

    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--out" => {
                let val = args.next().ok_or("--out requires a directory path")?;
                out_dir = Some(PathBuf::from(val));
            }
            "--first" => {
                let val = args.next().ok_or("--first requires a u32 slot")?;
                first = Some(
                    val.parse::<u32>()
                        .map_err(|_| format!("invalid --first value '{val}': expected u32"))?,
                );
            }
            "--last" => {
                let val = args.next().ok_or("--last requires a u32 slot")?;
                last = Some(
                    val.parse::<u32>()
                        .map_err(|_| format!("invalid --last value '{val}': expected u32"))?,
                );
            }
            "--seed-file" => {
                let val = args.next().ok_or("--seed-file requires a file path")?;
                seed_file = Some(PathBuf::from(val));
            }
            "--force" => force = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                std::process::exit(0);
            }
            other => return Err(format!("unknown argument: {other}")),
        }
    }

    let (first, last) = match (first, last) {
        (Some(f), Some(l)) => (f, l),
        (None, None) => (0, u32::MAX),
        _ => return Err("--first and --last must be specified together".to_owned()),
    };
    if first > last {
        return Err(format!("--first ({first}) must be <= --last ({last})"));
    }
    let out_dir = out_dir.ok_or("missing required --out <DIR>")?;
    Ok(VrfKeygenArgs {
        out_dir,
        first,
        last,
        seed_file,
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
    #[cfg(unix)]
    if secret {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("failed to set 0600 permissions on {}: {e}", path.display()))?;
    }
    file.write_all(data)
        .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    file.sync_all()
        .map_err(|e| format!("failed to sync {}: {e}", path.display()))
}

fn read_seed(path: &Path) -> Result<ZeroizingSeed, String> {
    let mut raw =
        fs::read(path).map_err(|e| format!("failed to read seed {}: {e}", path.display()))?;
    let seed: Result<Seed, _> = raw.as_slice().try_into();
    let len = raw.len();
    raw.as_mut_slice().zeroize();
    seed.map(ZeroizingSeed)
        .map_err(|_| format!("seed file {} must be {SEED_LEN} bytes, got {len}", path.display()))
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn prepare_out_dir(out_dir: &Path, force: bool) -> Result<(PathBuf, PathBuf, PathBuf), String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;

    let seed_path = out_dir.join("seed.bin");
    let pk_path = out_dir.join("public_key.bin");
    let cache_path = out_dir.join("cache.bin");

    if !force {
        for path in [&seed_path, &pk_path, &cache_path] {
            if path.exists() {
                return Err(format!(
                    "{} already exists (pass --force to overwrite)",
                    path.display()
                ));
            }
        }
    }
    Ok((seed_path, pk_path, cache_path))
}

fn generate_xmss_key(
    args: &XmssKeygenArgs,
    seed: Option<ZeroizingSeed>,
) -> Result<xmss::SecretKey, String> {
    if args.gpu {
        #[cfg(feature = "gpu")]
        {
            let gpu = xmss::GpuKeygen::new().map_err(|e| e.to_string())?;
            eprintln!(
                "Generating leanXMSS key (b={}, 2^{} leaves) on GPU ({} via {})...",
                args.b,
                args.b,
                gpu.adapter_name(),
                gpu.backend_name()
            );
            let res = match seed {
                Some(s) => xmss::SecretKey::from_seed_pruned_gpu(&gpu, s.0, args.b),
                None => xmss::SecretKey::generate_pruned_gpu(&gpu, args.b),
            };
            res.map_err(|e| e.to_string())
        }
        #[cfg(not(feature = "gpu"))]
        {
            drop(seed);
            Err(
                "--gpu requires building with --features gpu (e.g. `cargo run --release --features gpu -- xmss keygen ...`)"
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
            Some(s) => xmss::SecretKey::from_seed_pruned(s.0, args.b),
            None => xmss::SecretKey::generate_pruned(args.b),
        };
        res.map_err(|e| e.to_string())
    }
}

fn run_xmss_keygen(args: XmssKeygenArgs) -> Result<(), String> {
    #[cfg(not(feature = "gpu"))]
    if args.gpu {
        return Err(
            "--gpu requires building with --features gpu (e.g. `cargo run --release --features gpu -- xmss keygen ...`)"
                .to_owned(),
        );
    }

    let (seed_path, pk_path, cache_path) = prepare_out_dir(&args.out_dir, args.force)?;
    let seed = match &args.seed_file {
        Some(path) => Some(read_seed(path)?),
        None => None,
    };

    let start = Instant::now();
    let key = generate_xmss_key(&args, seed)?;
    let elapsed = start.elapsed();

    let key_seed = ZeroizingSeed(key.to_bytes());
    let pk_bytes = key.public_key().to_bytes();
    let cache_bytes = key.cache_to_bytes();

    write_file(&seed_path, &key_seed.0, true, args.force)
        .and_then(|()| write_file(&pk_path, &pk_bytes, false, args.force))
        .and_then(|()| write_file(&cache_path, &cache_bytes, false, args.force))?;

    let (first, last) = key.leaf_indices().into_inner();
    println!("public_key:   {}", hex(&pk_bytes));
    println!("leaf_indices: {first}..={last}");
    println!("elapsed:      {:.3}s", elapsed.as_secs_f64());
    println!("seed_file:    {}", seed_path.display());
    println!("pubkey_file:  {}", pk_path.display());
    println!("cache_file:   {} ({} bytes)", cache_path.display(), cache_bytes.len());
    Ok(())
}

fn run_vrf_keygen(args: VrfKeygenArgs) -> Result<(), String> {
    let (seed_path, pk_path, cache_path) = prepare_out_dir(&args.out_dir, args.force)?;
    let seed = match &args.seed_file {
        Some(path) => Some(read_seed(path)?),
        None => None,
    };

    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    eprintln!(
        "Generating leanVRF key (slots {}..={}) on CPU ({threads} threads)...",
        args.first, args.last
    );

    let start = Instant::now();
    let key = match seed {
        Some(s) => vrf::SecretKey::from_seed_pruned(s.0, args.first..=args.last),
        None => vrf::SecretKey::generate_pruned(args.first..=args.last),
    }
    .map_err(|e| e.to_string())?;
    let elapsed = start.elapsed();

    let key_seed = ZeroizingSeed(key.to_bytes());
    let pk_bytes = key.public_key().to_bytes();
    let cache_bytes = key.cache_to_bytes();

    write_file(&seed_path, &key_seed.0, true, args.force)
        .and_then(|()| write_file(&pk_path, &pk_bytes, false, args.force))
        .and_then(|()| write_file(&cache_path, &cache_bytes, false, args.force))?;

    let (first, last) = key.slots().into_inner();
    println!("public_key:  {}", hex(&pk_bytes));
    println!("slots:       {first}..={last}");
    println!("elapsed:     {:.3}s", elapsed.as_secs_f64());
    println!("seed_file:   {}", seed_path.display());
    println!("pubkey_file: {}", pk_path.display());
    println!("cache_file:  {} ({} bytes)", cache_path.display(), cache_bytes.len());
    Ok(())
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let Some(cmd) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };

    let result = match cmd.as_str() {
        "xmss" => match args.next().as_deref() {
            Some("keygen") => parse_xmss_keygen_args(args).and_then(run_xmss_keygen),
            Some("-h" | "--help") => {
                println!("{USAGE}");
                Ok(())
            }
            None => Err(format!("missing xmss subcommand\n\n{USAGE}")),
            Some(other) => Err(format!("unknown xmss subcommand '{other}'\n\n{USAGE}")),
        },
        "vrf" => match args.next().as_deref() {
            Some("keygen") => parse_vrf_keygen_args(args).and_then(run_vrf_keygen),
            Some("-h" | "--help") => {
                println!("{USAGE}");
                Ok(())
            }
            None => Err(format!("missing vrf subcommand\n\n{USAGE}")),
            Some(other) => Err(format!("unknown vrf subcommand '{other}'\n\n{USAGE}")),
        },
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
