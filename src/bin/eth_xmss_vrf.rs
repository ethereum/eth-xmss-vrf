//! Minimal key generation CLI for `eth-xmss-vrf` (leanXMSS + leanVRF).
//!
//! Writes `seed.bin` (32 bytes, mode `0600` on Unix), `public_key.bin` (40 bytes), and
//! `cache.bin` (tree cache for `SecretKey::from_cache_bytes`) into `--out <DIR>`, ready to be
//! loaded by the Rust crate or any language binding.

use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use eth_xmss_vrf::{KeygenOptions, SEED_LEN, Seed, vrf, xmss};
use zeroize::Zeroize;

const USAGE: &str = "\
Usage:
  eth-xmss-vrf xmss keygen --out <DIR> [--b <0..=32>] [--seed-file <PATH>] [--threads <N>] [--gpu] [--force]
  eth-xmss-vrf vrf  keygen --out <DIR> [--first <u32> --last <u32>] [--seed-file <PATH>] [--threads <N>] [--gpu] [--force]

XMSS options:
  --out <DIR>         Output directory for seed.bin, public_key.bin, and cache.bin
  --b <0..=32>        Tree pruning height (2^b leaves; default: 32)
  --seed-file <PATH>  Read a 32-byte raw seed from PATH instead of generating one
  --threads <N>       CPU worker thread count (>= 1; default: available parallelism; not with --gpu)
  --gpu               Use wgpu GPU acceleration (requires building with --features gpu)
  --force             Overwrite existing files in --out sequentially (use a fresh --out directory for atomic cutover)

VRF options:
  --out <DIR>         Output directory for seed.bin, public_key.bin, and cache.bin
  --first <u32>       First slot covered (inclusive; must be paired with --last)
  --last <u32>        Last slot covered (inclusive; must be paired with --first)
  --seed-file <PATH>  Read a 32-byte raw seed from PATH instead of generating one
  --threads <N>       CPU worker thread count (>= 1; default: available parallelism; not with --gpu)
  --gpu               Use wgpu GPU acceleration (requires building with --features gpu)
  --force             Overwrite existing files in --out sequentially (use a fresh --out directory for atomic cutover)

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
    threads: Option<NonZeroUsize>,
    gpu: bool,
    force: bool,
}

struct VrfKeygenArgs {
    out_dir: PathBuf,
    first: u32,
    last: u32,
    seed_file: Option<PathBuf>,
    threads: Option<NonZeroUsize>,
    gpu: bool,
    force: bool,
}

fn parse_threads(val: &str) -> Result<NonZeroUsize, String> {
    let n = val
        .parse::<usize>()
        .map_err(|_| format!("invalid --threads value '{val}': expected positive integer"))?;
    NonZeroUsize::new(n).ok_or_else(|| "--threads must be at least 1, got 0".to_owned())
}

fn cpu_threads(requested: Option<NonZeroUsize>) -> (NonZeroUsize, String) {
    let threads = requested
        .unwrap_or_else(|| std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN));
    let label = if threads.get() == 1 {
        "1 thread".to_owned()
    } else {
        format!("up to {threads} threads")
    };
    (threads, label)
}

fn parse_xmss_keygen_args(mut args: impl Iterator<Item = String>) -> Result<XmssKeygenArgs, String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut b: u32 = xmss::LOG_LIFETIME as u32;
    let mut seed_file: Option<PathBuf> = None;
    let mut threads: Option<NonZeroUsize> = None;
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
            "--threads" => {
                let val = args.next().ok_or("--threads requires a positive integer")?;
                threads = Some(parse_threads(&val)?);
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

    if gpu && threads.is_some() {
        return Err("--threads cannot be used with --gpu".to_owned());
    }
    let out_dir = out_dir.ok_or("missing required --out <DIR>")?;
    Ok(XmssKeygenArgs {
        out_dir,
        b,
        seed_file,
        threads,
        gpu,
        force,
    })
}

fn parse_vrf_keygen_args(mut args: impl Iterator<Item = String>) -> Result<VrfKeygenArgs, String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut first: Option<u32> = None;
    let mut last: Option<u32> = None;
    let mut seed_file: Option<PathBuf> = None;
    let mut threads: Option<NonZeroUsize> = None;
    let mut gpu = false;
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
            "--threads" => {
                let val = args.next().ok_or("--threads requires a positive integer")?;
                threads = Some(parse_threads(&val)?);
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

    if gpu && threads.is_some() {
        return Err("--threads cannot be used with --gpu".to_owned());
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
        threads,
        gpu,
        force,
    })
}

const LOCK_FILE_NAME: &str = ".keygen.lock";

/// Exclusive lockfile guard in `--out` held during keygen and file writing so concurrent CLI runs
/// cannot interleave and produce mixed-generation files.
#[derive(Debug)]
struct OutputDirLock {
    path: PathBuf,
}

impl OutputDirLock {
    fn acquire(out_dir: &Path) -> Result<Self, String> {
        let path = out_dir.join(LOCK_FILE_NAME);
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|e| {
                if e.kind() == std::io::ErrorKind::AlreadyExists {
                    format!(
                        "output directory {} is locked by another keygen process ({} exists; \
                         remove it if a previous process crashed)",
                        out_dir.display(),
                        path.display()
                    )
                } else {
                    format!("failed to create lockfile {}: {e}", path.display())
                }
            })?;
        let _ = writeln!(file, "pid={}", std::process::id());
        Ok(Self { path })
    }
}

impl Drop for OutputDirLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

fn write_new_file_with(
    path: &Path,
    secret: bool,
    write_and_sync: impl FnOnce(&mut fs::File) -> Result<(), String>,
) -> Result<(), String> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    if secret {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let _ = secret;

    let mut file = opts
        .open(path)
        .map_err(|e| format!("failed to open {}: {e}", path.display()))?;
    let res = (|| -> Result<(), String> {
        #[cfg(unix)]
        if secret {
            use std::os::unix::fs::PermissionsExt;
            file.set_permissions(fs::Permissions::from_mode(0o600)).map_err(|e| {
                format!("failed to set 0600 permissions on {}: {e}", path.display())
            })?;
        }
        write_and_sync(&mut file)
    })();
    if res.is_err() {
        drop(file);
        let _ = fs::remove_file(path);
    }
    res
}

fn write_new_file(path: &Path, data: &[u8], secret: bool) -> Result<(), String> {
    write_new_file_with(path, secret, |file| {
        file.write_all(data)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
        file.sync_all()
            .map_err(|e| format!("failed to sync {}: {e}", path.display()))
    })
}

#[cfg(unix)]
fn sync_dir(dir: &Path) -> Result<(), String> {
    let dir_file = fs::File::open(dir)
        .map_err(|e| format!("failed to open directory {} for sync: {e}", dir.display()))?;
    match dir_file.sync_all() {
        Ok(()) => Ok(()),
        // Some filesystems (e.g. FUSE, 9p, virtiofs, SMB/CIFS) return EINVAL or EOPNOTSUPP/ENOSYS
        // for fsync on directory descriptors.
        Err(e)
            if matches!(
                e.kind(),
                std::io::ErrorKind::InvalidInput | std::io::ErrorKind::Unsupported
            ) =>
        {
            Ok(())
        }
        Err(e) => Err(format!("failed to sync directory {}: {e}", dir.display())),
    }
}

/// Writes `seed.bin`, `public_key.bin`, and `cache.bin`.
///
/// With `force`, all three files are written and synced to sibling temporary files before any
/// existing file is replaced, so a write/sync error leaves the previous key untouched. Replacement
/// renames occur sequentially (`cache.bin`, `public_key.bin`, `seed.bin` last); use a fresh
/// `--out` directory if you need atomic cutover across all three files.
fn write_key_files(
    seed_path: &Path,
    pk_path: &Path,
    cache_path: &Path,
    seed: &[u8],
    pk: &[u8],
    cache: &[u8],
    force: bool,
) -> Result<(), String> {
    let pid = std::process::id();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    // Replace `seed.bin` last because it is the root of truth from which pk/cache derive.
    let files = [
        (cache_path, cache, false),
        (pk_path, pk, false),
        (seed_path, seed, true),
    ];
    let targets: [PathBuf; 3] = files.map(|(dst, _, _)| {
        if force {
            let name = dst.file_name().and_then(|n| n.to_str()).unwrap_or("keyfile");
            dst.with_file_name(format!(".{name}.tmp.{pid}.{nanos}"))
        } else {
            dst.to_path_buf()
        }
    });

    for (i, ((_, data, secret), path)) in files.iter().zip(&targets).enumerate() {
        if let Err(err) = write_new_file(path, data, *secret) {
            for p in &targets[..i] {
                let _ = fs::remove_file(p);
            }
            return Err(err);
        }
    }

    if force {
        for (i, ((dst, _, _), tmp)) in files.iter().zip(&targets).enumerate() {
            if let Err(err) = fs::rename(tmp, dst) {
                for p in &targets[i..] {
                    let _ = fs::remove_file(p);
                }
                return Err(format!(
                    "failed to replace {} with {}: {err}",
                    dst.display(),
                    tmp.display()
                ));
            }
        }
    }

    #[cfg(unix)]
    if let Some(parent) = seed_path.parent() {
        let dir = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        sync_dir(dir)?;
    }

    Ok(())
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

fn random_seed() -> Result<ZeroizingSeed, String> {
    let mut seed = ZeroizingSeed([0u8; SEED_LEN]);
    getrandom::fill(&mut seed.0)
        .map_err(|e| format!("operating system failed to provide randomness: {e}"))?;
    Ok(seed)
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn prepare_out_dir(
    out_dir: &Path,
    force: bool,
) -> Result<(OutputDirLock, PathBuf, PathBuf, PathBuf), String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;
    let lock = OutputDirLock::acquire(out_dir)?;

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
    Ok((lock, seed_path, pk_path, cache_path))
}

fn generate_xmss_key(
    args: &XmssKeygenArgs,
    seed: ZeroizingSeed,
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
            xmss::SecretKey::from_seed_gpu(&gpu, &seed.0, args.b).map_err(|e| e.to_string())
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
        let (threads, label) = cpu_threads(args.threads);
        eprintln!(
            "Generating leanXMSS key (b={}, 2^{} leaves) on CPU ({label})...",
            args.b, args.b
        );
        xmss::SecretKey::from_seed_with_options(
            &seed.0,
            args.b,
            KeygenOptions::new().with_threads(threads),
        )
        .map_err(|e| e.to_string())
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

    let (_lock, seed_path, pk_path, cache_path) = prepare_out_dir(&args.out_dir, args.force)?;
    let seed = match &args.seed_file {
        Some(path) => read_seed(path)?,
        None => random_seed()?,
    };

    let start = Instant::now();
    let key = generate_xmss_key(&args, seed)?;
    let elapsed = start.elapsed();

    let key_seed = ZeroizingSeed(key.to_bytes());
    let pk_bytes = key.public_key().to_bytes();
    let cache_bytes = key.cache_to_bytes();

    write_key_files(
        &seed_path,
        &pk_path,
        &cache_path,
        &key_seed.0,
        &pk_bytes,
        &cache_bytes,
        args.force,
    )?;

    let (first, last) = key.leaf_indices().into_inner();
    println!("public_key:   {}", hex(&pk_bytes));
    println!("leaf_indices: {first}..={last}");
    println!("elapsed:      {:.3}s", elapsed.as_secs_f64());
    println!("seed_file:    {}", seed_path.display());
    println!("pubkey_file:  {}", pk_path.display());
    println!("cache_file:   {} ({} bytes)", cache_path.display(), cache_bytes.len());
    Ok(())
}

fn generate_vrf_key(
    args: &VrfKeygenArgs,
    seed: ZeroizingSeed,
) -> Result<vrf::SecretKey, String> {
    if args.gpu {
        #[cfg(feature = "gpu")]
        {
            let gpu = eth_xmss_vrf::GpuKeygen::new().map_err(|e| e.to_string())?;
            eprintln!(
                "Generating leanVRF key (slots {}..={}) on GPU ({} via {})...",
                args.first,
                args.last,
                gpu.adapter_name(),
                gpu.backend_name()
            );
            vrf::SecretKey::from_seed_gpu(&gpu, &seed.0, args.first..=args.last)
                .map_err(|e| e.to_string())
        }
        #[cfg(not(feature = "gpu"))]
        {
            drop(seed);
            Err(
                "--gpu requires building with --features gpu (e.g. `cargo run --release --features gpu -- vrf keygen ...`)"
                    .to_owned(),
            )
        }
    } else {
        let (threads, label) = cpu_threads(args.threads);
        eprintln!(
            "Generating leanVRF key (slots {}..={}) on CPU ({label})...",
            args.first, args.last
        );
        vrf::SecretKey::from_seed_with_options(
            &seed.0,
            args.first..=args.last,
            KeygenOptions::new().with_threads(threads),
        )
        .map_err(|e| e.to_string())
    }
}

fn run_vrf_keygen(args: VrfKeygenArgs) -> Result<(), String> {
    #[cfg(not(feature = "gpu"))]
    if args.gpu {
        return Err(
            "--gpu requires building with --features gpu (e.g. `cargo run --release --features gpu -- vrf keygen ...`)"
                .to_owned(),
        );
    }

    let (_lock, seed_path, pk_path, cache_path) = prepare_out_dir(&args.out_dir, args.force)?;
    let seed = match &args.seed_file {
        Some(path) => read_seed(path)?,
        None => random_seed()?,
    };

    let start = Instant::now();
    let key = generate_vrf_key(&args, seed)?;
    let elapsed = start.elapsed();

    let key_seed = ZeroizingSeed(key.to_bytes());
    let pk_bytes = key.public_key().to_bytes();
    let cache_bytes = key.cache_to_bytes();

    write_key_files(
        &seed_path,
        &pk_path,
        &cache_path,
        &key_seed.0,
        &pk_bytes,
        &cache_bytes,
        args.force,
    )?;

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

#[cfg(test)]
mod tests {
    use super::*;

    fn test_dir(name: &str) -> PathBuf {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = env::temp_dir().join(format!(
            "eth-xmss-vrf-cli-test-{name}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn write_key_files_stages_force_replacement_and_cleans_temps() {
        let dir = test_dir("force-replace");
        let seed_p = dir.join("seed.bin");
        let pk_p = dir.join("public_key.bin");
        let cache_p = dir.join("cache.bin");

        write_key_files(&seed_p, &pk_p, &cache_p, b"old-seed", b"old-pk", b"old-cache", false)
            .unwrap();
        // Without --force, existing files are rejected and left untouched.
        assert!(
            write_key_files(&seed_p, &pk_p, &cache_p, b"new-seed", b"new-pk", b"new-cache", false)
                .is_err()
        );
        assert_eq!(fs::read(&seed_p).unwrap(), b"old-seed");

        // With --force, all three files are replaced and no temp files remain.
        write_key_files(&seed_p, &pk_p, &cache_p, b"new-seed", b"new-pk", b"new-cache", true)
            .unwrap();
        assert_eq!(fs::read(&seed_p).unwrap(), b"new-seed");
        assert_eq!(fs::read(&pk_p).unwrap(), b"new-pk");
        assert_eq!(fs::read(&cache_p).unwrap(), b"new-cache");
        let entries: Vec<_> = fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert_eq!(entries.len(), 3, "unexpected leftover temp files: {entries:?}");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn write_key_files_preserves_existing_seed_on_staging_failure() {
        let dir = test_dir("preserve-on-error");
        let seed_p = dir.join("seed.bin");
        let pk_p = dir.join("public_key.bin");
        let cache_p = dir.join("cache.bin");
        write_key_files(&seed_p, &pk_p, &cache_p, b"orig-seed", b"orig-pk", b"orig-cache", false)
            .unwrap();

        // Pointing cache_path into a non-existent directory causes staging to fail before any rename.
        let bad_cache = dir.join("missing-subdir").join("cache.bin");
        assert!(
            write_key_files(&seed_p, &pk_p, &bad_cache, b"new-seed", b"new-pk", b"new-cache", true)
                .is_err()
        );
        assert_eq!(fs::read(&seed_p).unwrap(), b"orig-seed");
        assert_eq!(fs::read(&pk_p).unwrap(), b"orig-pk");
        assert_eq!(fs::read(&cache_p).unwrap(), b"orig-cache");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn write_new_file_cleans_up_partial_file_on_error() {
        let dir = test_dir("partial-cleanup");
        let target = dir.join("partial.bin");

        let err = write_new_file_with(&target, true, |file| {
            file.write_all(b"partial-bytes").unwrap();
            Err("simulated write/sync failure".to_owned())
        })
        .unwrap_err();
        assert!(err.contains("simulated write/sync failure"));
        assert!(!target.exists(), "partially written file must be removed on error");

        // Failing to create an already-existing file must not delete it.
        write_new_file(&target, b"existing", false).unwrap();
        assert!(write_new_file(&target, b"replacement", false).is_err());
        assert_eq!(fs::read(&target).unwrap(), b"existing");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn output_dir_lock_rejects_concurrent_runs_and_cleans_up() {
        let dir = test_dir("lockfile");
        let lock_path = dir.join(LOCK_FILE_NAME);

        let (lock, _, _, _) = prepare_out_dir(&dir, true).unwrap();
        assert!(lock_path.exists());

        // A second concurrent attempt (even with --force) is rejected without removing the lock.
        let dir_clone = dir.clone();
        let err = std::thread::spawn(move || prepare_out_dir(&dir_clone, true).unwrap_err())
            .join()
            .unwrap();
        assert!(err.contains("is locked by another keygen process"), "unexpected error: {err}");
        assert!(lock_path.exists());

        drop(lock);
        assert!(!lock_path.exists(), "lockfile must be removed when guard drops");

        // Once released, acquiring again succeeds and running keygen leaves only the 3 key files.
        let seed_file = dir.join("input_seed.bin");
        fs::write(&seed_file, [0x42u8; SEED_LEN]).unwrap();
        let out_dir = dir.join("out");
        run_xmss_keygen(XmssKeygenArgs {
            out_dir: out_dir.clone(),
            b: 2,
            seed_file: Some(seed_file),
            threads: NonZeroUsize::new(1),
            gpu: false,
            force: false,
        })
        .unwrap();
        let mut names: Vec<_> = fs::read_dir(&out_dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, vec!["cache.bin", "public_key.bin", "seed.bin"]);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn parse_args_accepts_and_validates_threads() {
        fn mk<'a>(xs: &'a [&'a str]) -> impl Iterator<Item = String> + 'a {
            xs.iter().copied().map(str::to_owned)
        }

        let xmss = parse_xmss_keygen_args(mk(&["--out", "/tmp/x", "--b", "11", "--threads", "2"]))
            .unwrap();
        assert_eq!(xmss.threads, NonZeroUsize::new(2));

        let vrf = parse_vrf_keygen_args(mk(&[
            "--out", "/tmp/v", "--first", "0", "--last", "10", "--threads", "2",
        ]))
        .unwrap();
        assert_eq!(vrf.threads, NonZeroUsize::new(2));

        for zero in [
            parse_xmss_keygen_args(mk(&["--out", "/tmp/x", "--threads", "0"])).err(),
            parse_vrf_keygen_args(mk(&["--out", "/tmp/v", "--threads", "0"])).err(),
        ] {
            assert!(zero.unwrap().contains("at least 1"));
        }

        for bad in [&["--out", "/tmp/x", "--threads", "abc"][..], &["--out", "/tmp/x", "--threads"]] {
            assert!(parse_xmss_keygen_args(mk(bad)).is_err());
            assert!(parse_vrf_keygen_args(mk(bad)).is_err());
        }
        assert!(parse_xmss_keygen_args(mk(&["--out", "/tmp/x", "--gpu", "--threads", "2"])).is_err());
        assert!(parse_vrf_keygen_args(mk(&["--out", "/tmp/v", "--gpu", "--threads", "2"])).is_err());
    }
}
