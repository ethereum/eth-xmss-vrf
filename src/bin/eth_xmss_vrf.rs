//! Minimal key generation CLI for `eth-xmss-vrf` (leanXMSS + leanVRF).
//!
//! Writes `seed.bin` (32 bytes, mode `0600` on Unix), `public_key.bin` (40 bytes), and
//! `cache.bin` (tree cache for `SecretKey::from_cache_bytes`) into `--out <DIR>`, ready to be
//! loaded by the Rust crate or any language binding.

use std::env;
use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, IsTerminal, Write};
use std::num::NonZeroUsize;
use std::ops::RangeInclusive;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use eth_xmss_vrf::{KeygenOptions, SEED_LEN, Seed, vrf, xmss};
use zeroize::Zeroizing;

const USAGE: &str = "\
Usage:
  eth-xmss-vrf xmss keygen --out <DIR> [--b <0..=32>] [--seed-file <PATH>] [--threads <N>] [--progress | --no-progress] [--gpu] [--force]
  eth-xmss-vrf vrf  keygen --out <DIR> [--first <u32> --last <u32>] [--seed-file <PATH>] [--threads <N>] [--progress | --no-progress] [--gpu] [--force]

XMSS options:
  --b <0..=32>        Tree pruning height (2^b leaves; default: 32)

VRF options:
  --first <u32>       First slot covered (inclusive; must be paired with --last)
  --last <u32>        Last slot covered (inclusive; must be paired with --first)

Common options:
  --out <DIR>         Output directory for seed.bin, public_key.bin, and cache.bin
  --seed-file <PATH>  Read a 32-byte raw seed from PATH instead of generating one
  --threads <N>       CPU worker thread count (>= 1; default: available parallelism; not with --gpu)
  --progress          Force progress updates on stderr (auto-enabled on TTY)
  --no-progress       Disable progress updates on stderr
  --gpu               Use wgpu GPU acceleration (requires building with --features cli,gpu)
  --force             Overwrite existing files in --out sequentially (use a fresh --out directory for atomic cutover)

  -h, --help          Show this help message";

#[derive(Debug, PartialEq)]
enum Scheme<Slots = RangeInclusive<u32>> {
    Xmss(u32),
    Vrf(Slots),
}

#[derive(Debug, PartialEq)]
enum Backend {
    Cpu(Option<NonZeroUsize>),
    #[cfg(feature = "gpu")]
    Gpu,
}

struct Keygen {
    scheme: Scheme,
    backend: Backend,
    out_dir: PathBuf,
    seed_file: Option<PathBuf>,
    progress: Option<bool>,
    force: bool,
}

// None requests help, at any command depth. Only the parser sees unpaired slot bounds
// or a possible conflict between --threads and --gpu.
fn parse(cmd: &str, mut args: impl Iterator<Item = String>) -> Result<Option<Keygen>, String> {
    let mut scheme = match cmd {
        "xmss" => Scheme::Xmss(xmss::LOG_LIFETIME as u32),
        "vrf" => Scheme::Vrf((None, None)),
        "-h" | "--help" => return Ok(None),
        other => return Err(format!("unknown subcommand '{other}'\n\n{USAGE}")),
    };
    match args.next().as_deref() {
        Some("keygen") => {}
        Some("-h" | "--help") => return Ok(None),
        None => return Err(format!("missing {cmd} subcommand\n\n{USAGE}")),
        Some(other) => return Err(format!("unknown {cmd} subcommand '{other}'\n\n{USAGE}")),
    }

    let (mut out_dir, mut seed_file, mut progress) = (None, None, None);
    let (mut threads, mut gpu, mut force) = (None, false, false);
    while let Some(flag) = args.next() {
        let mut value = |what: &str| args.next().ok_or_else(|| format!("{flag} requires {what}"));
        match (flag.as_str(), &mut scheme) {
            ("-h" | "--help", _) => return Ok(None),
            ("--out", _) => out_dir = Some(PathBuf::from(value("a directory path")?)),
            ("--seed-file", _) => seed_file = Some(PathBuf::from(value("a file path")?)),
            ("--progress", _) => progress = Some(true),
            ("--no-progress", _) => progress = Some(false),
            ("--force", _) => force = true,
            ("--gpu", _) => gpu = true,
            ("--threads", _) => {
                let val = value("a positive integer")?;
                let n = val
                    .parse()
                    .map_err(|_| format!("invalid --threads value '{val}': expected positive integer"))?;
                threads = Some(NonZeroUsize::new(n).ok_or("--threads must be at least 1, got 0")?);
            }
            ("--b", Scheme::Xmss(b)) => {
                let val = value("an integer in 0..=32")?;
                *b = val
                    .parse()
                    .map_err(|_| format!("invalid --b value '{val}': expected 0..=32"))?;
                if *b > xmss::LOG_LIFETIME as u32 {
                    return Err(format!("--b must be at most {}, got {b}", xmss::LOG_LIFETIME));
                }
            }
            ("--first", Scheme::Vrf((slot, _))) | ("--last", Scheme::Vrf((_, slot))) => {
                let val = value("a u32 slot")?;
                *slot = Some(
                    val.parse()
                        .map_err(|_| format!("invalid {flag} value '{val}': expected u32"))?,
                );
            }
            _ => return Err(format!("unknown argument: {flag}")),
        }
    }

    let scheme = match scheme {
        Scheme::Xmss(b) => Scheme::Xmss(b),
        Scheme::Vrf((None, None)) => Scheme::Vrf(0..=u32::MAX),
        Scheme::Vrf((Some(first), Some(last))) => {
            if first > last {
                return Err(format!("--first ({first}) must be <= --last ({last})"));
            }
            Scheme::Vrf(first..=last)
        }
        Scheme::Vrf(_) => return Err("--first and --last must be specified together".into()),
    };
    if gpu && threads.is_some() {
        return Err("--threads cannot be used with --gpu".into());
    }
    let out_dir = out_dir.ok_or("missing required --out <DIR>")?;
    let backend = if gpu {
        #[cfg(not(feature = "gpu"))]
        return Err(format!(
            "--gpu requires building with --features cli,gpu \
             (e.g. `cargo run --release --features cli,gpu -- {cmd} keygen ...`)"
        ));
        #[cfg(feature = "gpu")]
        Backend::Gpu
    } else {
        Backend::Cpu(threads)
    };
    Ok(Some(Keygen {
        scheme,
        backend,
        out_dir,
        seed_file,
        progress,
        force,
    }))
}

fn format_duration(d: Duration) -> String {
    let secs = d.as_secs();
    if secs >= 3600 {
        format!("{}h{:02}m{:02}s", secs / 3600, (secs % 3600) / 60, secs % 60)
    } else if secs >= 60 {
        format!("{}m{:02}s", secs / 60, secs % 60)
    } else {
        format!("{secs}s")
    }
}

fn format_progress(done: u64, total: u64, elapsed: Duration) -> String {
    let percent = if total == 0 {
        100.0
    } else {
        (done as f64 * 100.0 / total as f64).min(100.0)
    };
    let elapsed_str = format_duration(elapsed);
    if done > 0 && done < total {
        let remaining_secs = elapsed.as_secs_f64() * (total - done) as f64 / done as f64;
        let eta_str = format_duration(Duration::from_secs_f64(remaining_secs.max(0.0)));
        format!("Progress: {percent:5.1}% (elapsed {elapsed_str}, eta ~{eta_str})")
    } else {
        format!("Progress: {percent:5.1}% (elapsed {elapsed_str})")
    }
}

const LOCK_FILE_NAME: &str = ".keygen.lock";

// Arm cleanup only after exclusive creation. Locks stay armed; outputs are committed
// only after all three writes succeed, in cache/public key/seed order.
#[derive(Debug)]
struct Pending<'a> {
    path: &'a Path,
    committed: bool,
}

impl Drop for Pending<'_> {
    fn drop(&mut self) {
        if !self.committed {
            let _ = fs::remove_file(self.path);
        }
    }
}

struct KeyFiles<'a> {
    dir: &'a Path,
    lock: PathBuf,
    seed: PathBuf,
    pk: PathBuf,
    cache: PathBuf,
}

impl<'a> KeyFiles<'a> {
    fn new(dir: &'a Path) -> Self {
        Self {
            dir,
            lock: dir.join(LOCK_FILE_NAME),
            seed: dir.join("seed.bin"),
            pk: dir.join("public_key.bin"),
            cache: dir.join("cache.bin"),
        }
    }

    fn lock(&self, force: bool) -> Result<Pending<'_>, String> {
        let dir = self.dir.display();
        fs::create_dir_all(self.dir).map_err(|e| format!("failed to create {dir}: {e}"))?;
        let path = self.lock.display();
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&self.lock)
            .map_err(|e| match e.kind() {
                ErrorKind::AlreadyExists => format!(
                    "output directory {dir} is locked by another keygen process ({path} exists; \
                 remove it if a previous process crashed)"
                ),
                _ => format!("failed to create lockfile {path}: {e}"),
            })?;
        let lock = Pending {
            path: &self.lock,
            committed: false,
        };
        let _ = writeln!(file, "pid={}", std::process::id());
        drop(file);

        if !force {
            for path in [&self.seed, &self.pk, &self.cache] {
                if path.exists() {
                    return Err(format!("{} already exists (pass --force to overwrite)", path.display()));
                }
            }
        }
        Ok(lock)
    }

    fn write(&self, seed: &[u8], pk: &[u8], cache: &[u8], force: bool) -> Result<(), String> {
        let destinations = [&self.cache, &self.pk, &self.seed];
        let temps = force.then(|| {
            let pid = std::process::id();
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            destinations.map(|dst| {
                let name = dst.file_name().unwrap().to_string_lossy();
                dst.with_file_name(format!(".{name}.tmp.{pid}.{nanos}"))
            })
        });
        let [cache_path, pk_path, seed_path] = temps.as_ref().map_or(destinations, |t| t.each_ref());
        let staged = [
            write_new_file(cache_path, cache, false)?,
            write_new_file(pk_path, pk, false)?,
            write_new_file(seed_path, seed, true)?,
        ];

        // Never replace an existing file until all writes and syncs succeeded.
        // Renames are sequential, not atomic as a group. Replace the seed last.
        for (mut file, dst) in staged.into_iter().zip(destinations) {
            if force {
                fs::rename(file.path, dst)
                    .map_err(|e| format!("failed to replace {} with {}: {e}", dst.display(), file.path.display()))?;
            }
            file.committed = true;
        }
        #[cfg(unix)]
        sync_dir(self.dir)?;
        Ok(())
    }
}

fn write_new_file_with(
    path: &Path,
    secret: bool,
    write: impl FnOnce(&mut fs::File) -> Result<(), String>,
) -> Result<Pending<'_>, String> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    if secret {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    #[cfg(not(unix))]
    let _ = secret;

    let name = path.display();
    let file = opts.open(path).map_err(|e| format!("failed to open {name}: {e}"))?;
    let pending = Pending { path, committed: false };
    let mut file = file; // Close before removing on failure, including on Windows.
    #[cfg(unix)]
    if secret {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("failed to set 0600 permissions on {name}: {e}"))?;
    }
    write(&mut file)?;
    file.sync_all().map_err(|e| format!("failed to sync {name}: {e}"))?;
    Ok(pending)
}

fn write_new_file<'a>(path: &'a Path, data: &[u8], secret: bool) -> Result<Pending<'a>, String> {
    write_new_file_with(path, secret, |file| {
        file.write_all(data)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))
    })
}

#[cfg(unix)]
fn sync_dir(dir: &Path) -> Result<(), String> {
    let dir = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    let file = fs::File::open(dir).map_err(|e| format!("failed to open directory {} for sync: {e}", dir.display()))?;
    match file.sync_all() {
        // Some filesystems do not support fsync on directory descriptors.
        Err(e) if matches!(e.kind(), ErrorKind::InvalidInput | ErrorKind::Unsupported) => Ok(()),
        Err(e) => Err(format!("failed to sync directory {}: {e}", dir.display())),
        Ok(()) => Ok(()),
    }
}

fn load_seed(path: Option<&Path>) -> Result<Zeroizing<Seed>, String> {
    let mut seed = Zeroizing::new([0; SEED_LEN]);
    if let Some(path) = path {
        let raw = Zeroizing::new(fs::read(path).map_err(|e| format!("failed to read seed {}: {e}", path.display()))?);
        if raw.len() != SEED_LEN {
            return Err(format!(
                "seed file {} must be {SEED_LEN} bytes, got {}",
                path.display(),
                raw.len()
            ));
        }
        seed.copy_from_slice(&raw);
    } else {
        getrandom::fill(&mut *seed).map_err(|e| format!("operating system failed to provide randomness: {e}"))?;
    }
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

struct GeneratedKey {
    pk: [u8; xmss::PUBLIC_KEY_LEN],
    cache: Vec<u8>,
    range_label: &'static str,
    range: RangeInclusive<u32>,
}

impl std::fmt::Display for Scheme {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Xmss(b) => write!(f, "leanXMSS key (b={b}, 2^{b} leaves)"),
            Self::Vrf(slots) => write!(f, "leanVRF key (slots {}..={})", slots.start(), slots.end()),
        }
    }
}

fn generate(
    scheme: Scheme,
    backend: Backend,
    seed: &Seed,
    options: KeygenOptions<'_>,
) -> Result<GeneratedKey, eth_xmss_vrf::Error> {
    let xmss_key = |key: xmss::SecretKey| GeneratedKey {
        pk: key.public_key().to_bytes(),
        cache: key.cache_to_bytes(),
        range_label: "leaf_indices:",
        range: key.leaf_indices(),
    };
    let vrf_key = |key: vrf::SecretKey| GeneratedKey {
        pk: key.public_key().to_bytes(),
        cache: key.cache_to_bytes(),
        range_label: "slots:",
        range: key.slots(),
    };
    match backend {
        Backend::Cpu(requested) => {
            let threads =
                requested.unwrap_or_else(|| std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN));
            if threads.get() == 1 {
                eprintln!("Generating {scheme} on CPU (1 thread)...");
            } else {
                eprintln!("Generating {scheme} on CPU (up to {threads} threads)...");
            }
            let options = options.with_threads(threads);
            match scheme {
                Scheme::Xmss(b) => xmss::SecretKey::from_seed_with_options(seed, b, options).map(xmss_key),
                Scheme::Vrf(slots) => vrf::SecretKey::from_seed_with_options(seed, slots, options).map(vrf_key),
            }
        }
        #[cfg(feature = "gpu")]
        Backend::Gpu => {
            let gpu = eth_xmss_vrf::GpuKeygen::new()?;
            eprintln!(
                "Generating {scheme} on GPU ({} via {})...",
                gpu.adapter_name(),
                gpu.backend_name()
            );
            match scheme {
                Scheme::Xmss(b) => xmss::SecretKey::from_seed_gpu_with_options(&gpu, seed, b, options).map(xmss_key),
                Scheme::Vrf(slots) => {
                    vrf::SecretKey::from_seed_gpu_with_options(&gpu, seed, slots, options).map(vrf_key)
                }
            }
        }
    }
}

fn run(cmd: &str, args: impl Iterator<Item = String>) -> Result<(), String> {
    let Some(args) = parse(cmd, args)? else {
        println!("{USAGE}");
        return Ok(());
    };
    let files = KeyFiles::new(&args.out_dir);
    let _lock = files.lock(args.force)?;
    let seed = load_seed(args.seed_file.as_deref())?;

    let is_tty = std::io::stderr().is_terminal();
    let mut printed_progress = false;
    let start = Instant::now();
    let mut options = KeygenOptions::new();
    if args.progress.unwrap_or(is_tty) {
        options = options.with_progress(|done, total| {
            let line = format_progress(done, total, start.elapsed());
            if is_tty {
                eprint!("\r{line}\x1b[K");
                let _ = std::io::stderr().flush();
                printed_progress = true;
            } else {
                eprintln!("{line}");
            }
        });
    }
    let generated = generate(args.scheme, args.backend, &seed, options);
    if printed_progress {
        eprintln!();
    }
    let key = generated.map_err(|e| e.to_string())?;
    let elapsed = start.elapsed();

    files.write(&*seed, &key.pk, &key.cache, args.force)?;
    drop(seed);
    println!("public_key:   {}", hex(&key.pk));
    println!("{:<13} {}..={}", key.range_label, key.range.start(), key.range.end());
    println!("elapsed:      {:.3}s", elapsed.as_secs_f64());
    println!("seed_file:    {}", files.seed.display());
    println!("pubkey_file:  {}", files.pk.display());
    println!("cache_file:   {} ({} bytes)", files.cache.display(), key.cache.len());
    Ok(())
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let Some(cmd) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };
    match run(&cmd, args) {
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
        let dir = env::temp_dir().join(format!("eth-xmss-vrf-cli-test-{name}-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn write_key_files_stages_force_replacement_and_cleans_temps() {
        let dir = test_dir("force-replace");
        let files = KeyFiles::new(&dir);
        files.write(b"old-seed", b"old-pk", b"old-cache", false).unwrap();
        // Without --force, existing files are rejected and left untouched.
        assert!(files.write(b"new-seed", b"new-pk", b"new-cache", false).is_err());
        assert_eq!(fs::read(&files.seed).unwrap(), b"old-seed");

        // With --force, all three files are replaced and no temp files remain.
        files.write(b"new-seed", b"new-pk", b"new-cache", true).unwrap();
        assert_eq!(fs::read(&files.seed).unwrap(), b"new-seed");
        assert_eq!(fs::read(&files.pk).unwrap(), b"new-pk");
        assert_eq!(fs::read(&files.cache).unwrap(), b"new-cache");
        let entries: Vec<_> = fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert_eq!(entries.len(), 3, "unexpected leftover temp files: {entries:?}");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn write_key_files_preserves_existing_seed_on_staging_failure() {
        let dir = test_dir("preserve-on-error");
        let files = KeyFiles::new(&dir);
        files.write(b"orig-seed", b"orig-pk", b"orig-cache", false).unwrap();

        // Fail both before and after staging a sibling file.
        let missing = dir.join("missing-subdir");
        for bad in [
            KeyFiles {
                cache: missing.join("cache.bin"),
                ..KeyFiles::new(&dir)
            },
            KeyFiles {
                pk: missing.join("public_key.bin"),
                ..KeyFiles::new(&dir)
            },
        ] {
            assert!(bad.write(b"new-seed", b"new-pk", b"new-cache", true).is_err());
            assert_eq!(fs::read(&files.seed).unwrap(), b"orig-seed");
            assert_eq!(fs::read(&files.pk).unwrap(), b"orig-pk");
            assert_eq!(fs::read(&files.cache).unwrap(), b"orig-cache");
            assert_eq!(fs::read_dir(&dir).unwrap().count(), 3);
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn failed_replacement_keeps_committed_cache_and_original_seed() {
        let dir = test_dir("rename-error");
        let files = KeyFiles::new(&dir);
        fs::write(&files.seed, b"original").unwrap();
        fs::create_dir(&files.pk).unwrap(); // Block the second rename.
        assert!(
            files
                .write(b"new", b"pk", b"cache", true)
                .unwrap_err()
                .contains("failed to replace")
        );
        assert_eq!(fs::read(&files.cache).unwrap(), b"cache");
        assert_eq!(fs::read(&files.seed).unwrap(), b"original");
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 3);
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
        fs::write(&target, b"existing").unwrap();
        assert!(write_new_file(&target, b"replacement", false).is_err());
        assert_eq!(fs::read(&target).unwrap(), b"existing");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn output_dir_lock_rejects_concurrent_runs_and_cleans_up() {
        let dir = test_dir("lockfile");
        let lock_path = dir.join(LOCK_FILE_NAME);

        let files = KeyFiles::new(&dir);
        let lock = files.lock(true).unwrap();
        assert!(lock_path.exists());

        // A second concurrent attempt (even with --force) is rejected without removing the lock.
        let dir_clone = dir.clone();
        let err = std::thread::spawn(move || KeyFiles::new(&dir_clone).lock(true).unwrap_err())
            .join()
            .unwrap();
        assert!(
            err.contains("is locked by another keygen process"),
            "unexpected error: {err}"
        );
        assert!(lock_path.exists());

        drop(lock);
        assert!(!lock_path.exists(), "lockfile must be removed when guard drops");

        // Once released, acquiring again succeeds and running keygen leaves only the 3 key files.
        let seed_file = dir.join("input_seed.bin");
        fs::write(&seed_file, [0x42u8; SEED_LEN]).unwrap();
        let out_dir = dir.join("out");
        run(
            "xmss",
            [
                "keygen",
                "--out",
                out_dir.to_str().unwrap(),
                "--seed-file",
                seed_file.to_str().unwrap(),
                "--threads",
                "1",
                "--no-progress",
                "--b",
                "2",
            ]
            .into_iter()
            .map(str::to_owned),
        )
        .unwrap();
        assert_eq!(fs::read(out_dir.join("seed.bin")).unwrap(), [0x42; SEED_LEN]);
        let mut names: Vec<_> = fs::read_dir(&out_dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, vec!["cache.bin", "public_key.bin", "seed.bin"]);

        let _ = fs::remove_dir_all(&dir);
    }

    fn keygen(cmd: &str, flags: &[&str]) -> Result<Keygen, String> {
        let args = ["keygen", "--out", "/tmp/x"].into_iter().chain(flags.iter().copied());
        parse(cmd, args.map(str::to_owned))?.ok_or_else(|| "unexpected help".into())
    }

    #[test]
    fn parse_args_accepts_and_validates_threads() {
        for (cmd, flags) in [
            ("xmss", &["--b", "11", "--threads", "2", "--progress"][..]),
            ("vrf", &["--first", "0", "--last", "10", "--threads", "2", "--progress"]),
        ] {
            let args = keygen(cmd, flags).unwrap();
            assert_eq!(args.backend, Backend::Cpu(NonZeroUsize::new(2)));
            assert_eq!(args.progress, Some(true));
            assert_eq!(
                keygen(cmd, &["--progress", "--no-progress"]).unwrap().progress,
                Some(false)
            );
            assert_eq!(keygen(cmd, &[]).unwrap().progress, None);
            let err = |flags: &[&str]| keygen(cmd, flags).err().unwrap();
            assert!(err(&["--threads", "0"]).contains("at least 1"));
            assert!(err(&["--threads", "abc"]).contains("invalid --threads"));
            assert!(err(&["--threads"]).contains("requires a positive integer"));
            for flags in [["--gpu", "--threads", "2"], ["--threads", "2", "--gpu"]] {
                assert!(err(&flags).contains("--threads cannot be used with --gpu"));
            }
        }
    }

    #[test]
    fn only_scheme_specific_bounds_are_accepted() {
        assert_eq!(keygen("xmss", &[]).unwrap().scheme, Scheme::Xmss(32));
        assert_eq!(keygen("vrf", &[]).unwrap().scheme, Scheme::Vrf(0..=u32::MAX));
        assert_eq!(
            keygen("vrf", &["--last", "9", "--first", "3"]).unwrap().scheme,
            Scheme::Vrf(3..=9)
        );
        assert!(keygen("xmss", &["--b", "33"]).is_err());
        assert!(keygen("xmss", &["--first", "1", "--last", "3"]).is_err());
        assert!(keygen("vrf", &["--b", "1"]).is_err());
        assert!(keygen("vrf", &["--first", "1"]).is_err());
        assert!(keygen("vrf", &["--last", "1"]).is_err());
        assert!(keygen("vrf", &["--first", "5", "--last", "4"]).is_err());
    }

    #[test]
    fn format_progress_reports_percent_elapsed_and_eta() {
        assert_eq!(
            format_progress(0, 100, Duration::from_secs(0)),
            "Progress:   0.0% (elapsed 0s)"
        );
        assert_eq!(
            format_progress(25, 100, Duration::from_secs(10)),
            "Progress:  25.0% (elapsed 10s, eta ~30s)"
        );
        assert_eq!(
            format_progress(1, 2, Duration::from_secs(3665)),
            "Progress:  50.0% (elapsed 1h01m05s, eta ~1h01m05s)"
        );
        assert_eq!(
            format_progress(100, 100, Duration::from_secs(90)),
            "Progress: 100.0% (elapsed 1m30s)"
        );
        assert_eq!(
            format_progress(0, 0, Duration::from_secs(0)),
            "Progress: 100.0% (elapsed 0s)"
        );
    }
}
