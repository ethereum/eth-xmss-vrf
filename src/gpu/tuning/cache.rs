//! Best-effort per-user cache. Only built-in kernel and batch choices are accepted.

use std::env;
use std::fs::{self, File};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use super::{Kernel, batches, kernels};
use crate::gpu::{
    XMSS_COMPLEMENTED_WGSL, XMSS_FOLD_WGSL, XMSS_HYBRID_WGSL, XMSS_INDEXED_WGSL, XMSS_MUL_ADD_WGSL, XMSS_PAIRED_WGSL,
    XMSS_STREAMED_WGSL, XMSS_WGSL,
};

fn directory() -> Option<PathBuf> {
    let dir = |name| env::var_os(name).map(PathBuf::from).filter(|p| p.is_absolute());
    if let Some(path) = env::var_os("ETH_XMSS_VRF_GPU_CACHE_DIR") {
        let path = PathBuf::from(path);
        return path.is_absolute().then_some(path);
    }
    let base = if cfg!(windows) {
        dir("LOCALAPPDATA")?
    } else if cfg!(target_os = "macos") {
        dir("HOME")?.join("Library/Caches")
    } else {
        dir("XDG_CACHE_HOME").or_else(|| dir("HOME").map(|p| p.join(".cache")))?
    };
    Some(base.join("eth-xmss-vrf"))
}

pub(super) fn path(info: &wgpu::AdapterInfo, threads: usize) -> Option<PathBuf> {
    Some(directory()?.join(format!("xmss-{:016x}.txt", fingerprint(info, threads))))
}

pub(super) fn fingerprint(info: &wgpu::AdapterInfo, threads: usize) -> u64 {
    // Includes backend, driver, PCI identity where available, and shader sources.
    // Bump the schema for policy changes. Hash changes across Rust versions only cause a miss.
    let mut hash = DefaultHasher::new();
    (
        ("xmss-v4", threads),
        env!("CARGO_PKG_VERSION"),
        env::consts::OS,
        env::consts::ARCH,
        info,
        XMSS_WGSL,
        XMSS_FOLD_WGSL,
        XMSS_STREAMED_WGSL,
        XMSS_COMPLEMENTED_WGSL,
        XMSS_MUL_ADD_WGSL,
        XMSS_PAIRED_WGSL,
        XMSS_HYBRID_WGSL,
    )
        .hash(&mut hash);
    // Retune only Metal adapters when the indexed candidate changes.
    if info.backend == wgpu::Backend::Metal {
        XMSS_INDEXED_WGSL.hash(&mut hash);
    }
    hash.finish()
}

fn record(kernel: Kernel, batch: u32) -> String {
    match kernel {
        Kernel::Portable => format!("portable {batch}\n"),
        Kernel::Streamed(width) => format!("streamed {width} {batch}\n"),
        Kernel::Complemented(width) => format!("complemented {width} {batch}\n"),
        Kernel::MulAdd(width) => format!("mul-add {width} {batch}\n"),
        Kernel::Paired(width) => format!("paired {width} {batch}\n"),
        Kernel::Indexed(width) => format!("indexed {width} {batch}\n"),
        Kernel::Hybrid(width) => format!("hybrid {width} {batch}\n"),
    }
}

pub(super) fn load(path: &Path, limit: u32, backend: wgpu::Backend) -> Option<(Kernel, u32)> {
    if !path.symlink_metadata().ok()?.is_file() {
        return None;
    }
    let mut data = String::new();
    File::open(path).ok()?.take(64).read_to_string(&mut data).ok()?;
    parse(&data, limit, backend)
}

fn parse(data: &str, limit: u32, backend: wgpu::Backend) -> Option<(Kernel, u32)> {
    for kernel in kernels(backend) {
        for batch in batches(limit) {
            if data == record(kernel, batch) {
                return Some((kernel, batch));
            }
        }
    }
    None
}

pub(super) fn store(path: &Path, kernel: Kernel, batch: u32) -> io::Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    // A racing process sees either a complete record or a cache miss.
    let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
    let mut file = File::create_new(&tmp)?;
    let result = file.write_all(record(kernel, batch).as_bytes());
    drop(file);
    let result = result.and_then(|()| fs::rename(&tmp, path));
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu::{MAX_XMSS_BATCH_NODES_CONSERVATIVE, MAX_XMSS_BATCH_NODES_DISCRETE};
    use wgpu::Backend::{Dx12, Metal, Vulkan};

    #[test]
    fn only_supported_records_can_be_loaded() {
        let small = MAX_XMSS_BATCH_NODES_CONSERVATIVE;
        let large = MAX_XMSS_BATCH_NODES_DISCRETE;
        for limit in [small, large] {
            for kernel in crate::gpu::tuning::KERNELS {
                for batch in batches(limit) {
                    assert!(batch != 0 && batch <= limit);
                    let data = record(kernel, batch);
                    for backend in [Vulkan, Dx12, Metal] {
                        let supported = match kernel {
                            Kernel::Hybrid(_) | Kernel::Indexed(_) => backend == Metal,
                            Kernel::Paired(_) => backend == Dx12,
                            Kernel::MulAdd(_) => backend == Vulkan,
                            _ => true,
                        };
                        let expected = supported.then_some((kernel, batch));
                        assert_eq!(parse(&data, limit, backend), expected);
                    }
                }
            }
        }
        assert_eq!(parse(&record(Kernel::Portable, large), small, Metal), None);
        assert_eq!(parse(&record(Kernel::Hybrid(128), large), small, Metal), None);
        for bad in [
            "",
            "streamed 32 256\n",
            "complemented 32 8\n",
            "complemented 128 3\n",
            "complemented 64 32\nextra",
            "mul-add 32 85\n",
            "mul-add 256 84\n",
            "indexed 128 16\n",
            "indexed 64 3\n",
            "indexed 64 16\nextra",
            "paired 32 8\n",
            "paired 128 3\n",
            "paired 64 32\nextra",
            "hybrid 32 64\n",
            "hybrid 128 0\n",
            "hybrid 64 64\nmore",
            "portable 0\n",
            "portable 256",
            "portable 256\nmore",
            "portable 4294967295\n",
        ] {
            for backend in [Vulkan, Dx12, Metal] {
                assert_eq!(parse(bad, large, backend), None);
            }
        }
    }

    #[test]
    fn incomplete_or_unwritable_cache_is_optional() {
        let root = env::temp_dir().join(format!("eth-xmss-vrf-test-{:016x}", rand::random::<u64>()));
        fs::create_dir(&root).unwrap();
        let path = root.join("test.txt");
        let limit = MAX_XMSS_BATCH_NODES_DISCRETE;
        assert_eq!(load(&path, limit, Metal), None);
        fs::write(&path, [0xff; 1024]).unwrap();
        assert_eq!(load(&path, limit, Metal), None);
        store(&path, Kernel::Hybrid(128), limit).unwrap();
        assert_eq!(load(&path, limit, Metal), Some((Kernel::Hybrid(128), limit)));
        assert_eq!(load(&path, limit, Vulkan), None);
        assert!(store(&path.join("child"), Kernel::Portable, limit).is_err());
        assert_eq!(load(&path, limit, Metal), Some((Kernel::Hybrid(128), limit)));
        fs::remove_file(path).unwrap();
        fs::remove_dir(root).unwrap();
    }
}
