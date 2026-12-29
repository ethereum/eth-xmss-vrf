from concurrent.futures import ThreadPoolExecutor

import pytest

import eth_xmss_vrf_gpu as exv_gpu

EXPECTED_EXPORTS = [
    "__version__",
    "SEED_LEN",
    "XMSS_PUBLIC_KEY_LEN",
    "XMSS_LOG_LIFETIME",
    "VRF_PUBLIC_KEY_LEN",
    "VRF_TREE_DEPTH",
    "EthXmssVrfGpuError",
    "GpuKeygen",
]


def test_exports_version_and_constants():
    assert list(exv_gpu.__all__) == EXPECTED_EXPORTS
    for name in EXPECTED_EXPORTS:
        assert hasattr(exv_gpu, name)
    assert isinstance(exv_gpu.__version__, str) and len(exv_gpu.__version__) > 0
    assert (
        exv_gpu.SEED_LEN,
        exv_gpu.XMSS_PUBLIC_KEY_LEN,
        exv_gpu.XMSS_LOG_LIFETIME,
        exv_gpu.VRF_PUBLIC_KEY_LEN,
        exv_gpu.VRF_TREE_DEPTH,
    ) == (32, 40, 32, 40, 32)
    assert issubclass(exv_gpu.EthXmssVrfGpuError, Exception)


VRF_RANGES = [
    (0, 0),
    (100, 1_999),
    (0, (1 << 19) - 1),
    (37, (1 << 19) + 123),
    (0, 1 << 20),  # 2^20 + 1 slots -> level=11, fold_steps=1
    ((1 << 32) - (1 << 19) - 13, (1 << 32) - 1),
    ((1 << 32) - 1, (1 << 32) - 1),
]


def _gpu_or_skip() -> exv_gpu.GpuKeygen:
    try:
        return exv_gpu.GpuKeygen()
    except exv_gpu.EthXmssVrfGpuError as exc:
        assert len(str(exc)) > 0
        pytest.skip(f"no GPU adapter available: {exc}")


def test_gpu_keygen_and_validation():
    gpu = _gpu_or_skip()

    assert isinstance(gpu.adapter_name, str) and len(gpu.adapter_name) > 0
    assert isinstance(gpu.backend_name, str) and len(gpu.backend_name) > 0
    rep = repr(gpu)
    assert "GpuKeygen(" in rep
    assert gpu.adapter_name in rep
    assert gpu.backend_name in rep

    seed = b"\x3a" * exv_gpu.SEED_LEN

    # XMSS keygen + argument validation
    for log_lifetime in (0, 4, 10):
        pk, cache = gpu.xmss_keygen(seed, log_lifetime)
        assert isinstance(pk, bytes) and len(pk) == exv_gpu.XMSS_PUBLIC_KEY_LEN
        assert isinstance(cache, bytes) and len(cache) > 0

    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        gpu.xmss_keygen(seed[:-1], 4)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        gpu.xmss_keygen(seed + b"\x00", 4)
    with pytest.raises(ValueError):
        gpu.xmss_keygen(seed, 33)
    with pytest.raises(OverflowError):
        gpu.xmss_keygen(seed, -1)
    with pytest.raises(OverflowError):
        gpu.xmss_keygen(seed, 2**32)

    # VRF keygen (CPU fallback, aligned level=10, unaligned level=10, level=11 fold_steps=1, high u32::MAX)
    for first, last in VRF_RANGES:
        pk, cache = gpu.vrf_keygen(seed, first, last)
        assert isinstance(pk, bytes) and len(pk) == exv_gpu.VRF_PUBLIC_KEY_LEN
        assert isinstance(cache, bytes) and len(cache) > 0

    # Concurrent XMSS + VRF calls sharing one GpuKeygen instance
    seed2 = b"\x5c" * exv_gpu.SEED_LEN
    with ThreadPoolExecutor(max_workers=2) as pool:
        f_xmss = pool.submit(gpu.xmss_keygen, seed, 10)
        f_vrf = pool.submit(gpu.vrf_keygen, seed2, 0, (1 << 19) - 1)
        conc_xmss = f_xmss.result()
        conc_vrf = f_vrf.result()
    assert conc_xmss == gpu.xmss_keygen(seed, 10)
    assert conc_vrf == gpu.vrf_keygen(seed2, 0, (1 << 19) - 1)

    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        gpu.vrf_keygen(seed[:-1], 0, 10)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        gpu.vrf_keygen(seed + b"\x00", 0, 10)
    with pytest.raises(ValueError):
        gpu.vrf_keygen(seed, 10, 5)
    with pytest.raises(OverflowError):
        gpu.vrf_keygen(seed, -1, 10)
    with pytest.raises(OverflowError):
        gpu.vrf_keygen(seed, 0, 2**32)


def test_cross_package_interop():
    exv = pytest.importorskip("eth_xmss_vrf")
    gpu = _gpu_or_skip()
    seed = b"\x3a" * exv_gpu.SEED_LEN

    # Cross-package XMSS interop
    message = b"\x42" * exv.XMSS_MESSAGE_LEN
    for log_lifetime in (0, 4, 10):
        pk, cache = gpu.xmss_keygen(seed, log_lifetime)
        cpu_sk = exv.XmssSecretKey.from_seed(seed, log_lifetime)
        assert pk == cpu_sk.public_key
        assert cache == cpu_sk.cache_to_bytes()

        loaded = exv.XmssSecretKey.from_cache_bytes(seed, pk, cache)
        assert loaded.public_key == pk
        assert loaded.cache_to_bytes() == cache
        for leaf_index in {0, (1 << log_lifetime) - 1}:
            sig = loaded.sign(message, leaf_index)
            assert exv.xmss_verify(pk, message, sig) is True

    # Cross-package VRF interop
    for first, last in VRF_RANGES:
        pk, cache = gpu.vrf_keygen(seed, first, last)
        cpu_sk = exv.VrfSecretKey.from_seed(seed, first, last)
        assert pk == cpu_sk.public_key
        assert cache == cpu_sk.cache_to_bytes()

        loaded = exv.VrfSecretKey.from_cache_bytes(seed, pk, cache)
        assert loaded.public_key == pk
        assert loaded.cache_to_bytes() == cache
        mid = first + (last - first) // 2
        for slot in {first, mid, last}:
            proof = loaded.prove(slot)
            assert exv.vrf_verify(pk, slot, proof) is True
