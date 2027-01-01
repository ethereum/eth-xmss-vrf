from concurrent.futures import ThreadPoolExecutor
import gc
import sys
import threading
import warnings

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
    "KeygenCancelledError",
    "GpuKeygen",
]

VRF_RANGES = [
    (0, 0),
    (100, 1_999),
    (0, (1 << 19) - 1),
    (37, (1 << 19) + 123),
    (0, 1 << 20),  # 2^20 + 1 slots -> level=11, fold_steps=1
    ((1 << 32) - (1 << 19) - 13, (1 << 32) - 1),
    ((1 << 32) - 1, (1 << 32) - 1),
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
    assert issubclass(exv_gpu.KeygenCancelledError, exv_gpu.EthXmssVrfGpuError)


def _gpu_or_skip() -> exv_gpu.GpuKeygen:
    # XMSS keygen crashes with WARP on the Windows CI runners. Reject software
    # adapters before shader compilation while still testing hardware GPUs.
    allow_software = sys.platform != "win32"
    try:
        return exv_gpu.GpuKeygen(allow_software=allow_software)
    except exv_gpu.EthXmssVrfGpuError as exc:
        assert len(str(exc)) > 0
        pytest.skip(f"no usable GPU adapter: {exc}")


@pytest.fixture(autouse=True)
def _isolated_gpu_cache(tmp_path, monkeypatch):
    monkeypatch.setenv("ETH_XMSS_VRF_GPU_CACHE_DIR", str(tmp_path))
    monkeypatch.delenv("ETH_XMSS_VRF_GPU_AUTOTUNE", raising=False)


def test_gpu_keygen_and_validation(tmp_path):
    gpu = _gpu_or_skip()

    assert isinstance(gpu.adapter_name, str) and len(gpu.adapter_name) > 0
    assert isinstance(gpu.backend_name, str) and len(gpu.backend_name) > 0
    assert isinstance(gpu.is_software_adapter, bool)
    if gpu.is_software_adapter:
        # Default constructor rejects CPU software emulators unless allow_software=True.
        with pytest.raises(exv_gpu.EthXmssVrfGpuError, match="software GPU adapter"):
            exv_gpu.GpuKeygen()
    rep = repr(gpu)
    assert "GpuKeygen(" in rep
    assert gpu.adapter_name in rep
    assert gpu.backend_name in rep

    seed = b"\x3a" * exv_gpu.SEED_LEN

    assert not list(tmp_path.iterdir())

    # XMSS keygen + argument validation
    for log_lifetime in (0, 4, 13):
        pk, cache = gpu.xmss_keygen(seed, log_lifetime)
        assert isinstance(pk, bytes) and len(pk) == exv_gpu.XMSS_PUBLIC_KEY_LEN
        assert isinstance(cache, bytes) and len(cache) > 0

    if gpu.is_software_adapter:
        assert not list(tmp_path.iterdir())
    else:
        (tuning_file,) = tmp_path.glob("xmss-*.txt")
        stamp = tuning_file.stat().st_mtime_ns
        # A new context should reuse the record without rewriting it.
        assert exv_gpu.GpuKeygen().xmss_keygen(seed, 13) == (pk, cache)
        assert tuning_file.stat().st_mtime_ns == stamp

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

    # Progress & cancellation support on both XMSS and VRF GPU keygen
    caller_tid = threading.get_ident()
    xmss_events: list[tuple[int, int]] = []
    gpu.xmss_keygen(
        seed,
        13,
        on_progress=lambda done, total: (
            assert_eq(threading.get_ident(), caller_tid),
            xmss_events.append((done, total)),
        ),
    )
    assert xmss_events and xmss_events[-1] == (1, 1)

    vrf_events: list[tuple[int, int]] = []
    gpu.vrf_keygen(
        seed,
        0,
        (1 << 19) - 1,
        on_progress=lambda done, total: (
            assert_eq(threading.get_ident(), caller_tid),
            vrf_events.append((done, total)),
        ),
    )
    assert vrf_events and vrf_events[-1] == (512, 512)

    pre_cancel = threading.Event()
    pre_cancel.set()
    with pytest.raises(exv_gpu.KeygenCancelledError):
        gpu.xmss_keygen(seed, 13, cancel=pre_cancel)
    with pytest.raises(exv_gpu.KeygenCancelledError):
        gpu.vrf_keygen(seed, 0, (1 << 19) - 1, cancel=pre_cancel)
    # Parameter validation takes precedence over pre-set cancellation.
    with pytest.raises(ValueError):
        gpu.xmss_keygen(seed, 33, cancel=pre_cancel)
    with pytest.raises(ValueError):
        gpu.vrf_keygen(seed, 10, 5, cancel=pre_cancel)
    with pytest.raises(TypeError, match="on_progress must be callable"):
        gpu.xmss_keygen(seed, 4, on_progress=123)  # type: ignore[arg-type]

    import functools

    async def _async_progress(done: int, total: int) -> None:
        return None

    async def _async_gen(done: int, total: int):
        yield done

    class _AsyncCallable:
        def __init__(self) -> None:
            self.called = False

        async def __call__(self, done: int, total: int) -> None:
            self.called = True

    class _CustomAwaitable:
        def __await__(self):
            yield

    for bad_async in (_async_progress, _async_gen, functools.partial(_async_progress)):
        with pytest.raises(TypeError, match="not an async function"):
            gpu.xmss_keygen(seed, 4, on_progress=bad_async)  # type: ignore[arg-type]
        with pytest.raises(TypeError, match="not an async function"):
            gpu.vrf_keygen(seed, 0, 10, on_progress=bad_async)  # type: ignore[arg-type]

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        for bad_ret in (
            _AsyncCallable(),
            lambda d, t: _async_progress(d, t),
            lambda d, t: _async_gen(d, t),
        ):
            with pytest.raises(TypeError, match="must not return an awaitable"):
                gpu.xmss_keygen(seed, 13, on_progress=bad_ret)  # type: ignore[arg-type]
        with pytest.raises(TypeError, match="must not return an awaitable"):
            gpu.vrf_keygen(seed, 0, (1 << 19) - 1, on_progress=lambda d, t: _async_progress(d, t))
        gc.collect()
    assert not [w for w in caught if issubclass(w.category, RuntimeWarning)], (
        f"unexpected RuntimeWarning: {[str(w.message) for w in caught]}"
    )

    with pytest.raises(TypeError, match="must not return an awaitable"):
        gpu.xmss_keygen(seed, 13, on_progress=lambda d, t: _CustomAwaitable())
    # Ordinary non-None return values (e.g. tqdm.update()) remain allowed.
    gpu.xmss_keygen(seed, 4, on_progress=lambda d, t: True)
    gpu.vrf_keygen(seed, 0, 10, on_progress=lambda d, t: 1)
    with pytest.raises(TypeError, match="cancel must expose a callable is_set"):
        gpu.vrf_keygen(seed, 0, 10, cancel=123)  # type: ignore[arg-type]
    with pytest.raises(RuntimeError, match="callback boom"):
        gpu.xmss_keygen(seed, 13, on_progress=lambda _d, _t: (_ for _ in ()).throw(RuntimeError("callback boom")))

    # Concurrent XMSS + VRF calls sharing one GpuKeygen instance
    seed2 = b"\x5c" * exv_gpu.SEED_LEN
    with ThreadPoolExecutor(max_workers=2) as pool:
        f_xmss = pool.submit(gpu.xmss_keygen, seed, 13)
        f_vrf = pool.submit(gpu.vrf_keygen, seed2, 0, (1 << 19) - 1)
        conc_xmss = f_xmss.result()
        conc_vrf = f_vrf.result()
    assert conc_xmss == gpu.xmss_keygen(seed, 13)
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


def assert_eq(a: object, b: object) -> None:
    assert a == b


def test_cross_package_interop():
    exv = pytest.importorskip("eth_xmss_vrf")
    gpu = _gpu_or_skip()
    seed = b"\x3a" * exv_gpu.SEED_LEN

    # Cross-package XMSS interop
    message = b"\x42" * exv.XMSS_MESSAGE_LEN
    for log_lifetime in (0, 4, 13):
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
