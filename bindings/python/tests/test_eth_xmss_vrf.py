from concurrent.futures import ThreadPoolExecutor
import gc
import signal
import subprocess
import sys
import threading
import time
import warnings

import pytest

import eth_xmss_vrf as exv

MESSAGE = b"\x42" * exv.XMSS_MESSAGE_LEN
OTHER_MESSAGE = b"\x43" * exv.XMSS_MESSAGE_LEN
VRF_SEED = b"\x09" * exv.SEED_LEN
VRF_ROOT = bytes.fromhex(
    "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca"
)


def test_xmss_signs_and_verifies_across_range():
    key = exv.XmssSecretKey.from_seed(b"\x01" * exv.SEED_LEN, 3)
    assert key.leaf_indices == (0, 7)
    assert len(key.public_key) == exv.XMSS_PUBLIC_KEY_LEN
    assert len(key.to_bytes()) == exv.SEED_LEN
    assert "XmssSecretKey(public_key=0x" in repr(key)
    assert "01010101" not in repr(key)

    for leaf_index in (0, 2, 7):
        signature = key.sign(MESSAGE, leaf_index)
        assert len(signature) == exv.XMSS_SIGNATURE_LEN
        assert int.from_bytes(signature[:4], "big") == leaf_index
        assert exv.xmss_verify(key.public_key, MESSAGE, signature) is True

    signature = key.sign(MESSAGE, 5)
    assert exv.xmss_verify(key.public_key, OTHER_MESSAGE, signature) is False

    moved = (6).to_bytes(4, "big") + signature[4:]
    assert exv.xmss_verify(key.public_key, MESSAGE, moved) is False

    with pytest.raises(ValueError):
        exv.xmss_verify(key.public_key[:-1], MESSAGE, signature)
    with pytest.raises(ValueError):
        exv.xmss_verify(key.public_key, MESSAGE[:-1], signature)
    with pytest.raises(ValueError):
        exv.xmss_verify(key.public_key, MESSAGE, signature[:-1])

    for outside in (8, 2**32 - 1):
        with pytest.raises(ValueError):
            key.prepare_subtree(outside)
        with pytest.raises(ValueError):
            key.sign(MESSAGE, outside)

    with pytest.raises(ValueError):
        exv.XmssSecretKey.from_seed(b"\x01" * 32, 33)

    with pytest.raises(OverflowError):
        exv.XmssSecretKey.from_seed(b"\x01" * 32, 2**32)
    with pytest.raises(OverflowError):
        key.prepare_subtree(-1)
    with pytest.raises(OverflowError):
        key.prepare_subtree(2**32)
    with pytest.raises(OverflowError):
        key.sign(MESSAGE, -1)


def test_xmss_prepare_subtree():
    seed = b"\x05" * exv.SEED_LEN
    key = exv.XmssSecretKey.from_seed(seed, 4)
    cache_before = key.cache_to_bytes()

    assert key.prepare_subtree(0) is None
    assert key.prepare_subtree(0) is None
    assert key.prepare_subtree(15) is None
    assert key.cache_to_bytes() == cache_before

    signature = key.sign(MESSAGE, 15)
    assert exv.xmss_verify(key.public_key, MESSAGE, signature) is True

    for outside in (16, 2**32 - 1):
        with pytest.raises(ValueError):
            key.prepare_subtree(outside)
    for bad in (-1, 2**32):
        with pytest.raises(OverflowError):
            key.prepare_subtree(bad)


def test_xmss_secret_key_round_trips_through_bytes_and_cache():
    seed = b"\x07" * 32
    key = exv.XmssSecretKey.from_seed(seed, 4)
    restored = exv.XmssSecretKey.from_seed(key.to_bytes(), 4)
    assert restored.public_key == key.public_key

    cache = key.cache_to_bytes()
    loaded = exv.XmssSecretKey.from_cache_bytes(seed, key.public_key, cache)
    assert loaded.public_key == key.public_key
    assert loaded.leaf_indices == (0, 15)
    assert loaded.cache_to_bytes() == cache
    signature = loaded.sign(MESSAGE, 3)
    assert signature == key.sign(MESSAGE, 3)
    assert exv.xmss_verify(key.public_key, MESSAGE, signature) is True

    tampered = cache[:-1] + bytes([cache[-1] ^ 1])
    other = exv.XmssSecretKey.from_seed(b"\x08" * 32, 4).public_key
    for public_key, data in [(key.public_key, cache[1:]), (key.public_key, tampered), (other, cache)]:
        with pytest.raises(ValueError, match="not this key's tree cache"):
            exv.XmssSecretKey.from_cache_bytes(seed, public_key, data)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        exv.XmssSecretKey.from_cache_bytes(seed[1:], key.public_key, cache)


def test_vrf_reproduces_pinned_root_and_cache():
    key = exv.VrfSecretKey.from_seed(VRF_SEED, 100, 199)
    assert key.public_key == VRF_ROOT
    assert key.slots == (100, 199)
    assert key.to_bytes() == VRF_SEED
    assert "VrfSecretKey(public_key=0x" in repr(key)
    assert "09090909" not in repr(key)

    proof = key.prove(150)
    assert len(proof) == exv.VRF_PROOF_LEN
    assert exv.vrf_verify(VRF_ROOT, 150, proof) is True
    assert exv.vrf_verify(VRF_ROOT, 151, proof) is False
    assert exv.vrf_verify(VRF_ROOT, 150 + (1 << 32), proof) is False

    for slot in (100, 151, 199):
        assert exv.vrf_verify(VRF_ROOT, slot, key.prove(slot)) is True

    last = 2**32 - 1
    end_key = exv.VrfSecretKey.from_seed(VRF_SEED, last, last)
    assert exv.vrf_verify(end_key.public_key, last, end_key.prove(last)) is True

    cache = key.cache_to_bytes()
    loaded = exv.VrfSecretKey.from_cache_bytes(VRF_SEED, VRF_ROOT, cache)
    assert loaded.cache_to_bytes() == cache
    assert loaded.prove(150) == proof

    with pytest.raises(ValueError, match="not this key's tree cache"):
        exv.VrfSecretKey.from_cache_bytes(VRF_SEED, VRF_ROOT, cache[:-1])
    with pytest.raises(ValueError, match="not this key's tree cache"):
        exv.VrfSecretKey.from_cache_bytes(VRF_SEED, bytes(40), cache)
    with pytest.raises(ValueError):
        exv.VrfSecretKey.from_seed(VRF_SEED, 5, 4)
    with pytest.raises(OverflowError):
        exv.VrfSecretKey.from_seed(VRF_SEED, 0, 2**32)
    for outside in (99, 200):
        with pytest.raises(ValueError, match="outside the key's range"):
            key.prove(outside)
    with pytest.raises(ValueError):
        exv.vrf_verify(VRF_ROOT, 150, proof[:-1])
    assert exv.vrf_verify(VRF_ROOT, 2**64 - 1, proof) is False
    with pytest.raises(OverflowError):
        exv.vrf_verify(VRF_ROOT, -1, proof)
    with pytest.raises(OverflowError):
        exv.vrf_verify(VRF_ROOT, 2**64, proof)


def test_exports_version_and_constants():
    assert isinstance(exv.__version__, str) and len(exv.__version__) > 0
    assert "KeygenCancelledError" in exv.__all__
    assert issubclass(exv.KeygenCancelledError, exv.EthXmssVrfError)
    assert (
        exv.SEED_LEN,
        exv.XMSS_PUBLIC_KEY_LEN,
        exv.XMSS_MESSAGE_LEN,
        exv.XMSS_SIGNATURE_LEN,
        exv.XMSS_LOG_LIFETIME,
        exv.VRF_PUBLIC_KEY_LEN,
        exv.VRF_OUTPUT_LEN,
        exv.VRF_PROOF_LEN,
        exv.VRF_TREE_DEPTH,
    ) == (32, 40, 40, 2264, 32, 40, 40, 1320, 32)


class _EvilInt(int):
    def __lt__(self, other: object) -> bool:
        raise RuntimeError("__lt__ should not be called")


class _IndexLike:
    def __init__(self, value: int) -> None:
        self._value = value

    def __index__(self) -> int:
        return self._value


def _from_seed(scheme: str, params: tuple[int, ...], **kwargs: object) -> exv.XmssSecretKey | exv.VrfSecretKey:
    if scheme == "xmss":
        return exv.XmssSecretKey.from_seed(b"\x2a" * exv.SEED_LEN, params[0], **kwargs)  # type: ignore[arg-type]
    return exv.VrfSecretKey.from_seed(VRF_SEED, params[0], params[1], **kwargs)  # type: ignore[arg-type]


@pytest.mark.parametrize(
    ("scheme", "cases", "small", "positional_args"),
    [
        (
            "xmss",
            [
                ((4,), (0, 15)),
                ((13,), (0, 1024, 2048, 3072, 4096, 5120, 6144, 8191)),
            ],
            (4,),
            (b"\x2a" * exv.SEED_LEN, 4, 2),
        ),
        (
            "vrf",
            [
                ((100, 199), (100, 150, 199)),
                ((12_345, 500_000), (*range(12_345, 500_000, 65_536), 500_000)),
            ],
            (100, 199),
            (VRF_SEED, 100, 199, 2),
        ),
    ],
)
def test_from_seed_threads_parity_and_validation(
    scheme: str,
    cases: list[tuple[tuple[int, ...], tuple[int, ...]]],
    small: tuple[int, ...],
    positional_args: tuple[object, ...],
):
    seed = b"\x2a" * exv.SEED_LEN if scheme == "xmss" else VRF_SEED
    for idx, (params, probes) in enumerate(cases):
        expected = _from_seed(scheme, params)
        expected_pk = expected.public_key
        expected_cache = expected.cache_to_bytes()
        for probe in probes:
            if isinstance(expected, exv.XmssSecretKey):
                assert exv.xmss_verify(expected_pk, MESSAGE, expected.sign(MESSAGE, probe)) is True
            else:
                assert exv.vrf_verify(expected_pk, probe, expected.prove(probe)) is True
        cls = exv.XmssSecretKey if scheme == "xmss" else exv.VrfSecretKey
        assert cls.from_cache_bytes(seed, expected_pk, expected_cache).cache_to_bytes() == expected_cache

        thread_cases: tuple[object, ...] = (
            (None, 1, 2, 8, _EvilInt(2), _IndexLike(2)) if idx == 0 else (None, 1, 2, 8)
        )
        for threads in thread_cases:
            key = _from_seed(scheme, params, threads=threads)
            assert key.public_key == expected_pk
            assert key.cache_to_bytes() == expected_cache

    for bad in (
        0,
        -1,
        -(2**100),
        _EvilInt(0),
        _EvilInt(-1),
        _EvilInt(-(2**100)),
        _IndexLike(0),
        _IndexLike(-1),
    ):
        with pytest.raises(ValueError, match="threads must be at least 1"):
            _from_seed(scheme, small, threads=bad)

    for huge in (2**100, _EvilInt(2**100), _IndexLike(2**100)):
        with pytest.raises(OverflowError):
            _from_seed(scheme, small, threads=huge)

    for bad_type in (True, False, "2", 1.5):
        with pytest.raises(TypeError):
            _from_seed(scheme, small, threads=bad_type)

    cls = exv.XmssSecretKey if scheme == "xmss" else exv.VrfSecretKey
    with pytest.raises(TypeError):
        cls.from_seed(*positional_args)  # type: ignore[arg-type]


def test_from_seed_progress_survives_slow_callback():
    # Progress callbacks run on a dedicated coordinator loop on the calling thread while compute
    # workers stay decoupled, so a slow callback still observes strictly monotonic progress
    # ending at (total, total) and produces the exact same key.
    caller_tid = threading.get_ident()

    xmss_events: list[tuple[int, int]] = []

    def on_xmss(done: int, total: int) -> None:
        assert threading.get_ident() == caller_tid
        xmss_events.append((done, total))
        if done < total:
            time.sleep(0.06)

    xmss_key = exv.XmssSecretKey.from_seed(
        b"\x07" * exv.SEED_LEN, 15, threads=1, on_progress=on_xmss
    )
    assert xmss_key.public_key == exv.XmssSecretKey.from_seed(b"\x07" * exv.SEED_LEN, 15).public_key
    _assert_monotonic_progress(xmss_events, 4)

    vrf_events: list[tuple[int, int]] = []

    def on_vrf(done: int, total: int) -> None:
        assert threading.get_ident() == caller_tid
        vrf_events.append((done, total))
        if done < total:
            time.sleep(0.06)

    vrf_key = exv.VrfSecretKey.from_seed(VRF_SEED, 0, 262_143, threads=1, on_progress=on_vrf)
    assert vrf_key.public_key == exv.VrfSecretKey.from_seed(VRF_SEED, 0, 262_143).public_key
    _assert_monotonic_progress(vrf_events, 512)


class _DuckCancel:
    def __init__(self, initial: bool = False) -> None:
        self._flag = initial

    def set(self) -> None:
        self._flag = True

    def is_set(self) -> bool:
        return self._flag


class _ExplodingCancel:
    def is_set(self) -> bool:
        raise RuntimeError("is_set boom")


class _DelayedExplodingCancel:
    def __init__(self) -> None:
        self._calls = 0

    def is_set(self) -> bool:
        self._calls += 1
        if self._calls > 1:
            raise RuntimeError("mid-run is_set boom")
        return False


class _NotCallableIsSet:
    is_set = True


class _ExplodingGetAttr:
    def __getattr__(self, name: str) -> object:
        raise RuntimeError(f"getattr boom: {name}")


def _assert_monotonic_progress(events: list[tuple[int, int]], expected_total: int) -> None:
    assert events, "expected at least one progress callback"
    prev = 0
    for done, total in events:
        assert total == expected_total
        assert prev < done <= total, f"progress not strictly monotonic: {events}"
        prev = done
    assert events[-1] == (expected_total, expected_total)


@pytest.mark.parametrize(
    ("scheme", "small", "medium", "totals", "invalid"),
    [
        ("xmss", (4,), (15,), (1, 4), (33,)),
        ("vrf", (100, 199), (0, 524_287), (7, 512), (5, 4)),
    ],
)
def test_from_seed_progress_and_cancel_validation(
    scheme: str,
    small: tuple[int, ...],
    medium: tuple[int, ...],
    totals: tuple[int, int],
    invalid: tuple[int, ...],
):
    caller_tid = threading.get_ident()

    for params, expected_total in zip((small, medium), totals, strict=True):
        expected_pk = _from_seed(scheme, params).public_key
        for threads in (1, 2):
            events: list[tuple[int, int]] = []

            def on_progress(done: int, total: int, _events=events) -> int:
                assert threading.get_ident() == caller_tid
                _events.append((done, total))
                return done  # non-None return value (e.g. tqdm.update) is accepted

            key = _from_seed(scheme, params, threads=threads, on_progress=on_progress)
            assert key.public_key == expected_pk
            _assert_monotonic_progress(events, expected_total)

    # Pre-cancelled event aborts with KeygenCancelledError without calling on_progress.
    pre_cancel = threading.Event()
    pre_cancel.set()
    called = False

    def should_not_run(done: int, total: int) -> None:
        nonlocal called
        called = True

    with pytest.raises(exv.KeygenCancelledError):
        _from_seed(scheme, medium, on_progress=should_not_run, cancel=pre_cancel)
    assert not called

    # Scheme parameter errors still take precedence over pre-set cancel.
    with pytest.raises(ValueError):
        _from_seed(scheme, invalid, cancel=pre_cancel)

    # Duck-typed cancel object triggered inside on_progress.
    duck = _DuckCancel()
    seen: list[tuple[int, int]] = []

    def cancel_on_first(done: int, total: int) -> None:
        seen.append((done, total))
        duck.set()

    with pytest.raises(exv.KeygenCancelledError):
        _from_seed(scheme, medium, threads=1, on_progress=cancel_on_first, cancel=duck)
    assert len(seen) == 1
    assert 0 < seen[0][0] <= totals[1]
    assert seen[0][1] == totals[1]

    # Callback exception propagates directly (both mid-flight and on final callback).
    for params, threads in ((small, 1), (medium, 1), (medium, 2)):
        def explode(done: int, total: int) -> None:
            raise RuntimeError("callback boom")

        with pytest.raises(RuntimeError, match="callback boom"):
            _from_seed(scheme, params, threads=threads, on_progress=explode)

    # Invalid on_progress and cancel argument types / failing hooks.
    with pytest.raises(TypeError, match="on_progress must be callable"):
        _from_seed(scheme, small, on_progress=123)

    # Async coroutine functions, async callables, partials, async generators, and
    # awaitable-returning callbacks are rejected with TypeError without leaking RuntimeWarnings.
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
            _from_seed(scheme, small, on_progress=bad_async)

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        for bad_ret in (
            _AsyncCallable(),
            lambda done, total: _async_progress(done, total),
            lambda done, total: _async_gen(done, total),
        ):
            with pytest.raises(TypeError, match="must not return an awaitable"):
                _from_seed(scheme, small, on_progress=bad_ret)
        gc.collect()
    assert not [w for w in caught if issubclass(w.category, RuntimeWarning)], (
        f"unexpected RuntimeWarning: {[str(w.message) for w in caught]}"
    )

    with pytest.raises(TypeError, match="must not return an awaitable"):
        _from_seed(scheme, small, on_progress=lambda done, total: _CustomAwaitable())

    # Ordinary non-None return values (int/bool, e.g. tqdm.update()) remain allowed.
    _from_seed(scheme, small, on_progress=lambda done, total: True)
    _from_seed(scheme, small, on_progress=lambda done, total: 1)
    for bad_cancel in (123, object(), _NotCallableIsSet()):
        with pytest.raises(TypeError, match="cancel must expose a callable is_set"):
            _from_seed(scheme, small, cancel=bad_cancel)
    with pytest.raises(RuntimeError, match="is_set boom"):
        _from_seed(scheme, small, cancel=_ExplodingCancel())
    with pytest.raises(RuntimeError, match="mid-run is_set boom"):
        _from_seed(scheme, medium, threads=2, cancel=_DelayedExplodingCancel())
    with pytest.raises(RuntimeError, match="mid-run is_set boom"):
        _from_seed(
            scheme,
            medium,
            threads=2,
            on_progress=lambda done, total: None,
            cancel=_DelayedExplodingCancel(),
        )
    with pytest.raises(RuntimeError, match="getattr boom: is_set"):
        _from_seed(scheme, small, cancel=_ExplodingGetAttr())


class _MidRunCancelProxy:
    """Signals `mid_run` on the 2nd `is_set()` poll (first in-flight tick after preflight)."""

    def __init__(self, inner: threading.Event, mid_run: threading.Event) -> None:
        self._inner = inner
        self._mid_run = mid_run
        self._calls = 0

    def is_set(self) -> bool:
        self._calls += 1
        if self._calls >= 2:
            self._mid_run.set()
        return self._inner.is_set()


@pytest.mark.parametrize("scheme", ["xmss", "vrf"])
@pytest.mark.parametrize("with_progress", [True, False])
def test_thread_pool_executor_cancel_via_threading_event(scheme: str, with_progress: bool):
    cancel = threading.Event()
    started = threading.Event()
    # When on_progress=None, signal readiness on the 2nd is_set() call (first mid-run tick) so a
    # descheduled worker cannot satisfy the test via the preflight cancel check.
    cancel_arg = cancel if with_progress else _MidRunCancelProxy(cancel, started)

    def run_job() -> object:
        on_progress = (lambda done, total: started.set()) if with_progress else None
        # Keys large enough that an uncancelled run cannot finish within the 15 s timeout.
        if scheme == "xmss":
            return exv.XmssSecretKey.from_seed(
                b"\x44" * exv.SEED_LEN, 23, threads=2, on_progress=on_progress, cancel=cancel_arg
            )
        return exv.VrfSecretKey.from_seed(
            VRF_SEED, 0, (1 << 29) - 1, threads=2, on_progress=on_progress, cancel=cancel_arg
        )

    with ThreadPoolExecutor(max_workers=1) as pool:
        future = pool.submit(run_job)
        try:
            assert started.wait(timeout=10.0), "worker did not reach mid-run in time"
            cancel.set()
            with pytest.raises(exv.KeygenCancelledError) as exc_info:
                future.result(timeout=15.0)
            assert isinstance(exc_info.value, exv.EthXmssVrfError)
        finally:
            cancel.set()


@pytest.mark.parametrize("scheme", ["xmss", "vrf"])
@pytest.mark.parametrize("with_progress", [True, False])
@pytest.mark.parametrize("threads", [1, 4])
def test_subprocess_sigint_raises_keyboard_interrupt(
    scheme: str, with_progress: bool, threads: int
):
    on_windows = sys.platform == "win32"
    script = f"""
import signal
import sys
import threading
import eth_xmss_vrf as exv

signal.signal(signal.SIGINT, signal.default_int_handler)
signalled = False

def on_progress(done, total):
    global signalled
    if not signalled:
        signalled = True
        print("READY", flush=True)
        if {on_windows!r}:
            # Delay >=50ms so Thread.start() returns before SIGINT fires (avoids CPython Condition.wait bug).
            threading.Timer(0.05, signal.raise_signal, args=(signal.SIGINT,)).start()

cb = on_progress if {with_progress!r} else None
try:
    if not {with_progress!r}:
        print("READY", flush=True)
        if {on_windows!r}:
            threading.Timer(0.15, signal.raise_signal, args=(signal.SIGINT,)).start()
    # Large trees (~1.3 MB / ~2.6 MB cache) that cannot finish within the 20 s timeout.
    if {scheme!r} == "xmss":
        exv.XmssSecretKey.from_seed(b"\\x55" * exv.SEED_LEN, 26, threads={threads}, on_progress=cb)
    else:
        exv.VrfSecretKey.from_seed(b"\\x09" * exv.SEED_LEN, 0, (1 << 32) - 1, threads={threads}, on_progress=cb)
except KeyboardInterrupt:
    print("INTERRUPTED", flush=True)
    sys.exit(42)
print("COMPLETED", flush=True)
sys.exit(1)
"""
    proc = subprocess.Popen(
        [sys.executable, "-c", script],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    watchdog = threading.Timer(30.0, proc.kill)
    watchdog.start()
    try:
        assert proc.stdout is not None
        ready = proc.stdout.readline().strip()
        assert ready == "READY", f"subprocess failed before READY: stderr={proc.stderr.read() if proc.stderr else ''}"
        if not on_windows:
            if not with_progress:
                time.sleep(0.15)
            proc.send_signal(signal.SIGINT)
        out, err = proc.communicate(timeout=20.0)
    except Exception:
        proc.kill()
        proc.wait()
        raise
    finally:
        watchdog.cancel()

    assert proc.returncode == 42, f"expected exit 42 (KeyboardInterrupt), got rc={proc.returncode}, out={out!r}, err={err!r}"
    assert "INTERRUPTED" in out
