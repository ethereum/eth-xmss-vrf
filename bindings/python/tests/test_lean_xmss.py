import pytest

import py_lean_xmss as xmss

MESSAGE = b"\x42" * 40
OTHER_MESSAGE = b"\x43" * 40


def test_signs_and_verifies_across_range():
    key = xmss.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 3)
    assert key.leaf_indices == (0, 7)
    assert len(key.public_key) == 40
    assert len(key.to_bytes()) == 32

    for leaf_index in (0, 2, 7):
        signature = key.sign(MESSAGE, leaf_index)
        assert len(signature) == 2264
        assert int.from_bytes(signature[:4], "big") == leaf_index
        assert xmss.verify(key.public_key, MESSAGE, signature) is None

    signature = key.sign(MESSAGE, 5)
    with pytest.raises(xmss.LeanXmssError):
        xmss.verify(key.public_key, OTHER_MESSAGE, signature)

    moved = (6).to_bytes(4, "big") + signature[4:]
    with pytest.raises(xmss.LeanXmssError):
        xmss.verify(key.public_key, MESSAGE, moved)

    for outside in (8, 2**32 - 1):
        with pytest.raises(xmss.LeanXmssError):
            key.sign(MESSAGE, outside)

    with pytest.raises(xmss.LeanXmssError):
        xmss.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 33)

    with pytest.raises(OverflowError):
        xmss.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 2**32)
    with pytest.raises(OverflowError):
        key.sign(MESSAGE, -1)


def test_secret_key_round_trips_through_bytes():
    key = xmss.XmssSecretKey.from_seed_pruned(b"\x03" * 32, 4)
    restored = xmss.XmssSecretKey.from_seed_pruned(key.to_bytes(), 4)
    assert restored.public_key == key.public_key
    xmss.verify(key.public_key, MESSAGE, restored.sign(MESSAGE, 9))

    with pytest.raises(ValueError, match="secret key must be 32 bytes"):
        xmss.XmssSecretKey.from_bytes(b"\x03" * 31)


def test_key_loads_from_tree_cache():
    seed = b"\x07" * 32
    key = xmss.XmssSecretKey.from_seed_pruned(seed, 4)
    cache = key.cache_to_bytes()

    loaded = xmss.XmssSecretKey.from_cache_bytes(seed, key.public_key, cache)
    assert loaded.public_key == key.public_key
    assert loaded.leaf_indices == (0, 15)
    assert loaded.cache_to_bytes() == cache
    signature = loaded.sign(MESSAGE, 3)
    assert signature == key.sign(MESSAGE, 3)
    xmss.verify(key.public_key, MESSAGE, signature)

    tampered = cache[:-1] + bytes([cache[-1] ^ 1])
    other = xmss.XmssSecretKey.from_seed_pruned(b"\x08" * 32, 4).public_key
    for public_key, data in [(key.public_key, cache[1:]), (key.public_key, tampered), (other, cache)]:
        with pytest.raises(ValueError, match="not this leanXMSS key's tree cache"):
            xmss.XmssSecretKey.from_cache_bytes(seed, public_key, data)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        xmss.XmssSecretKey.from_cache_bytes(seed[1:], key.public_key, cache)


def test_exports_versions():
    assert isinstance(xmss.__version__, str) and len(xmss.__version__) > 0
    assert isinstance(xmss.PROTOCOL_VERSION, int) and xmss.PROTOCOL_VERSION >= 1
    assert set(xmss.__all__) == {"__version__", "PROTOCOL_VERSION", "LeanXmssError", "XmssSecretKey", "verify"}
