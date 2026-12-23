import pytest

import py_lean_xmss as xmss

MESSAGE = b"\x42" * xmss.MESSAGE_LEN
OTHER_MESSAGE = b"\x43" * xmss.MESSAGE_LEN


def test_signs_and_verifies_across_range():
    key = xmss.SecretKey.from_seed_pruned(b"\x01" * xmss.SEED_LEN, 3)
    assert key.leaf_indices == (0, 7)
    assert len(key.public_key) == xmss.PUBLIC_KEY_LEN
    assert len(key.to_bytes()) == xmss.SEED_LEN
    assert "SecretKey(public_key=0x" in repr(key)
    assert "01010101" not in repr(key)

    for leaf_index in (0, 2, 7):
        signature = key.sign(MESSAGE, leaf_index)
        assert len(signature) == xmss.SIGNATURE_LEN
        assert int.from_bytes(signature[:4], "big") == leaf_index
        assert xmss.verify(key.public_key, MESSAGE, signature) is True

    signature = key.sign(MESSAGE, 5)
    assert xmss.verify(key.public_key, OTHER_MESSAGE, signature) is False

    moved = (6).to_bytes(4, "big") + signature[4:]
    assert xmss.verify(key.public_key, MESSAGE, moved) is False

    with pytest.raises(ValueError):
        xmss.verify(key.public_key[:-1], MESSAGE, signature)
    with pytest.raises(ValueError):
        xmss.verify(key.public_key, MESSAGE[:-1], signature)
    with pytest.raises(ValueError):
        xmss.verify(key.public_key, MESSAGE, signature[:-1])

    for outside in (8, 2**32 - 1):
        with pytest.raises(ValueError):
            key.sign(MESSAGE, outside)

    with pytest.raises(ValueError):
        xmss.SecretKey.from_seed_pruned(b"\x01" * 32, 33)

    with pytest.raises(OverflowError):
        xmss.SecretKey.from_seed_pruned(b"\x01" * 32, 2**32)
    with pytest.raises(OverflowError):
        key.sign(MESSAGE, -1)


def test_secret_key_round_trips_through_bytes():
    key = xmss.SecretKey.from_seed_pruned(b"\x03" * 32, 4)
    restored = xmss.SecretKey.from_seed_pruned(key.to_bytes(), 4)
    assert restored.public_key == key.public_key
    assert xmss.verify(key.public_key, MESSAGE, restored.sign(MESSAGE, 9)) is True

    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        xmss.SecretKey.from_bytes(b"\x03" * 31)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        xmss.SecretKey.from_seed(b"\x03" * 31)


def test_key_loads_from_tree_cache():
    seed = b"\x07" * 32
    key = xmss.SecretKey.from_seed_pruned(seed, 4)
    cache = key.cache_to_bytes()

    loaded = xmss.SecretKey.from_cache_bytes(seed, key.public_key, cache)
    assert loaded.public_key == key.public_key
    assert loaded.leaf_indices == (0, 15)
    assert loaded.cache_to_bytes() == cache
    signature = loaded.sign(MESSAGE, 3)
    assert signature == key.sign(MESSAGE, 3)
    assert xmss.verify(key.public_key, MESSAGE, signature) is True

    tampered = cache[:-1] + bytes([cache[-1] ^ 1])
    other = xmss.SecretKey.from_seed_pruned(b"\x08" * 32, 4).public_key
    for public_key, data in [(key.public_key, cache[1:]), (key.public_key, tampered), (other, cache)]:
        with pytest.raises(ValueError, match="not this leanXMSS key's tree cache"):
            xmss.SecretKey.from_cache_bytes(seed, public_key, data)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        xmss.SecretKey.from_cache_bytes(seed[1:], key.public_key, cache)


def test_exports_versions_and_constants():
    assert isinstance(xmss.__version__, str) and len(xmss.__version__) > 0
    assert isinstance(xmss.PROTOCOL_VERSION, int) and xmss.PROTOCOL_VERSION >= 1
    assert (xmss.PUBLIC_KEY_LEN, xmss.MESSAGE_LEN, xmss.SEED_LEN, xmss.SIGNATURE_LEN, xmss.LOG_LIFETIME) == (
        40,
        40,
        32,
        2264,
        32,
    )
    assert set(xmss.__all__) == {
        "__version__",
        "PROTOCOL_VERSION",
        "PUBLIC_KEY_LEN",
        "MESSAGE_LEN",
        "SEED_LEN",
        "SIGNATURE_LEN",
        "LOG_LIFETIME",
        "LeanXmssError",
        "SecretKey",
        "verify",
    }
