import pytest

import eth_xmss_vrf as exv

MESSAGE = b"\x42" * exv.XMSS_MESSAGE_LEN
OTHER_MESSAGE = b"\x43" * exv.XMSS_MESSAGE_LEN
VRF_SEED = b"\x09" * exv.SEED_LEN
VRF_ROOT = bytes.fromhex(
    "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca"
)


def test_xmss_signs_and_verifies_across_range():
    key = exv.XmssSecretKey.from_seed_pruned(b"\x01" * exv.SEED_LEN, 3)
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
            key.sign(MESSAGE, outside)

    with pytest.raises(ValueError):
        exv.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 33)

    with pytest.raises(OverflowError):
        exv.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 2**32)
    with pytest.raises(OverflowError):
        key.sign(MESSAGE, -1)


def test_xmss_secret_key_round_trips_through_bytes_and_cache():
    seed = b"\x07" * 32
    key = exv.XmssSecretKey.from_seed_pruned(seed, 4)
    restored = exv.XmssSecretKey.from_seed_pruned(key.to_bytes(), 4)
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
    other = exv.XmssSecretKey.from_seed_pruned(b"\x08" * 32, 4).public_key
    for public_key, data in [(key.public_key, cache[1:]), (key.public_key, tampered), (other, cache)]:
        with pytest.raises(ValueError, match="not this key's tree cache"):
            exv.XmssSecretKey.from_cache_bytes(seed, public_key, data)
    with pytest.raises(ValueError, match="seed must be exactly 32 bytes"):
        exv.XmssSecretKey.from_cache_bytes(seed[1:], key.public_key, cache)


def test_vrf_reproduces_pinned_root_and_cache():
    key = exv.VrfSecretKey.from_seed_pruned(VRF_SEED, 100, 199)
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
    end_key = exv.VrfSecretKey.from_seed_pruned(VRF_SEED, last, last)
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
        exv.VrfSecretKey.from_seed_pruned(VRF_SEED, 5, 4)
    with pytest.raises(OverflowError):
        exv.VrfSecretKey.from_seed_pruned(VRF_SEED, 0, 2**32)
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


def test_generate_pruned_xmss_and_vrf():
    xmss_key = exv.XmssSecretKey.generate_pruned(2)
    assert xmss_key.leaf_indices == (0, 3)
    sig = xmss_key.sign(MESSAGE, 1)
    assert exv.xmss_verify(xmss_key.public_key, MESSAGE, sig) is True

    vrf_key = exv.VrfSecretKey.generate_pruned(10, 15)
    assert vrf_key.slots == (10, 15)
    proof = vrf_key.prove(12)
    assert exv.vrf_verify(vrf_key.public_key, 12, proof) is True


def test_exports_versions_and_constants():
    assert isinstance(exv.__version__, str) and len(exv.__version__) > 0
    assert isinstance(exv.PROTOCOL_VERSION, int) and exv.PROTOCOL_VERSION >= 1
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
