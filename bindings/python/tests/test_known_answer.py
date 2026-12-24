from pathlib import Path

import eth_xmss_vrf as exv

REPO = Path(__file__).resolve().parents[3]
KNOWN_ANSWER = REPO / "tests" / "lean_xmss" / "known_answer.hex"
REJECTS = REPO / "tests" / "lean_xmss" / "known_answer_rejects.hex"
KNOWN_LEAF_INDEX = 0xA5C3_7E19
MESSAGE = bytes((7 * i + 3) % 256 for i in range(40))


def test_known_answer_verifies_and_moved_leaf_rejects():
    pk_hex, sig_hex = KNOWN_ANSWER.read_text().split()
    pk = bytes.fromhex(pk_hex)
    sig = bytes.fromhex(sig_hex)
    assert int.from_bytes(sig[:4], "big") == KNOWN_LEAF_INDEX
    assert exv.xmss_verify(pk, MESSAGE, sig) is True

    moved = (KNOWN_LEAF_INDEX + 1).to_bytes(4, "big") + sig[4:]
    assert exv.xmss_verify(pk, MESSAGE, moved) is False


def test_all_known_answer_rejects_fail():
    for line in REJECTS.read_text().splitlines():
        name, rest = line.split(" ", 1)
        data = bytes.fromhex(rest.replace(" ", ""))
        pk, msg, sig = data[:40], data[40:80], data[80:]
        assert exv.xmss_verify(pk, msg, sig) is False, f"reject vector verified: {name}"


VRF_KNOWN_ANSWER = REPO / "tests" / "lean_vrf" / "known_answer.hex"
VRF_REJECTS = REPO / "tests" / "lean_vrf" / "known_answer_rejects.hex"


def test_vrf_known_answers_verify_and_reload_cache():
    lines = VRF_KNOWN_ANSWER.read_text().splitlines()
    assert len(lines) == 4
    for line in lines:
        name, seed_hex, first_s, last_s, slot_s, pk_hex, proof_hex = line.split()
        seed = bytes.fromhex(seed_hex)
        first, last, slot = int(first_s), int(last_s), int(slot_s)
        expected_pk = bytes.fromhex(pk_hex)
        expected_proof = bytes.fromhex(proof_hex)

        key = exv.VrfSecretKey.from_seed_pruned(seed, first, last)
        assert key.public_key == expected_pk, name
        assert key.slots == (first, last), name
        proof = key.prove(slot)
        assert proof == expected_proof, name
        assert exv.vrf_verify(expected_pk, slot, proof) is True, name

        loaded = exv.VrfSecretKey.from_cache_bytes(seed, expected_pk, key.cache_to_bytes())
        assert loaded.prove(slot) == expected_proof, name


def test_vrf_all_known_answer_rejects_fail():
    lines = VRF_REJECTS.read_text().splitlines()
    assert len(lines) == 11
    for line in lines:
        name, pk_hex, slot_s, proof_hex = line.split()
        pk = bytes.fromhex(pk_hex)
        slot = int(slot_s)
        proof = bytes.fromhex(proof_hex)
        assert exv.vrf_verify(pk, slot, proof) is False, f"VRF reject vector verified: {name}"
