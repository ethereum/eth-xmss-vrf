from pathlib import Path

import eth_xmss_vrf as exv

REPO = Path(__file__).resolve().parents[3]
KNOWN_ANSWER = REPO / "tests" / "lean_xmss" / "known_answer.hex"
REJECTS = REPO / "tests" / "lean_xmss" / "known_answer_rejects.hex"
REFERENCE = REPO / "tests" / "lean_xmss" / "reference.hex"
SPEC = REPO / "tests" / "lean_xmss" / "spec.hex"
KNOWN_LEAF_INDEX = 0xA5C3_7E19
MESSAGE = bytes((7 * i + 3) % 256 for i in range(40))
PINNED_B11_PUBLIC_KEY = bytes.fromhex(
    "3c5d7a8eb0e41f036aed1ec76e185e723f21e830e9e506e18562281c6583b70c4f58673ca9ad16a4"
)


def _load_reference_cases() -> list[tuple[str, bool, bytes, bytes, bytes]]:
    by_name: dict[str, list[bytes]] = {}
    cases: list[tuple[str, bool, bytes, bytes, bytes]] = []
    for line in REFERENCE.read_text().splitlines():
        if line.startswith("#"):
            continue
        tokens = line.split(" ")
        name = tokens[0]
        accept = tokens[1] == "accept"
        if tokens[2].startswith("@"):
            fields = [bytearray(f) for f in by_name[tokens[2][1:]]]
            for field, patch in zip(fields, tokens[3:], strict=True):
                if patch == "-":
                    continue
                for run in patch.split(","):
                    offset_s, hex_bytes = run.split(":")
                    offset = int(offset_s, 16)
                    raw = bytes.fromhex(hex_bytes)
                    field[offset : offset + len(raw)] = raw
            resolved = [bytes(f) for f in fields]
        else:
            resolved = [bytes.fromhex(t) for t in tokens[2:5]]
        by_name[name] = resolved
        cases.append((name, accept, resolved[0], resolved[1], resolved[2]))
    return cases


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


def test_reference_vectors_and_signatures():
    cases = _load_reference_cases()
    assert len(cases) == 33
    assert sum(1 for _, accept, _, _, _ in cases if accept) == 6

    by_name: dict[str, tuple[bytes, bytes, bytes]] = {}
    for name, accept, pk, msg, sig in cases:
        by_name[name] = (pk, msg, sig)
        assert exv.xmss_verify(pk, msg, sig) is accept, f"reference vector mismatch: {name}"

    sk = exv.XmssSecretKey.from_seed(b"\x09" * exv.SEED_LEN, 10)
    for name in ("python_key0_0", "python_key0_1"):
        expected_pk, msg, expected_sig = by_name[name]
        leaf_index = int.from_bytes(expected_sig[:4], "big")
        assert sk.public_key == expected_pk, name
        sig = sk.sign(msg, leaf_index)
        assert sig == expected_sig, name
        assert exv.xmss_verify(expected_pk, msg, sig) is True, name


def test_spec_vectors_keygen_sign_and_verify():
    lines = [
        bytes.fromhex(line)
        for line in SPEC.read_text().splitlines()
        if not line.startswith("#")
    ]
    assert len(lines) == 5

    seed = bytes(0x80 + i for i in range(exv.SEED_LEN))
    for b in range(3):
        sk = exv.XmssSecretKey.from_seed(seed, b)
        assert sk.public_key == lines[b], f"spec public key mismatch for b={b}"
        assert sk.leaf_indices == (0, (1 << b) - 1), f"leaf range mismatch for b={b}"

    sk2 = exv.XmssSecretKey.from_seed(seed, 2)
    pk2, message, expected_sig = lines[2], lines[3], lines[4]
    sig = sk2.sign(message, 3)
    assert sig == expected_sig
    assert exv.xmss_verify(pk2, message, sig) is True

    # Tampering with leaf index, message, public key, or signature regions must reject.
    moved = (2).to_bytes(4, "big") + sig[4:]
    assert exv.xmss_verify(pk2, message, moved) is False
    assert exv.xmss_verify(pk2, bytes([message[0] ^ 1]) + message[1:], sig) is False
    for pos in (0, 20, len(pk2) - 1):
        bad_pk = bytearray(pk2)
        bad_pk[pos] ^= 1
        assert exv.xmss_verify(bytes(bad_pk), message, sig) is False
    for pos in (4, 24, 1623, 1624, len(sig) - 1):
        bad_sig = bytearray(sig)
        bad_sig[pos] ^= 1
        assert exv.xmss_verify(pk2, message, bytes(bad_sig)) is False

    # b = 11 pinned spec public key (2 cached level-10 nodes).
    sk11 = exv.XmssSecretKey.from_seed(seed, 11)
    assert sk11.public_key == PINNED_B11_PUBLIC_KEY
    for leaf in (0, 1023, 2047):
        sig11 = sk11.sign(message, leaf)
        assert exv.xmss_verify(sk11.public_key, message, sig11) is True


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

        key = exv.VrfSecretKey.from_seed(seed, first, last)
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
