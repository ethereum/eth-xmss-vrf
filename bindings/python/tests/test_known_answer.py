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
