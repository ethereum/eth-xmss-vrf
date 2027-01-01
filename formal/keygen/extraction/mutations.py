"""Checks that the differential test fails when a patch changes what the code computes.

Usage: python3 mutations.py [JOBS]

Each mutation breaks one thing that a patch rewrote.
The script copies the patched crate that prepare.sh writes, and applies one mutation.
It requires that the copy compiles and that the differential test fails.
"""
import concurrent.futures
import pathlib
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PATCHED = HERE.parent / '.extract' / 'crate'

LANES, SCALAR = 'src/keccak/lanes.rs', 'src/keccak/scalar.rs'
FUSED, KEYGEN = 'src/xmss/fused.rs', 'src/xmss/keygen.rs'

# (patch, file, text, its replacement). The text occurs exactly once in the file.
MUTATIONS = [
    ('01', LANES, 'for lane in 0..W {', 'for lane in 1..W {'),
    ('01', LANES, 'KECCAK_PAD: u8 = 0x01', 'KECCAK_PAD: u8 = 0x06'),
    ('01', LANES, 'SHAKE_PAD: u8 = 0x1F', 'SHAKE_PAD: u8 = 0x1E'),
    ('01', LANES, '<< 56;', '<< 48;'),
    ('02', FUSED, 'seed[24..32]', 'seed[16..24]'),
    ('02', FUSED, '(u64::from(SHAKE_PAD) << 16),\n    ];', '(u64::from(SHAKE_PAD) << 8),\n    ];'),
    ('03', FUSED, 'd0[l] = shake[l][*s_w] >> 32;', 'd0[l] = shake[l][*s_w] & 0xffff_ffff;'),
    ('03', FUSED, 'd1[l] |= w << 32;', 'd1[l] |= w << 31;'),
    ('03', FUSED, 'for step in 0..(CHAIN_LEN - 1) as u64', 'for step in 1..(CHAIN_LEN - 1) as u64'),
    ('03', FUSED, '(d1[l] >> 16) | (d2[l] << 48)', '(d1[l] >> 16) | (d2[l] << 40)'),
    ('03', FUSED, 'pk[l][*p_w] ^= d2[l] >> 16;', 'pk[l][*p_w] ^= d2[l] >> 8;'),
    ('04', KEYGEN, 'for chunk_idx in 0..count {', 'for chunk_idx in 1..count {'),
    ('04', KEYGEN, '(chunk_idx as u32) << CACHED_LEVEL)', '(chunk_idx as u32) << (CACHED_LEVEL - 1))'),
    ('04', KEYGEN, '(*pp, sk_prf.try_into().unwrap())', '(*pp, sk_prf.try_into().map(|k: SkPrf| k.map(|b| b ^ 1)).unwrap())'),
    ('06', SCALAR, 'let rc = RC[round];', 'let rc = RC[23 - round];'),
    ('06', SCALAR, 'last = rho_pi_step(a, last, i);', 'rho_pi_step(a, last, i);'),
    ('06', SCALAR, 't[(x + 1) % 5]) & t[(x + 2) % 5]', 't[(x + 2) % 5]) & t[(x + 1) % 5]'),
    ('06', KEYGEN, 'shake3(pp, a, seed,', 'shake3(pp, seed, a,'),
    ('06', KEYGEN, '(src, dst) = (dst, src);', ''),
    ('06', KEYGEN, 'if !rest.is_empty() {', 'if false {'),
]


def survives(mutation):
    """Returns a complaint when the mutation is not caught, and None when it is."""
    patch, file, old, new = mutation
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        crate = tmp / 'crate'
        shutil.copytree(PATCHED, crate)
        source = (crate / file).read_text()
        if source.count(old) != 1:
            return f'{patch}: {old!r} occurs {source.count(old)} times in {file}'
        (crate / file).write_text(source.replace(old, new))
        test = tmp / 'differential'
        shutil.copytree(HERE / 'differential', test, ignore=shutil.ignore_patterns('target'))
        manifest = (test / 'Cargo.toml').read_text()
        manifest = manifest.replace('"../../../.."', f'"{ROOT}"').replace('"../../.extract/crate"', f'"{crate}"')
        (test / 'Cargo.toml').write_text(manifest)
        build = subprocess.run(['cargo', 'test', '--no-run', '--quiet'], cwd=test, capture_output=True, text=True)
        if build.returncode != 0:
            return f'{patch}: {old!r} -> {new!r} does not compile\n{build.stderr[-2000:]}'
        run = subprocess.run(['cargo', 'test', '--quiet'], cwd=test, capture_output=True, text=True, timeout=600)
        if run.returncode == 0:
            return f'{patch}: {old!r} -> {new!r} passes the differential test'
        if 'test result: FAILED' not in run.stdout:
            return f'{patch}: {old!r} -> {new!r} stopped for another reason\n{run.stdout[-1000:]}{run.stderr[-1000:]}'
    return None


def main():
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        complaints = [c for c in pool.map(survives, MUTATIONS) if c]
    for complaint in complaints:
        print(complaint)
    print(f'{len(MUTATIONS) - len(complaints)} of {len(MUTATIONS)} mutations caught')
    sys.exit(bool(complaints))


if __name__ == '__main__':
    main()
