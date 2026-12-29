#!/bin/sh
# Smoke-test the Nim package as an external Nimble dependency with NO Rust toolchain: a fresh
# Nimble package requires bindings/nim at tag vVERSION (redirected to a local git archive), its
# first build downloads the archive from NATIVE_DIR via -d:ethXmssVrfNativeUrl, runs XMSS + VRF
# (positive + negative) under both --mm:orc and --mm:refc, and proves the second build reuses the
# cached archive without re-downloading.
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: $0 NATIVE_DIR VERSION" >&2
    exit 64
fi

# Optionally preserve the executable that passed the second smoke test (Linux only).
out=${ETH_XMSS_VRF_CONSUMER_OUT:-}
if [ -n "$out" ]; then
    case "$(uname -s):$out" in
        Linux:/*) ;;
        *) echo "ETH_XMSS_VRF_CONSUMER_OUT requires an absolute path on Linux" >&2; exit 64 ;;
    esac
fi

native_dir=$(CDPATH= cd -- "$1" && pwd)
version=$2
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(CDPATH= cd -- "$script_dir/../../.." && pwd)
project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT

git -c init.defaultBranch=master init -q "$project/repo"
git -C "$repo_dir" archive HEAD bindings/nim | tar -x -C "$project/repo"
git -C "$project/repo" add -A
git -C "$project/repo" -c user.name=consumer -c user.email=consumer@example.com commit -q -m tree
git -C "$project/repo" tag "v$version"

if command -v cygpath >/dev/null 2>&1; then
    package_url="file:///$(cygpath -m "$project/repo")"
    native_url="file:///$(cygpath -m "$native_dir")"
    nimble_dir="$(cygpath -m "$project/nimbledir")"
else
    package_url="file://$project/repo"
    native_url="file://$native_dir"
    nimble_dir="$project/nimbledir"
fi

if command -v cargo >/dev/null 2>&1 || command -v rustc >/dev/null 2>&1; then
    echo "a Rust toolchain is on PATH; this check must run without one" >&2
    exit 1
fi

nim --version | head -n 1
nimble --version | head -n 1

export GIT_CONFIG_COUNT=1
export GIT_CONFIG_KEY_0="url.$package_url.insteadOf"
export GIT_CONFIG_VALUE_0=https://github.com/ethereum/eth-xmss-vrf

mkdir "$project/consumer"
cd "$project/consumer"
mkdir src
cat > consumer.nimble <<EOF
version = "0.1.0"
author = "consumer"
description = "eth_xmss_vrf consumer smoke test"
license = "MIT"
srcDir = "src"
bin = @["consumer"]

requires "nim >= 2.4.4"
requires "https://github.com/ethereum/eth-xmss-vrf?subdir=bindings/nim#v$version"
EOF

cat > src/consumer.nim <<'EOF'
import eth_xmss_vrf

var seed: array[SeedLen, byte]
for i in 0 ..< SeedLen: seed[i] = 7'u8
var msg: array[XmssMessageLen, byte]
for i in 0 ..< XmssMessageLen: msg[i] = 0x42'u8
var other: array[XmssMessageLen, byte]
for i in 0 ..< XmssMessageLen: other[i] = 0x43'u8

let xmss = XmssSecretKey.fromSeed(seed, 2'u32).expect("xmss key")
let xmssPk = xmss.publicKey().expect("xmss pk")
let sig = xmss.sign(msg, 0'u32).expect("xmss sign")
doAssert xmssVerify(xmssPk, msg, sig)
doAssert not xmssVerify(xmssPk, other, sig)
xmss.close()

let vrf = VrfSecretKey.fromSeed(seed, 10'u32, 20'u32).expect("vrf key")
let vrfPk = vrf.publicKey().expect("vrf pk")
let proof = vrf.prove(15'u32).expect("vrf prove")
doAssert vrfVerify(vrfPk, 15'u64, proof)
doAssert not vrfVerify(vrfPk, 16'u64, proof)
vrf.close()
echo "Nim consumer smoke test passed"
EOF

# Fetch Nimble's official package list with curl so Windows runners do not fall back to
# nim-lang.org/nimble/packages.json (which returns 404) when Nimble's HTTP client fails.
mkdir -p "$project/nimbledir"
curl -fsSL --retry 3 -o "$project/nimbledir/packages_official.json" \
    https://raw.githubusercontent.com/nim-lang/packages/master/packages.json

nimble --nimbleDir:"$nimble_dir" -y build -d:release --mm:orc --threads:on -d:ethXmssVrfNativeUrl="$native_url"
ls -l "$project"/nimbledir/pkgs2/eth_xmss_vrf-*/native/*/libeth_xmss_vrf_native.a
if [ -f consumer.exe ]; then ./consumer.exe; else ./consumer; fi

# Second build under --mm:refc with an invalid URL proves the downloaded archive is cached & reused.
nimble --nimbleDir:"$nimble_dir" -y build -d:release --mm:refc --threads:on -d:ethXmssVrfNativeUrl="file:///nonexistent-cache-check"
binary=consumer
if [ -f consumer.exe ]; then binary=consumer.exe; fi
"./$binary"
if [ -n "$out" ]; then
    install -T -m 0755 "$binary" "$out"
fi
echo "consumer built and ran (orc + refc + cache hit) against eth_xmss_vrf v$version"
