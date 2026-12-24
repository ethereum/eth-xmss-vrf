#!/usr/bin/env bash
# Verifies all leanXMSS formal proofs and executable gates:
#   1. Verify `formal/verified_asm/SHA256SUMS` (pinned assembly files match their hashes)
#   2. Fetch Mathlib cache and build `EthXmssProofs`, `EthVrfProofs`, challenges, and CLIs
#   3. Run `lake comparator` (sandboxed statement, axiom, and kernel check of
#      `EthXmss/Challenge/{SpecEquiv,X64,Arm}.lean` and `EthVRF/Challenge/Correctness.lean`)
#   4. Run `check-xmss-bytes-kat` and `check-vrf-kat` against `tests/{lean_xmss,lean_vrf}/`
#   5. Run `scripts/faithful.sh` (Kraken's printed programs assemble identically to `formal/verified_asm/*.s`)
#   6. Verify linked ELF binaries (`check-linked-elf-xmss-{x64,arm}`)
#
# Usage:
#   ./formal/scripts/check.sh [--x64-so PATH] [--arm-so PATH] [--require-linked-elf]
#                             [--clean-cache] [--skip-comparator]
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(cd "$here/.." && pwd)
root=$(cd "$formal/.." && pwd)

x64_so=""
arm_so=""
require_linked_elf=0
clean_cache=0
skip_comparator=0

while [ $# -gt 0 ]; do
  case "$1" in
    --x64-so)
      x64_so="${2:?--x64-so requires a path}"
      shift 2
      ;;
    --arm-so)
      arm_so="${2:?--arm-so requires a path}"
      shift 2
      ;;
    --require-linked-elf)
      require_linked_elf=1
      shift
      ;;
    --clean-cache)
      clean_cache=1
      shift
      ;;
    --skip-comparator)
      skip_comparator=1
      shift
      ;;
    *)
      echo "usage: $0 [--x64-so PATH] [--arm-so PATH] [--require-linked-elf] [--clean-cache] [--skip-comparator]" >&2
      exit 2
      ;;
  esac
done

echo "=== 1. Verify formal/verified_asm/SHA256SUMS ==="
(
  cd "$formal/verified_asm"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS
  else
    shasum -a 256 -c SHA256SUMS
  fi
)

echo "=== 2. Fetch Mathlib cache and build formal proofs + CLIs ==="
(
  cd "$formal"
  lake exe cache get
  if [ "$clean_cache" -eq 1 ]; then
    rm -rf "${XDG_CACHE_HOME:-$HOME/.cache}/mathlib"
  fi
  lake build EthXmssProofs EthXmssChallenge EthVrfProofs EthVrfChallenge check-xmss-bytes-kat check-vrf-kat check-linked-elf-xmss-x64 check-linked-elf-xmss-arm
)

if [ "$skip_comparator" -eq 0 ]; then
  echo "=== 3. Run lake comparator (SpecEquiv, X64, Arm, VRF) ==="
  (
    cd "$formal"
    lake comparator --config comparator-spec.json
    lake comparator --config comparator-x64.json
    lake comparator --config comparator-arm.json
    lake comparator --config comparator-vrf.json
  )
fi

echo "=== 4a. Run check-xmss-bytes-kat ==="
kat_log=$(mktemp)
trap 'rm -f "$kat_log"' EXIT
(cd "$formal" && ./.lake/build/bin/check-xmss-bytes-kat "$root/tests/lean_xmss") | tee "$kat_log"
expected_kat="summary: 23 fixed-size vectors checked (1 valid, 22 invalid), 0 mismatches"
if [ "$(tail -n 1 "$kat_log")" != "$expected_kat" ]; then
  echo "ERROR: check-xmss-bytes-kat summary mismatch (expected: $expected_kat)" >&2
  exit 1
fi

echo "=== 4b. Run check-vrf-kat ==="
(cd "$formal" && ./.lake/build/bin/check-vrf-kat "$root/tests/lean_vrf") | tee "$kat_log"
expected_vrf_kat="summary: 15 leanVRF vectors checked (4 valid, 11 invalid), 0 mismatches"
if [ "$(tail -n 1 "$kat_log")" != "$expected_vrf_kat" ]; then
  echo "ERROR: check-vrf-kat summary mismatch (expected: $expected_vrf_kat)" >&2
  exit 1
fi

echo "=== 5. Run scripts/faithful.sh ==="
"$here/faithful.sh"

checked_elf=0
x64_checker="$formal/.lake/build/bin/check-linked-elf-xmss-x64"
arm_checker="$formal/.lake/build/bin/check-linked-elf-xmss-arm"

if [ -n "$x64_so" ]; then
  echo "=== 6. Verify linked x86_64 shared library (checked wrapper) ==="
  "$x64_checker" --wrappers checked "$x64_so"
  checked_elf=1
fi
if [ -n "$arm_so" ]; then
  echo "=== 6. Verify linked aarch64 shared library (checked wrapper) ==="
  "$arm_checker" --wrappers checked "$arm_so"
  checked_elf=1
fi

if [ -z "$x64_so" ] && [ -z "$arm_so" ] && [ "$(uname -s)" = "Linux" ]; then
  case "$(uname -m)" in
    x86_64)  checker="$x64_checker"; node_glob="*linux-x64*.node" ;;
    aarch64) checker="$arm_checker"; node_glob="*linux-arm64*.node" ;;
    *)       checker=""; node_glob="" ;;
  esac
  if [ -n "$checker" ]; then
    so="$root/bindings/target/release/libeth_xmss_vrf_native.so"
    if [ -f "$so" ]; then
      echo "=== 6a. Verify linked native shared library (checked wrapper) ==="
      "$checker" --wrappers checked "$so"
      checked_elf=1
    else
      echo "SKIP: $so not built"
    fi
    py_so="$root/bindings/target/release/libeth_xmss_vrf.so"
    if [ -f "$py_so" ]; then
      echo "=== 6b. Verify linked Python extension (bool wrapper) ==="
      "$checker" --wrappers bool "$py_so"
      checked_elf=1
    else
      echo "SKIP: $py_so not built"
    fi
    for node_bin in "$root"/bindings/node/$node_glob; do
      if [ -f "$node_bin" ]; then
        echo "=== 6c. Verify linked Node.js addon (bool wrapper) ==="
        "$checker" --wrappers bool "$node_bin"
        checked_elf=1
      fi
    done
  fi
fi

if [ "$require_linked_elf" -eq 1 ] && [ "$checked_elf" -eq 0 ]; then
  echo "ERROR: --require-linked-elf was set, but no linked ELF binary was verified" >&2
  exit 1
fi

echo "=== ALL FORMAL CHECKS PASSED ==="
