#!/usr/bin/env bash
# Verifies all leanXMSS and leanVRF formal proofs and executable gates:
#   1. Verify `formal/verified_asm/SHA256SUMS` (pinned assembly files match their hashes)
#   2. Fetch Mathlib cache and build `EthXmssProofs`, `EthVrfProofs`, challenges, and CLIs
#   3. Run `lake comparator` (sandboxed statement, axiom, and kernel check of
#      `EthXmss/Challenge/{SpecEquiv,X64,Arm}.lean` and `EthVRF/Challenge/{Correctness,X64,Arm}.lean`)
#   4. Run `check-xmss-bytes-kat` and `check-vrf-kat` against `tests/{lean_xmss,lean_vrf}/`
#   5. Run `scripts/faithful.sh` (Kraken's printed programs assemble identically to `formal/verified_asm/*.s`)
#   6. Verify linked ELF binaries (`check-linked-elf-{xmss,vrf}-{x64,arm}`)
#
# Usage:
#   ./formal/scripts/check.sh [--x64-so PATH]... [--arm-so PATH]... [--require-linked-elf]
#                             [--clean-cache] [--skip-comparator]
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(cd "$here/.." && pwd)
root=$(cd "$formal/.." && pwd)

x64_sos=()
arm_sos=()
require_linked_elf=0
clean_cache=0
skip_comparator=0

while [ $# -gt 0 ]; do
  case "$1" in
    --x64-so)             x64_sos+=("${2:?--x64-so requires a path}"); shift 2 ;;
    --arm-so)             arm_sos+=("${2:?--arm-so requires a path}"); shift 2 ;;
    --require-linked-elf) require_linked_elf=1; shift ;;
    --clean-cache)        clean_cache=1; shift ;;
    --skip-comparator)    skip_comparator=1; shift ;;
    *)
      echo "usage: $0 [--x64-so PATH] [--arm-so PATH] [--require-linked-elf] [--clean-cache] [--skip-comparator]" >&2
      exit 2
      ;;
  esac
done

for so in ${x64_sos[@]+"${x64_sos[@]}"} ${arm_sos[@]+"${arm_sos[@]}"}; do
  if [ ! -f "$so" ]; then
    echo "ERROR: ELF binary not found: $so" >&2
    exit 1
  fi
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
  lake build EthXmssProofs EthXmssChallenge EthVrfProofs EthVrfChallenge \
    check-xmss-bytes-kat check-vrf-kat \
    check-linked-elf-xmss-x64 check-linked-elf-xmss-arm \
    check-linked-elf-vrf-x64 check-linked-elf-vrf-arm
)

if [ "$skip_comparator" -eq 0 ]; then
  echo "=== 3. Run lake comparator (XMSS: SpecEquiv/X64/Arm; VRF: Correctness/X64/Arm) ==="
  (
    cd "$formal"
    for cfg in comparator-spec.json comparator-x64.json comparator-arm.json \
               comparator-vrf.json comparator-vrf-x64.json comparator-vrf-arm.json; do
      lake comparator --config "$cfg"
    done
  )
fi

kat_log=$(mktemp)
trap 'rm -f "$kat_log"' EXIT

run_kat_check() {
  local label="$1" bin="$2" dir="$3" expected="$4"
  echo "=== $label. Run $bin ==="
  (cd "$formal" && "./.lake/build/bin/$bin" "$dir") | tee "$kat_log"
  if [ "$(tail -n 1 "$kat_log")" != "$expected" ]; then
    echo "ERROR: $bin summary mismatch (expected: $expected)" >&2
    exit 1
  fi
}

run_kat_check "4a" check-xmss-bytes-kat "$root/tests/lean_xmss" \
  "summary: 23 fixed-size vectors checked (1 valid, 22 invalid), 0 mismatches"
run_kat_check "4b" check-vrf-kat "$root/tests/lean_vrf" \
  "summary: 15 leanVRF vectors checked (4 valid, 11 invalid), 0 mismatches"

echo "=== 5. Run scripts/faithful.sh ==="
"$here/faithful.sh"

checked_elf=0
verify_elf_pair() {
  local label="$1" arch="$2" bin="$3"
  echo "=== $label (XMSS + VRF): $bin ==="
  "$formal/.lake/build/bin/check-linked-elf-xmss-$arch" "$bin"
  "$formal/.lake/build/bin/check-linked-elf-vrf-$arch" "$bin"
  checked_elf=1
}

for so in ${x64_sos[@]+"${x64_sos[@]}"}; do verify_elf_pair "6. Verify linked x86_64 binary" x64 "$so"; done
for so in ${arm_sos[@]+"${arm_sos[@]}"}; do verify_elf_pair "6. Verify linked aarch64 binary" arm "$so"; done

if [ "${#x64_sos[@]}" -eq 0 ] && [ "${#arm_sos[@]}" -eq 0 ] && [ "$(uname -s)" = "Linux" ]; then
  case "$(uname -m)" in
    x86_64)  host_arch="x64"; node_glob="*linux-x64*.node" ;;
    aarch64) host_arch="arm"; node_glob="*linux-arm64*.node" ;;
    *)       host_arch="";    node_glob="" ;;
  esac
  if [ -n "$host_arch" ]; then
    for entry in \
      "6a. Verify linked native shared library:$root/bindings/target/release/libeth_xmss_vrf_native.so" \
      "6b. Verify linked Python extension:$root/bindings/target/release/libeth_xmss_vrf.so"; do
      label="${entry%%:*}"
      so="${entry#*:}"
      if [ -f "$so" ]; then
        verify_elf_pair "$label" "$host_arch" "$so"
      else
        echo "SKIP: $so not built"
      fi
    done
    for node_bin in "$root"/bindings/node/$node_glob; do
      [ -f "$node_bin" ] && verify_elf_pair "6c. Verify linked Node.js addon" "$host_arch" "$node_bin"
    done
  fi
fi

if [ "$require_linked_elf" -eq 1 ] && [ "$checked_elf" -eq 0 ]; then
  echo "ERROR: --require-linked-elf was set, but no linked ELF binary was verified" >&2
  exit 1
fi

echo "=== ALL FORMAL CHECKS PASSED ==="
