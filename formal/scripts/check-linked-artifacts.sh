#!/usr/bin/env bash
# Check final Linux ELF artifacts with both already-built Lean checkers.
set -euo pipefail

usage() {
  echo "usage: $0 <x86_64|aarch64> <ELF>..." >&2
  exit 2
}

[ "$#" -ge 2 ] || usage
case "$1" in
  x86_64) arch=x64 ;;
  aarch64) arch=arm ;;
  *) usage ;;
esac
shift

if [ "$(uname -s)" != Linux ]; then
  echo 'ERROR: linked artifact checks are supported only on Linux' >&2
  exit 1
fi

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
checker_dir=${ETH_XMSS_VRF_CHECKER_DIR:-"$here/../.lake/build/bin"}
for elf in "$@"; do
  if [ ! -f "$elf" ] || [ ! -s "$elf" ]; then
    echo "ERROR: missing or empty ELF binary: $elf" >&2
    exit 1
  fi
done

for elf in "$@"; do
  case "$elf" in /*) ;; *) elf="$PWD/$elf" ;; esac
  echo "=== Verify linked $arch binary (XMSS + VRF): $elf ==="
  "$checker_dir/check-linked-elf-xmss-$arch" "$elf"
  "$checker_dir/check-linked-elf-vrf-$arch" "$elf"
done
