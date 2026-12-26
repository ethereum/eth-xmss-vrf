#!/usr/bin/env bash
# Checks that Kraken's ingested leanXMSS and leanVRF programs (x86-64 and AArch64) re-print and
# assemble to the exact same machine code bytes and relocations as
# `formal/verified_asm/xmss-verify-{aarch64,x86_64}.s` and
# `formal/verified_asm/vrf-verify-{aarch64,x86_64}.s`.
#
# Usage, from anywhere: ./formal/scripts/faithful.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(cd "$here/.." && pwd)
out=$formal/verified_asm

(cd "$formal" && lake build -q print-rustc-code-arm print-rustc-code-x64 print-vrf-code-arm print-vrf-code-x64 >&2)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0

for arch in arm x64; do
  case $arch in
    arm) target=aarch64-unknown-linux-musl; rustc=$out/xmss-verify-aarch64.s; as_flags=() ;;
    x64) target=x86_64-unknown-linux-musl;  rustc=$out/xmss-verify-x86_64.s;  as_flags=(-Wa,-mrelax-relocations=no) ;;
  esac
  printer=$formal/.lake/build/bin/print-rustc-code-$arch
  "$printer" "$tmp/xmss-$arch-ingested.s"
  clang --target="$target" "${as_flags[@]}" -c "$tmp/xmss-$arch-ingested.s" -o "$tmp/xmss-$arch-ingested.o"
  clang --target="$target" "${as_flags[@]}" -c "$rustc" -o "$tmp/xmss-$arch-rustc.o"
  python3 "$here/compare.py" --entry xmss_verify \
    "$tmp/xmss-$arch-rustc.o" "$tmp/xmss-$arch-ingested.o" || status=1
done

for arch in arm x64; do
  case $arch in
    arm) target=aarch64-unknown-linux-musl; rustc=$out/vrf-verify-aarch64.s; as_flags=() ;;
    x64) target=x86_64-unknown-linux-musl;  rustc=$out/vrf-verify-x86_64.s;  as_flags=(-Wa,-mrelax-relocations=no) ;;
  esac
  printer=$formal/.lake/build/bin/print-vrf-code-$arch
  "$printer" "$tmp/vrf-$arch-ingested.s"
  clang --target="$target" "${as_flags[@]}" -c "$tmp/vrf-$arch-ingested.s" -o "$tmp/vrf-$arch-ingested.o"
  clang --target="$target" "${as_flags[@]}" -c "$rustc" -o "$tmp/vrf-$arch-rustc.o"
  python3 "$here/compare.py" --entry vrf_verify --entry vrf_verify_checked \
    "$tmp/vrf-$arch-rustc.o" "$tmp/vrf-$arch-ingested.o" || status=1
done
exit $status
