#!/usr/bin/env bash
# Checks that Kraken's ingested leanXMSS and leanVRF programs (x86-64 and AArch64) re-print and
# assemble to the exact same machine code bytes and relocations as
# `formal/verified_asm/signatures-{aarch64,x86_64}.s`,
# `formal/verified_asm/xmss-wrapper-{aarch64,x86_64}.s`, and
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
for spec in \
  "xmss:xmss_verify_unchecked:signatures:" \
  "xmss_wrapper_checked:xmss_verify:xmss-wrapper:--allow-extern=xmss_verify_unchecked" \
  "common::signatures:"; do
  IFS=: read -r mode entry prefix extra <<<"$spec"
  for arch in arm x64; do
    case $arch in
      arm) target=aarch64-unknown-linux-musl; rustc=$out/${prefix}-aarch64.s; as_flags=() ;;
      x64) target=x86_64-unknown-linux-musl;  rustc=$out/${prefix}-x86_64.s;  as_flags=(-Wa,-mrelax-relocations=no) ;;
    esac
    printer=$formal/.lake/build/bin/print-rustc-code-$arch
    "$printer" "$mode" "$tmp/$mode-$arch-ingested.s"
    entries=(--entry "$entry")
    if [ "$mode" = common ]; then
      mapfile -t names < <("$printer" common-entries)
      if [ "${#names[@]}" -ne 6 ]; then
        echo "error: print-rustc-code-$arch common-entries: ${#names[@]} entries, not 6" >&2
        exit 1
      fi
      entries=()
      for name in "${names[@]}"; do entries+=(--entry "$name"); done
    fi
    clang --target="$target" "${as_flags[@]}" -c "$tmp/$mode-$arch-ingested.s" -o "$tmp/$mode-$arch-ingested.o"
    clang --target="$target" "${as_flags[@]}" -c "$rustc" -o "$tmp/$mode-$arch-rustc.o"
    # shellcheck disable=SC2086
    python3 "$here/compare.py" "${entries[@]}" $extra "$tmp/$mode-$arch-rustc.o" "$tmp/$mode-$arch-ingested.o" || status=1
  done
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
  python3 "$here/compare.py" --entry vrf_verify_unchecked --entry vrf_verify \
    "$tmp/vrf-$arch-rustc.o" "$tmp/vrf-$arch-ingested.o" || status=1
done
exit $status
