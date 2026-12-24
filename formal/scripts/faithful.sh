#!/usr/bin/env bash
# Checks that Kraken's ingested leanXMSS programs (x86-64 and AArch64) re-print and assemble to
# the exact same machine code bytes and relocations as `verified_asm/signatures-{aarch64,x86_64}.s` and
# `verified_asm/xmss-wrapper-{aarch64,x86_64}.s`.
#
# Usage, from anywhere: ./formal/scripts/faithful.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(cd "$here/.." && pwd)
root=$(cd "$formal/.." && pwd)
native=$formal/Proofs/lean_sig_asm
out=$root/verified_asm

(cd "$native" && lake build -q print-rustc-code-arm print-rustc-code-x64 >&2)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
for spec in \
  "xmss:xmss_verify:signatures:" \
  "xmss_wrapper_bool:xmss_verify_bool:xmss-wrapper:--allow-extern=xmss_verify" \
  "xmss_wrapper_checked:xmss_verify_checked:xmss-wrapper:--allow-extern=xmss_verify" \
  "common::signatures:"; do
  IFS=: read -r mode entry prefix extra <<<"$spec"
  for arch in arm x64; do
    case $arch in
      arm) target=aarch64-unknown-linux-musl rustc=$out/${prefix}-aarch64.s ;;
      x64) target=x86_64-unknown-linux-musl rustc=$out/${prefix}-x86_64.s ;;
    esac
    printer=$native/.lake/build/bin/print-rustc-code-$arch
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
    clang --target=$target -c "$tmp/$mode-$arch-ingested.s" -o "$tmp/$mode-$arch-ingested.o"
    clang --target=$target -c "$rustc" -o "$tmp/$mode-$arch-rustc.o"
    # shellcheck disable=SC2086
    python3 "$here/compare.py" "${entries[@]}" $extra "$tmp/$mode-$arch-rustc.o" "$tmp/$mode-$arch-ingested.o" || status=1
  done
done
exit $status
