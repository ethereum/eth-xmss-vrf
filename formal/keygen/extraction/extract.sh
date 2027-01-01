#!/usr/bin/env bash
# Extracts key generation to Lean with Charon and Aeneas.
#
#   extract.sh          writes EthXmssKeygen/Code/{Types,Funs}.lean
#   extract.sh --check  fails when those two files differ from a fresh extraction
#
# Both fail when the hand-written models are not exactly those that the extraction needs.
#
# AENEAS_HOME is a directory that holds the release archive of Aeneas unpacked (see versions.sh).
# Without it, the script downloads the pinned archive to `.extract/` and checks its hash.
set -euo pipefail
cd "$(dirname "$0")"
source ./versions.sh
keygen=$(cd .. && pwd)
work=$keygen/.extract
mkdir -p "$work"

if [ -z "${AENEAS_HOME:-}" ]; then
  AENEAS_HOME=$work/aeneas
  if [ ! -x "$AENEAS_HOME/aeneas" ]; then
    mkdir -p "$AENEAS_HOME"
    curl -sSfL --retry 3 -o "$work/aeneas.tar.gz" "$AENEAS_URL"
    echo "$AENEAS_SHA256  $work/aeneas.tar.gz" | sha256sum --check --quiet
    tar -xzf "$work/aeneas.tar.gz" -C "$AENEAS_HOME"
  fi
fi

./prepare.sh

# The roots: the key generation module, and the serialiser of the public key.
(cd "$work/crate" && CARGO_TARGET_DIR=$work/target "$AENEAS_HOME/charon" cargo --preset=aeneas \
  --start-from crate::xmss::keygen --start-from crate::xmss::verify::_::to_bytes \
  --dest-file="$work/keygen.llbc" -- --lib)
rm -rf "$work/lean"
"$AENEAS_HOME/aeneas" -backend lean -split-files -loops-to-rec -all-computable \
  -dest "$work/lean" "$work/keygen.llbc"

code=$keygen/EthXmssKeygen/Code
status=0
for file in Types Funs; do
  # The namespace of the generated modules is the name of the LLBC file.
  sed 's/^public import Keygen\./public import EthXmssKeygen.Code./' "$work/lean/$file.lean" > "$work/$file.lean"
  if grep -n 'sorry' "$work/$file.lean"; then
    echo "$file.lean holds a function that Aeneas did not translate"
    exit 1
  fi
  if [ "${1:-}" = --check ]; then
    diff -u "$code/$file.lean" "$work/$file.lean" || { echo "$file.lean differs from a fresh extraction"; status=1; }
  else
    cp "$work/$file.lean" "$code/$file.lean"
  fi
done
# Each external function of the extraction has a model.
grep -oE '^@\[rust_(fun|type)|"[^"]+"\]' "$work"/lean/*External_Template.lean | grep -oE '"[^"]+"' | sort > "$work/needed"
grep -ohE '"(core|alloc)::[^"]+"\]' "$code"/*External.lean | grep -oE '"[^"]+"' | sort > "$work/given"
diff "$work/needed" "$work/given" || { echo "the models do not match the external functions"; status=1; }
exit "$status"
