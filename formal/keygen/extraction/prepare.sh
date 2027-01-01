#!/usr/bin/env bash
# Writes the crate that the extraction reads: this repository's source with the patches applied.
# A patch that does not match the source exactly stops the script.
set -euo pipefail
cd "$(dirname "$0")"
keygen=$(cd .. && pwd)
root=$(cd ../../.. && pwd)
out=${1:-$keygen/.extract/crate}
rm -rf "$out"
mkdir -p "$out"
cp -r "$root"/{Cargo.toml,Cargo.lock,README.md,src,benches,tests} "$out"/
for file in patches/*.patch; do
  patch --directory="$out" --strip=1 --fuzz=0 --silent --forward --no-backup-if-mismatch < "$file"
done
# The differential test depends on both crates.
# Cargo tells two packages of one name apart by their version.
sed -i '0,/^version = "\(.*\)"$/s//version = "\1+patched"/' "$out/Cargo.toml"
sed -i '/^name = "eth-xmss-vrf"$/{n;s/"$/+patched"/}' "$out/Cargo.lock"
