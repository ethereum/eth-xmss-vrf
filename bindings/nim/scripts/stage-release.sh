#!/bin/sh
# Stage all four Nim release archives: one pre-stripped, proved-object-verified static archive
# per supported target, named eth-xmss-vrf-native-TARGET.a as eth_xmss_vrf/abi.nim downloads it.
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: $0 NATIVE_ROOT OUTPUT_DIRECTORY" >&2
    exit 64
fi

native_root=$(CDPATH= cd -- "$1" && pwd)
output=$2

if [ -e "$output" ]; then
    echo "$output already exists" >&2
    exit 1
fi
mkdir -p "$output"
output=$(CDPATH= cd -- "$output" && pwd)

for target in x86_64-linux-gnu aarch64-linux-gnu universal-macos x86_64-windows-gnu; do
    source="$native_root/$target/libeth_xmss_vrf_native.a"
    if [ ! -f "$source" ]; then
        echo "ERROR: missing required archive $source" >&2
        exit 1
    fi
    destination="$output/eth-xmss-vrf-native-$target.a"
    install -m 0644 "$source" "$destination"
    echo "staged $target ($(wc -c < "$destination") bytes)"
done
