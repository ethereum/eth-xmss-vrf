#!/bin/sh
# Build and stage one target's static bridge archive for the Go and Nim builds.
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: $0 RUST_TARGET STAGING_DIRECTORY" >&2
    exit 64
fi

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
bindings_dir=$(CDPATH= cd -- "$script_dir/../.." && pwd)
rust_target=$1
archive_dir=$2
if [ -n "${CARGO_TARGET_DIR:-}" ]; then
    case "$CARGO_TARGET_DIR" in
    /*) target_dir=$CARGO_TARGET_DIR ;;
    *) target_dir="$(pwd)/$CARGO_TARGET_DIR" ;;
    esac
else
    target_dir="$bindings_dir/target"
fi

build_static() {
    if command -v cargo-zigbuild >/dev/null 2>&1 && command -v zig >/dev/null 2>&1; then
        (cd "$bindings_dir" && CARGO_TARGET_DIR="$target_dir" cargo-zigbuild rustc --manifest-path "$bindings_dir/native/Cargo.toml" --release \
            --target "$1" --crate-type staticlib)
    else
        (cd "$bindings_dir" && CARGO_TARGET_DIR="$target_dir" cargo rustc --manifest-path "$bindings_dir/native/Cargo.toml" --release \
            --target "$1" --crate-type staticlib)
    fi
}

mkdir -p "$archive_dir"
if [ "$rust_target" = universal2-apple-darwin ]; then
    build_static x86_64-apple-darwin
    build_static aarch64-apple-darwin
    lipo -create -output "$archive_dir/libeth_xmss_vrf_native.a" \
        "$target_dir/x86_64-apple-darwin/release/libeth_xmss_vrf_native.a" \
        "$target_dir/aarch64-apple-darwin/release/libeth_xmss_vrf_native.a"
    chmod 0644 "$archive_dir/libeth_xmss_vrf_native.a"
else
    build_static "$rust_target"
    install -m 0644 "$target_dir/$rust_target/release/libeth_xmss_vrf_native.a" "$archive_dir/libeth_xmss_vrf_native.a"
fi
sh "$script_dir/strip-archive.sh" "$archive_dir/libeth_xmss_vrf_native.a"
