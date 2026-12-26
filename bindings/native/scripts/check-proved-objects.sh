#!/bin/sh
# Check that a Linux static bridge archive holds the proved leanXMSS and leanVRF objects that
# bindings/proved_xmss/build.rs and bindings/proved_vrf/build.rs make from formal/verified_asm/:
# assemble the reference objects the same way, then compare each archive member with its reference
# outside the debug sections (code, data, relocations and symbols, byte for byte).
#
#   check-proved-objects.sh ARCHIVE ARCH          ARCH: x86_64 or aarch64
#   check-proved-objects.sh --reference DIR ARCH  writes the reference objects to DIR
set -eu

usage() {
    echo "usage: $0 ARCHIVE ARCH | --reference DIR ARCH (ARCH: x86_64 or aarch64)" >&2
    exit 64
}

reference=""
target=""
if [ "$#" -eq 3 ] && [ "$1" = --reference ]; then
    reference=$2
    arch=$3
elif [ "$#" -eq 2 ]; then
    target=$1
    arch=$2
else
    usage
fi
case "$arch" in
x86_64) extra=-Wa,-mrelax-relocations=no ;;
aarch64) extra= ;;
*) usage ;;
esac

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
asm_dir="$script_dir/../../../formal/verified_asm"
clang=${CLANG:-clang}
llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin"
llvm_objcopy=${LLVM_OBJCOPY:-$llvm_bin/llvm-objcopy}
llvm_ar=${LLVM_AR:-$llvm_bin/llvm-ar}
llvm_readobj=${LLVM_READOBJ:-$llvm_bin/llvm-readobj}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$clang" --target="${arch}-unknown-linux-musl" $extra -c "$asm_dir/signatures-${arch}.s" -o "$tmp/ref_asm.o"
"$llvm_objcopy" \
    --redefine-sym=xmss_verify=__eth_xmss_proved_xmss_verify \
    "$tmp/ref_asm.o"
"$llvm_objcopy" \
    --keep-global-symbol=__eth_xmss_proved_xmss_verify \
    --set-symbol-visibility=__eth_xmss_proved_xmss_verify=hidden \
    "$tmp/ref_asm.o"

"$clang" --target="${arch}-unknown-linux-musl" $extra -c "$asm_dir/xmss-wrapper-${arch}.s" -o "$tmp/ref_xmss_wrapper.o"
"$llvm_objcopy" \
    --redefine-sym=xmss_verify=__eth_xmss_proved_xmss_verify \
    --redefine-sym=xmss_verify_checked=__eth_xmss_proved_xmss_verify_checked \
    "$tmp/ref_xmss_wrapper.o"
"$llvm_objcopy" \
    --keep-global-symbol=__eth_xmss_proved_xmss_verify_checked \
    --set-symbol-visibility=__eth_xmss_proved_xmss_verify_checked=hidden \
    "$tmp/ref_xmss_wrapper.o"

"$clang" --target="${arch}-unknown-linux-musl" $extra -c "$asm_dir/vrf-verify-${arch}.s" -o "$tmp/ref_vrf_asm.o"
"$llvm_objcopy" \
    --redefine-sym=vrf_verify=__eth_vrf_proved_vrf_verify \
    --redefine-sym=vrf_verify_checked=__eth_vrf_proved_vrf_verify_checked \
    "$tmp/ref_vrf_asm.o"
"$llvm_objcopy" \
    --keep-global-symbol=__eth_vrf_proved_vrf_verify_checked \
    --set-symbol-visibility=__eth_vrf_proved_vrf_verify_checked=hidden \
    "$tmp/ref_vrf_asm.o"

if [ -n "$reference" ]; then
    mkdir -p "$reference"
    cp "$tmp/ref_asm.o" "$reference/proved_xmss_asm.o"
    cp "$tmp/ref_xmss_wrapper.o" "$reference/proved_xmss_wrapper.o"
    cp "$tmp/ref_vrf_asm.o" "$reference/proved_vrf_asm.o"
    exit 0
fi

archive=$(CDPATH= cd -- "$(dirname -- "$target")" && pwd)/$(basename -- "$target")
mkdir "$tmp/ext"
(cd "$tmp/ext" && "$llvm_ar" x "$archive" proved_xmss_asm.o proved_xmss_wrapper.o proved_vrf_asm.o)

for pair in "proved_xmss_asm.o:ref_asm.o" "proved_xmss_wrapper.o:ref_xmss_wrapper.o" "proved_vrf_asm.o:ref_vrf_asm.o"; do
    member=${pair%%:*}
    ref=${pair#*:}
    for obj in "$tmp/ext/$member" "$tmp/$ref"; do
        if ! "$llvm_readobj" --sections "$obj" | awk '/Name: \.(z)?debug/{d=1} /SHF_ALLOC/{if(d) exit 1} /^  }/{d=0}'; then
            echo "$obj has an allocatable .debug section" >&2
            exit 1
        fi
    done
    "$llvm_objcopy" --strip-debug --keep-file-symbols "$tmp/ext/$member" "$tmp/got_$member"
    "$llvm_objcopy" --strip-debug --keep-file-symbols "$tmp/$ref" "$tmp/want_$member"
    cmp "$tmp/got_$member" "$tmp/want_$member"
done
echo "proved leanXMSS and leanVRF objects in $target match $arch reference"
