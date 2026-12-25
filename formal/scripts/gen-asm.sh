#!/usr/bin/env bash
# Generates self-contained scalar x86-64 and AArch64 assembly directly from the `eth-xmss-vrf`
# crate in zero-dependency `no_std` mode (via `formal/verified_asm/entry.rs`),
# checks that no SIMD/FP instructions or undefined symbols were emitted, assembles each `.s`
# with `clang`, and (on matching Linux hosts) executes KATs directly against the assembled
# machine code.
#
# Does NOT overwrite `formal/verified_asm/*.s` unless explicitly pointed there with `--out-dir`.
#
# Usage:
#   ./formal/scripts/gen-asm.sh [--out-dir DIR] [--arch x64|arm|all]
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(cd "$here/.." && pwd)
root=$(cd "$formal/.." && pwd)
entry="$formal/verified_asm/entry.rs"

out_dir=""
arch_sel="all"

while [ $# -gt 0 ]; do
  case "$1" in
    --out-dir)
      out_dir="${2:?--out-dir requires a directory}"
      shift 2
      ;;
    --arch)
      arch_sel="${2:?--arch requires x64, arm, or all}"
      shift 2
      ;;
    *)
      echo "usage: $0 [--out-dir DIR] [--arch x64|arm|all]" >&2
      exit 2
      ;;
  esac
done

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

if [ -n "$out_dir" ]; then
  mkdir -p "$out_dir"
  dest="$out_dir"
else
  dest="$tmp/out"
  mkdir -p "$dest"
fi

case "$arch_sel" in
  all) arches=(x64 arm) ;;
  x64) arches=(x64) ;;
  arm) arches=(arm) ;;
  *)
    echo "error: invalid --arch '$arch_sel' (expected x64, arm, or all)" >&2
    exit 2
    ;;
esac

emit_and_check() {
  local arch="$1"
  local rust_target=""
  local clang_target=""
  local s_name=""
  local clang_flags=()
  local rustc_extra=()

  case "$arch" in
    x64)
      rust_target="x86_64-unknown-none"
      clang_target="x86_64-unknown-linux-musl"
      s_name="xmss-verify-x86_64.s"
      clang_flags=(-Wa,-mrelax-relocations=no)
      # Emit standard `.p2align 4` instead of LLVM 23 `.prefalign` so system clang/gas assemble it.
      rustc_extra=(-C llvm-args=-align-all-functions=4)
      ;;
    arm)
      rust_target="aarch64-unknown-none-softfloat"
      clang_target="aarch64-unknown-linux-musl"
      s_name="xmss-verify-aarch64.s"
      clang_flags=()
      rustc_extra=()
      ;;
  esac

  local out_s="$dest/$s_name"
  local out_o="$tmp/$arch.o"
  local rlib="$tmp/libeth_xmss_vrf_$arch.rlib"

  echo "=== 1. Emit scalar assembly ($arch: $rust_target) ==="
  rustc \
    --edition=2024 \
    --crate-name=eth_xmss_vrf \
    --crate-type=rlib \
    --target="$rust_target" \
    -C opt-level=3 \
    -C codegen-units=1 \
    -C panic=abort \
    -C relocation-model=pic \
    -C embed-bitcode=yes \
    "${rustc_extra[@]}" \
    "$root/src/lib.rs" \
    -o "$rlib"

  rustc \
    --edition=2024 \
    --crate-name=xmss_verify_asm \
    --crate-type=staticlib \
    --target="$rust_target" \
    --extern "eth_xmss_vrf=$rlib" \
    -C opt-level=3 \
    -C lto=fat \
    -C codegen-units=1 \
    -C panic=abort \
    -C relocation-model=pic \
    "${rustc_extra[@]}" \
    --emit="asm=$out_s,link=$tmp/libxmss_verify_asm_$arch.a" \
    "$entry"

  echo "=== 2. Audit emitted assembly ($s_name) ==="
  for sym in xmss_verify xmss_verify_checked memcpy memset keccak_f update finalize hash; do
    if ! grep -q "$sym" "$out_s"; then
      echo "ERROR: expected symbol matching '$sym' not found in $out_s" >&2
      exit 1
    fi
  done

  if [ "$arch" = "x64" ]; then
    if grep -E '^[[:space:]]+[a-z].*%(xmm|ymm|zmm|mm)[0-9]' "$out_s"; then
      echo "ERROR: SIMD/FP register found in $out_s" >&2
      exit 1
    fi
  else
    # Check AArch64 instruction lines (indented, not starting with '.' or '//') for FP/NEON regs.
    if grep -E '^[[:space:]]+[a-z][a-z0-9.]*[[:space:]].*([^a-zA-Z0-9_.]|^)[vqds][0-9]+([.,[:space:]\[]|$)' "$out_s"; then
      echo "ERROR: SIMD/FP register found in $out_s" >&2
      exit 1
    fi
  fi

  echo "=== 3. Assemble $s_name with clang ==="
  clang --target="$clang_target" "${clang_flags[@]}" -c "$out_s" -o "$out_o"
  local undef
  undef=$(nm -u "$out_o" | grep -v '^[[:space:]]*$' || true)
  if [ -n "$undef" ]; then
    echo "ERROR: $s_name has undefined external symbols:" >&2
    echo "$undef" >&2
    exit 1
  fi
  local fn_count
  fn_count=$(grep -c ',@function$' "$out_s" || true)
  echo "OK $s_name ($(wc -l < "$out_s") lines, $fn_count functions, $(wc -c < "$out_o") B object, 0 undefined symbols)"
}

for a in "${arches[@]}"; do
  emit_and_check "$a"
done

# If running on Linux x86_64 or aarch64 and that arch was emitted, link and run KATs against the
# assembled `.o` directly so we test the actual emitted machine code, not just Rust source.
host_arch=""
if [ "$(uname -s)" = "Linux" ]; then
  case "$(uname -m)" in
    x86_64)  host_arch="x64" ;;
    aarch64) host_arch="arm" ;;
  esac
fi

if [ -n "$host_arch" ] && [ -f "$tmp/$host_arch.o" ]; then
  echo "=== 4. Execute KATs against assembled $host_arch machine code ==="
  objcopy=$(find "$(rustc --print sysroot)" -name llvm-objcopy | head -n 1)
  if [ -z "$objcopy" ]; then
    objcopy=$(command -v llvm-objcopy || command -v objcopy)
  fi
  cp "$tmp/$host_arch.o" "$tmp/asm_test.o"
  "$objcopy" \
    --redefine-sym=xmss_verify=__asm_test_xmss_verify \
    --redefine-sym=xmss_verify_checked=__asm_test_xmss_verify_checked \
    "$tmp/asm_test.o"
  "$objcopy" \
    --keep-global-symbol=__asm_test_xmss_verify \
    --keep-global-symbol=__asm_test_xmss_verify_checked \
    "$tmp/asm_test.o"
  ar rcs "$tmp/libasm_test.a" "$tmp/asm_test.o"

  cat > "$tmp/asm_kat_runner.rs" <<'EOF'
use std::ptr;

unsafe extern "C" {
    #[link_name = "__asm_test_xmss_verify"]
    fn xmss_verify(pk: *const u8, msg: *const u8, sig: *const u8) -> u64;
    #[link_name = "__asm_test_xmss_verify_checked"]
    fn xmss_verify_checked(
        pk: *const u8,
        pk_len: usize,
        msg: *const u8,
        msg_len: usize,
        sig: *const u8,
        sig_len: usize,
    ) -> i32;
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn main() {
    let dir = std::env::args().nth(1).expect("tests/lean_xmss dir");
    let ka = std::fs::read_to_string(format!("{dir}/known_answer.hex")).unwrap();
    let mut lines = ka.split_whitespace().map(unhex);
    let pk = lines.next().unwrap();
    let sig = lines.next().unwrap();
    let msg: Vec<u8> = (0..40).map(|i| ((7 * i + 3) % 256) as u8).collect();
    assert_eq!(unsafe { xmss_verify(pk.as_ptr(), msg.as_ptr(), sig.as_ptr()) }, 1);
    assert_eq!(
        unsafe { xmss_verify_checked(pk.as_ptr(), 40, msg.as_ptr(), 40, sig.as_ptr(), 2264) },
        0
    );

    let rejects = std::fs::read_to_string(format!("{dir}/known_answer_rejects.hex")).unwrap();
    let mut n_rejects = 0;
    for line in rejects.lines() {
        let (name, rest) = line.split_once(' ').unwrap();
        let bytes = unhex(&rest.replace(' ', ""));
        let (rpk, rest) = bytes.split_at(40);
        let (rmsg, rsig) = rest.split_at(40);
        assert_eq!(unsafe { xmss_verify(rpk.as_ptr(), rmsg.as_ptr(), rsig.as_ptr()) }, 0, "{name}");
        assert_eq!(
            unsafe { xmss_verify_checked(rpk.as_ptr(), 40, rmsg.as_ptr(), 40, rsig.as_ptr(), 2264) },
            1,
            "{name}"
        );
        n_rejects += 1;
    }

    let null = ptr::null();
    assert_eq!(unsafe { xmss_verify_checked(null, 0, msg.as_ptr(), 40, sig.as_ptr(), 2264) }, 3);
    assert_eq!(unsafe { xmss_verify_checked(null, 40, msg.as_ptr(), 40, sig.as_ptr(), 2264) }, 2);
    assert_eq!(unsafe { xmss_verify_checked(pk.as_ptr(), 39, msg.as_ptr(), 40, sig.as_ptr(), 2264) }, 3);
    assert_eq!(unsafe { xmss_verify_checked(pk.as_ptr(), 40, null, 0, sig.as_ptr(), 2264) }, 5);
    assert_eq!(unsafe { xmss_verify_checked(pk.as_ptr(), 40, null, 40, sig.as_ptr(), 2264) }, 4);
    assert_eq!(unsafe { xmss_verify_checked(pk.as_ptr(), 40, msg.as_ptr(), 41, sig.as_ptr(), 2264) }, 5);
    assert_eq!(unsafe { xmss_verify_checked(pk.as_ptr(), 40, msg.as_ptr(), 40, null, 0) }, 7);
    assert_eq!(unsafe { xmss_verify_checked(pk.as_ptr(), 40, msg.as_ptr(), 40, null, 2264) }, 6);
    assert_eq!(unsafe { xmss_verify_checked(pk.as_ptr(), 40, msg.as_ptr(), 40, sig.as_ptr(), 2263) }, 7);

    println!("assembled {}-arch machine code passed 1 valid + {n_rejects} reject KATs + 9 C-ABI checks", std::env::consts::ARCH);
}
EOF

  rustc --edition=2024 -C opt-level=3 "$tmp/asm_kat_runner.rs" \
    -L native="$tmp" -l static=asm_test \
    -C link-arg=-Wl,--no-relax \
    -o "$tmp/asm_kat_runner"
  "$tmp/asm_kat_runner" "$root/tests/lean_xmss"
fi

echo "=== ASM GENERATION AND CHECKS PASSED ==="
