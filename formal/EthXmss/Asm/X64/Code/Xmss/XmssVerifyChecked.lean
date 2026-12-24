module

public import Kraken.X64.Syntax
public import EthXmss.Asm.Ingest.Infix
public meta import EthXmss.Asm.Ingest.X64

/-!
# Ingested rustc code: `xmss_verify_checked`

Elaborated from `xmss_verify_checked` in `formal/verified_asm/xmss-wrapper-x86_64.s`.
`formal/scripts/faithful.sh` checks the printed code against that assembly.
-/

ingest_x64_fn "xmss-wrapper" "NativeRustcX64" "Xmss" "xmss_verify_checked" "XmssVerifyChecked"
