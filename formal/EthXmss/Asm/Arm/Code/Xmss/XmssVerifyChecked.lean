module

public import Kraken.AArch64.Syntax
public import EthXmss.Asm.Ingest.Infix
public meta import EthXmss.Asm.Ingest.Arm

/-!
# Ingested rustc code: `xmss_verify_checked`

Elaborated from `xmss_verify_checked` in `formal/verified_asm/xmss-wrapper-aarch64.s`.
`formal/scripts/faithful.sh` checks the printed code against that assembly.
-/

ingest_arm_fn "xmss-wrapper" "NativeRustcArm" "Xmss" "xmss_verify_checked" "XmssVerifyChecked"
