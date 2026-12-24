module

public import EthXmss.Model.Asm.Arm.Code.Common.Memcpy
public import EthXmss.Model.Asm.Arm.Code.Common.Memset
public import EthXmss.Model.Asm.Arm.Code.Xmss.XmssVerify
public import EthXmss.Model.Asm.Arm.Code.Common.KeccakF
public import EthXmss.Model.Asm.Arm.Code.Common.Hash
public import EthXmss.Model.Asm.Arm.Code.Common.Update
public import EthXmss.Model.Asm.Arm.Code.Common.Finalize
public meta import EthXmss.Model.Asm.Ingest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code/Xmss.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code/Xmss.lean"
