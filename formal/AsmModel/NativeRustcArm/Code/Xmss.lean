module

public import AsmModel.NativeRustcArm.Code.Common.Memcpy
public import AsmModel.NativeRustcArm.Code.Common.Memset
public import AsmModel.NativeRustcArm.Code.Xmss.XmssVerify
public import AsmModel.NativeRustcArm.Code.Common.KeccakF
public import AsmModel.NativeRustcArm.Code.Common.Hash
public import AsmModel.NativeRustcArm.Code.Common.Update
public import AsmModel.NativeRustcArm.Code.Common.Finalize
public meta import AsmModel.RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code/Xmss.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code/Xmss.lean"
