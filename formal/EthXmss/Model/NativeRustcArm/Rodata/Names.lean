module

public import EthXmss.Model.NativeRustcArm.Code.Xmss.Names

/-!
# The `.rodata` round constants label for AArch64 `signatures-aarch64.s`
-/

namespace NativeRustcArm

/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/
@[expose] public def roundConstantsLabel : String := Xmss.Symbols.rodata0Label

end NativeRustcArm
