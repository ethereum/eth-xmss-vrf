module

public import EthXmss.Model.NativeRustcX64.Code.Xmss.Names

/-!
# The `.rodata` round constants label for x86-64 `signatures-x86_64.s`
-/

namespace NativeRustcX64

/-- The label of the Keccak round constants in rustc's assembly. `Common.rc_data` checks that the table at it holds them. -/
@[expose] public def roundConstantsLabel : String := Xmss.Symbols.rodata0Label

end NativeRustcX64
