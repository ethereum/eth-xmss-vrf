module

public import EthXmss.Proofs.Elf.Arm.Basic
public import EthXmss.Proofs.Elf.ReadRegions

/-!
# Memory restriction helpers for AArch64 confinement proofs
-/

namespace NativeRustcArm

public section

export NativeRustc (BytesAt.restrict Mapped.restrict)

end

end NativeRustcArm
