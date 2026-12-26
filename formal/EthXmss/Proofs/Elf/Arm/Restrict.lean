module

public import EthXmss.Proofs.Elf.Arm.Basic
public import EthXmss.Proofs.Elf.ReadRegions

/-!
# Memory restriction helpers for AArch64 confinement proofs
-/

namespace EthXmss.Model.Arm

public section

export EthXmss.Model (BytesAt.restrict Mapped.restrict)

end

end EthXmss.Model.Arm
