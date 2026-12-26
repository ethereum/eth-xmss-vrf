module

public import EthXmss.Proofs.Elf.X64.Basic
public import EthXmss.Proofs.Elf.ReadRegions

/-!
# Memory restriction helpers for x86-64 confinement proofs
-/

namespace EthXmss.Model.X64

public section

export EthXmss.Model (BytesAt.restrict Mapped.restrict)

end

end EthXmss.Model.X64
