module

public import EthXmss.Proofs.Elf.X64.Basic
public import EthXmss.Proofs.Elf.ReadRegions

/-!
# Memory restriction helpers for x86-64 confinement proofs
-/

namespace NativeRustcX64

public section

export NativeRustc (BytesAt.restrict Mapped.restrict)

end

end NativeRustcX64
