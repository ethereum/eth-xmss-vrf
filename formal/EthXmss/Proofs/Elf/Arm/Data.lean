module

public import EthXmss.Model.Arm

/-!
# Data-label lookup lemma for AArch64
-/

namespace EthXmss.Model.Arm

public section

theorem tableAt_of_dataAt {l : Label} {ds : List Directive} {bs : List UInt8}
    (h : dataAt l ds = some bs) : tableAt l ds = bs := by simp [tableAt, h]

end

end EthXmss.Model.Arm
