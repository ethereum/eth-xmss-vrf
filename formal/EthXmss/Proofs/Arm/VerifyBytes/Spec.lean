module

public import EthXmss.Proofs.Arm.VerifyBytes.LeafAndFold

/-!
# End-to-end AArch64 `verify_bytes` specification

Glues Stages 1–6 (`Stage12`, `Stage3`, `Chains`, `LeafAndFold`) into the single `Spec` theorem
`verify_bytes_spec` matching `EthXmss.Model.Xmss.xmssVerifyBytes`.
-/

namespace EthXmss.Proofs.Arm.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.Arm EthXmss.Model.Arm.Sym
open EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Arm.Update EthXmss.Proofs.Arm.Finalize EthXmss.Proofs.Arm.Hash
open EthXmss.Proofs.Common EthXmss.Proofs.Common.XmssModel

public section

private theorem xmssVerifyBytes_of_sum_eq (pkB msgB sigB : List UInt8)
    (h160 : ((digits (messageDigest (slice sigB 4 20) (slice pkB 0 20) (pkB.drop 20)
      (u32Of (slice sigB 0 4).reverse) msgB)).map UInt8.toNat).sum = 160) :
    xmssVerifyBytes pkB msgB sigB =
      (root (slice pkB 0 20) (u32Of (slice sigB 0 4).reverse) (Signature.fromBytes sigB).path
        (th (slice pkB 0 20) (adrs 1 (u32Of (slice sigB 0 4).reverse) 0 0)
          (chainEnds (slice pkB 0 20) (u32Of (slice sigB 0 4).reverse)
            (digits (messageDigest (slice sigB 4 20) (slice pkB 0 20) (pkB.drop 20)
              (u32Of (slice sigB 0 4).reverse) msgB))
            (Signature.fromBytes sigB).chainValues).flatten) == pkB.drop 20) := by
  unfold xmssVerifyBytes verify wotsLeaf codeword
  have h1 : (PublicKey.fromBytes pkB).publicParam = slice pkB 0 20 := by simp [PublicKey.fromBytes, slice]
  have h2 : (PublicKey.fromBytes pkB).merkleRoot = pkB.drop 20 := rfl
  have h3 : (Signature.fromBytes sigB).leafIndex = u32Of (slice sigB 0 4).reverse := by
    simp [Signature.fromBytes, slice]
  have h4 : (Signature.fromBytes sigB).randomizer = slice sigB 4 20 := rfl
  rw [h1, h2, h3, h4]
  generalize digits (messageDigest (slice sigB 4 20) (slice pkB 0 20) (pkB.drop 20)
    (u32Of (slice sigB 0 4).reverse) msgB) = ds at h160 ⊢
  rw [beq_iff_eq.mpr h160]; rfl

private theorem xmssVerifyBytes_of_sum_ne (pkB msgB sigB : List UInt8)
    (h160 : ((digits (messageDigest (slice sigB 4 20) (slice pkB 0 20) (pkB.drop 20)
      (u32Of (slice sigB 0 4).reverse) msgB)).map UInt8.toNat).sum ≠ 160) :
    xmssVerifyBytes pkB msgB sigB = false := by
  unfold xmssVerifyBytes verify wotsLeaf codeword
  have h1 : (PublicKey.fromBytes pkB).publicParam = slice pkB 0 20 := by simp [PublicKey.fromBytes, slice]
  have h2 : (PublicKey.fromBytes pkB).merkleRoot = pkB.drop 20 := rfl
  have h3 : (Signature.fromBytes sigB).leafIndex = u32Of (slice sigB 0 4).reverse := by
    simp [Signature.fromBytes, slice]
  have h4 : (Signature.fromBytes sigB).randomizer = slice sigB 4 20 := rfl
  rw [h1, h2, h3, h4]
  generalize digits (messageDigest (slice sigB 4 20) (slice pkB 0 20) (pkB.drop 20)
    (u32Of (slice sigB 0 4).reverse) msgB) = ds at h160 ⊢
  rw [beq_eq_false_iff_ne.mpr h160]; rfl

private theorem length_chainEnds_flatten (pp : List UInt8) (e : UInt32) (d sigB : List UInt8)
    (hsigL : sigB.length = 2264) :
    (chainEnds pp e d (Signature.fromBytes sigB).chainValues).flatten.length = 1600 := by
  have hlen_each : ∀ x ∈ chainEnds pp e d (Signature.fromBytes sigB).chainValues, x.length = 20 := by
    intro x hx; simp only [chainEnds, List.mem_map, List.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    refine length_chain _ _ _ _ _ _ ?_
    simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hc, Option.map_some, Option.getD_some, slice, List.length_take,
      List.length_drop, hsigL]; omega
  rw [List.length_flatten, List.map_congr_left (g := fun _ => 20) hlen_each,
    List.map_const', List.sum_replicate, smul_eq_mul]; simp [chainEnds]

variable [Host] {k : Nat}

set_option linter.constructorNameAsVariable false in
/-- Full functional + framing specification of AArch64 `verify_bytes`:
writes `0xff` at `[X0]` if `xmssVerifyBytes pkB msgB sigB = true` and `6` otherwise,
modifies only `[X0, X0+8)` and `[SP - 3408, SP)`, and preserves callee-saved registers. -/
theorem verify_bytes_spec (hp : Placed VerifyBytes.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    (hhash : Spec (Labels.label Hash.entryLabel) Hash.HashPre Hash.HashPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    (pkB msgB sigB : List UInt8) :
    Spec (Labels.label VerifyBytes.entryLabel) (VerifyBytesPre pkB msgB sigB)
      (VerifyBytesPost pkB msgB sigB) := by
  intro m0 hpre
  rw [hp.label VerifyBytes.entry_at]
  obtain ⟨hpkL, _, hsigL, hstk, _, _, hmapO, hnwO, hapO, _⟩ := id hpre
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (slice sigB 0 4).reverse
  set md := messageDigest (slice sigB 4 20) (slice pkB 0 20) (pkB.drop 20) e msgB
  have hmdEq : slice pkB 20 20 = pkB.drop 20 := by
    simp only [slice]; exact List.take_of_length_le (by simp [hpkL])
  refine Eventually.bind (stage12_spec hp hmemcpy hhash hpre)
    fun st2 ⟨hpc2, hsp2, hx20_2, hfs2, hsigW2, hidx2, hdig2, hsame2, hke2⟩ => ?_
  rw [hmdEq] at hdig2
  refine Eventually.bind (stage3_spec (md := md) hp hpre hpc2 hsp2 hx20_2
      hfs2 hsigW2 hidx2 hdig2 hsame2 hke2)
    fun st3 hst3 => ?_
  by_cases h160 : ((digits md).map UInt8.toNat).sum = 160
  · simp only [h160, ↓reduceIte] at hst3
    obtain ⟨hpc3, hsp3, hx20_3, hx21_3, hx24_3, hx25_3, hx26_3, hx27_3,
      hfs3, hepoch3, hidx3, hdig3, hsame3, hke3⟩ := hst3
    refine Eventually.bind (stage4_chains_spec hp hmemset hmemcpy hupdate hfinalize hpre
        hpc3 hsp3 hx20_3 hx21_3 hx24_3 hx25_3 hx26_3 hx27_3 hfs3 hepoch3 hidx3 hdig3 hsame3 hke3)
      fun st4 ⟨hpc4, hsp4, hx20_4, hx21_4, hfs4, hepoch4, hidx4, hends4, hsame4, hke4⟩ => ?_
    refine Eventually.bind (stage5_leaf_spec hp hmemset hupdate hfinalize hpre
        (length_chainEnds_flatten _ _ _ _ hsigL)
        hpc4 hsp4 hx20_4 hx21_4 hfs4 hepoch4 hidx4 hends4 hsame4 hke4)
      fun st5 ⟨hpc5, hsp5, hx19_5, hx20_5, hx21_5, hx22_5, hx23_5, hx24_5, hx25_5, hx26_5, hx27_5,
        hfs5, hleaf5, hsame5, hke5⟩ =>
    stage6_fold_and_cmp_spec hp hmemset hmemcpy hmemcmp hupdate hfinalize hpre
      (length_th _ _ _) (xmssVerifyBytes_of_sum_eq pkB msgB sigB h160)
      hpc5 hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5
      hfs5 hleaf5 hsame5 hke5
  · simp only [h160, ↓reduceIte] at hst3
    obtain ⟨hpc3, hsp3, hfs3, hsame3, hke3⟩ := hst3
    exact epilogue_err_spec hp hstk hmapO hnwO hapO hpc3 hsp3 hfs3
      (xmssVerifyBytes_of_sum_ne pkB msgB sigB h160)
      (fun p hp' => hsame3 p (fun h => hp' (.inr h))) hke3

end

end EthXmss.Proofs.Arm.VerifyBytes
