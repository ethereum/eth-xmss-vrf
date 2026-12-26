module

public import EthXmss.Proofs.X64.VerifyBytes.LeafAndFold

/-!
# End-to-end x86-64 `verify_bytes` specification

Glues Stages 1–6 (`Stage12`, `Stage3`, `Chains`, `LeafAndFold`) into the single `Spec` theorem
`verify_bytes_spec` matching `EthXmss.Model.Xmss.xmssVerifyBytes`.
-/

namespace EthXmss.Proofs.X64.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.X64 EthXmss.Model.X64.Sym
open EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.X64.Update EthXmss.Proofs.X64.Finalize EthXmss.Proofs.X64.Hash
open EthXmss.Proofs.Common EthXmss.Proofs.Common.XmssModel

public section

private theorem xmssVerifyBytes_of_sum_eq (pkB msgB sigB : List UInt8)
    (h160 : ((digits (messageDigest (slice sigB 4 20) (pkB.take 20) (pkB.drop 20)
      (u32Of (sigB.take 4).reverse) msgB)).map UInt8.toNat).sum = 160) :
    xmssVerifyBytes pkB msgB sigB =
      (root (pkB.take 20) (u32Of (sigB.take 4).reverse) (Signature.fromBytes sigB).path
        (th (pkB.take 20) (adrs 1 (u32Of (sigB.take 4).reverse) 0 0)
          (chainEnds (pkB.take 20) (u32Of (sigB.take 4).reverse)
            (digits (messageDigest (slice sigB 4 20) (pkB.take 20) (pkB.drop 20)
              (u32Of (sigB.take 4).reverse) msgB))
            (Signature.fromBytes sigB).chainValues).flatten) == pkB.drop 20) := by
  unfold xmssVerifyBytes verify wotsLeaf codeword
  have h1 : (PublicKey.fromBytes pkB).publicParam = pkB.take 20 := rfl
  have h2 : (PublicKey.fromBytes pkB).merkleRoot = pkB.drop 20 := rfl
  have h3 : (Signature.fromBytes sigB).leafIndex = u32Of (sigB.take 4).reverse := rfl
  have h4 : (Signature.fromBytes sigB).randomizer = slice sigB 4 20 := rfl
  rw [h1, h2, h3, h4]
  generalize digits (messageDigest (slice sigB 4 20) (pkB.take 20) (pkB.drop 20)
    (u32Of (sigB.take 4).reverse) msgB) = ds at h160 ⊢
  rw [beq_iff_eq.mpr h160]; rfl

private theorem xmssVerifyBytes_of_sum_ne (pkB msgB sigB : List UInt8)
    (h160 : ((digits (messageDigest (slice sigB 4 20) (pkB.take 20) (pkB.drop 20)
      (u32Of (sigB.take 4).reverse) msgB)).map UInt8.toNat).sum ≠ 160) :
    xmssVerifyBytes pkB msgB sigB = false := by
  unfold xmssVerifyBytes verify wotsLeaf codeword
  have h1 : (PublicKey.fromBytes pkB).publicParam = pkB.take 20 := rfl
  have h2 : (PublicKey.fromBytes pkB).merkleRoot = pkB.drop 20 := rfl
  have h3 : (Signature.fromBytes sigB).leafIndex = u32Of (sigB.take 4).reverse := rfl
  have h4 : (Signature.fromBytes sigB).randomizer = slice sigB 4 20 := rfl
  rw [h1, h2, h3, h4]
  generalize digits (messageDigest (slice sigB 4 20) (pkB.take 20) (pkB.drop 20)
    (u32Of (sigB.take 4).reverse) msgB) = ds at h160 ⊢
  rw [beq_eq_false_iff_ne.mpr h160]; rfl

private theorem length_chainEnds_flatten (pp : List UInt8) (e : UInt32) (d sigB : List UInt8)
    (hsigL : sigB.length = 2264) :
    (chainEnds pp e d (Signature.fromBytes sigB).chainValues).flatten.length = 1600 := by
  have hlen_each : ∀ x ∈ chainEnds pp e d (Signature.fromBytes sigB).chainValues, x.length = 20 := by
    intro x hx; simp only [chainEnds, List.mem_map, List.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hl : ∀ s st v, v.length = 20 → (chain pp e c s st v).length = 20 := by
      intro s st; induction st generalizing s with
      | zero => intro v hv; simpa [chain_zero] using hv
      | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
    refine hl _ _ _ ?_
    simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hc, Option.map_some, Option.getD_some, slice, List.length_take,
      List.length_drop, hsigL]; omega
  rw [List.length_flatten, List.map_congr_left (g := fun _ => 20) hlen_each,
    List.map_const', List.sum_replicate, smul_eq_mul]; simp [chainEnds]

variable [Host] {k : Nat}

set_option linter.constructorNameAsVariable false in
/-- Full functional + framing specification of x86-64 `verify_bytes`:
writes `0xff` at `[rdi]` if `xmssVerifyBytes pkB msgB sigB = true` and `6` otherwise,
modifies only `[rdi, rdi+8)` and `[rsp - 3552, rsp)`, and preserves callee-saved registers. -/
theorem verify_bytes_spec (hp : Placed VerifyBytes.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) XmssMemcpyPre XmssMemcpyPost)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    (hhash : Spec (Labels.label Hash.entryLabel) Hash.HashPre Hash.HashPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a))
    (pkB msgB sigB : List UInt8) :
    Spec (Labels.label VerifyBytes.entryLabel) (VerifyBytesPre pkB msgB sigB)
      (VerifyBytesPost pkB msgB sigB) := by
  intro m0 hpre
  rw [hp.label VerifyBytes.entry_at]
  have hstk := hpre.2.2.2.1
  have hsigL := hpre.2.2.1
  have ⟨hsbN, hfrmN, _, hsbNw, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  unfold NoWrap at hsbNw hfrmNw
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  refine Eventually.bind (stage1_digest_spec hp hmemcpy hhash m0 hpre)
    fun st1 ⟨hpc1, hrsp1, hrdx1, hrsi1, hfs1, hsigW1, hpkW1, hpk20W1, hsig4_1, hmd1, hsame1, hke1⟩ => ?_
  set e := u32Of (sigB.take 4).reverse
  set md := messageDigest (slice sigB 4 20) (pkB.take 20) (pkB.drop 20) e msgB
  have hmdEq : messageDigest (List.take 20 (List.drop 4 sigB)) (pkB.take 20) (pkB.drop 20) e msgB = md := rfl
  rw [hmdEq] at hmd1
  have hmdL : md.length = 32 := XmssModel.length_hashBytes _
  refine Eventually.bind (stage2_digits_spec hp hstk hmdL hpc1 hrsp1 hrdx1 hrsi1 hmd1 hke1)
    fun st2 ⟨hpc2, hrsp2, hdig2, hsame2_1, hke2_1⟩ => ?_
  change SameOutside st1.data.dmem st2.data.dmem (InRange (frm + 200#64) 80) at hsame2_1
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hke2_1 p (hke1 p hp')
  have hsame2 : SameOutside m0.dmem st2.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame2_1 p (fun h => hp' (by
          rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
          change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsame1 p hp']
  have liftW2 : ∀ (o : Nat) {v : BitVec 64}, (o < 193 ∨ (280 ≤ o ∧ o ≤ 2824)) →
      WordAt st1.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st2.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame2_1 _ (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
      ← addr_add]
    exact hw j (by simp [hj])
  have hfs2 : FrameSaved m0 st2.data.dmem :=
    ⟨liftW2 2776 (by omega) hfs1.1, liftW2 2784 (by omega) hfs1.2.1, liftW2 2792 (by omega) hfs1.2.2.1,
     liftW2 2800 (by omega) hfs1.2.2.2.1, liftW2 2808 (by omega) hfs1.2.2.2.2.1, liftW2 2816 (by omega) hfs1.2.2.2.2.2.1,
     fun j hj => by
       show st2.data.dmem.get? (frm + BitVec.ofNat 64 (2824 + j)) = _
       rw [hsame2_1 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)]
       exact hfs1.2.2.2.2.2.2.1 j hj,
     liftW2 192 (by omega) hfs1.2.2.2.2.2.2.2⟩
  have hsig4_2 : BytesAt st2.data.dmem (frm + 88#64) (sigB.take 4) := fun j hj => by
    have hj4 : j < 4 := by simp [hsigL] at hj; exact hj
    rw [addr_add, hsame2_1 _ (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
      ← addr_add]
    exact hsig4_1 j hj
  refine Eventually.bind (stage3_codeword_spec hp hpre hpc2 hrsp2 hfs2
      (liftW2 104 (by omega) hsigW1) (liftW2 128 (by omega) hpkW1) (liftW2 1168 (by omega) hpk20W1)
      hsig4_2 hdig2 hsame2 hke2)
    fun st3 hst3 => ?_
  by_cases h160 : ((digits md).map UInt8.toNat).sum = 160
  · simp only [h160, ↓reduceIte] at hst3
    obtain ⟨hpc3, hrsp3, hrax3, hrbx3, hr15_3, hr14_3, hrbp3, hfs3, hdig3, hsig4_3, hrev3,
      hsig1624_3, hsig24_3, hpkW3, hpk20W3, hsame3, hke3⟩ := hst3
    refine Eventually.bind (stage4_chains_spec hp hmemset hupdate hfinalize hpre
        hpc3 hrsp3 hrax3 hrbx3 hr15_3 hr14_3 hrbp3 hfs3 hdig3 hsig4_3 hrev3
        hsig1624_3 hsig24_3 hpkW3 hpk20W3 hsame3 hke3)
      fun st4 ⟨hpc4, hrsp4, hfs4, hsig4_4, hrev4, hsig1624_4, hpkW4, hpk20W4, hends4, hsame4, hke4⟩ => ?_
    refine Eventually.bind (stage5_leaf_spec hp hmemset hupdate hfinalize hpre
        (length_chainEnds_flatten _ _ _ _ hsigL)
        hpc4 hrsp4 hfs4 hsig4_4 hrev4 hsig1624_4 hpkW4 hpk20W4 hends4 hsame4 hke4)
      fun st5 ⟨hpc5, hrsp5, hr14_5, hr15_5, hrbp5, hrbx5, hr12_5, hfs5, hpkW5, hpk20W5, hleaf5, hsame5, hke5⟩ =>
    stage6_fold_and_cmp_spec hp hmemset hmemcmp hupdate hfinalize hpre
      (length_th _ _ _) (xmssVerifyBytes_of_sum_eq pkB msgB sigB h160)
      hpc5 hrsp5 hr14_5 hr15_5 hrbp5 hrbx5 hr12_5 hfs5 hpkW5 hpk20W5 hleaf5 hsame5 hke5
  · simp only [h160, ↓reduceIte] at hst3
    obtain ⟨hpc3, hrsp3, hfs3, hsame3, hke3⟩ := hst3
    exact epilogue_err_spec hp hpre (xmssVerifyBytes_of_sum_ne pkB msgB sigB h160) hpc3 hrsp3 hfs3 hsame3 hke3

end

end EthXmss.Proofs.X64.VerifyBytes
