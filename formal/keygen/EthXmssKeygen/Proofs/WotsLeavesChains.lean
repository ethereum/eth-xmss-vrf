module

public import EthXmssKeygen.Proofs.WotsLeavesInit

/-!
# The loop over the 80 chains

Each turn reads a secret, walks its chain, and absorbs its end; then the padding closes the sponge
of the public key.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen.Wots

variable {W : Std.Usize}

/-- The message of the public key after the ends of its first `i` chains. -/
def pkStream (π : Oracle) (P S : Spec.Bytes) (e i : ℕ) : Spec.Bytes :=
  P ++ Spec.adrs Spec.WOTS_PK e ++ (List.range i).flatMap (chainEnd π P S e)

private theorem run_length {π : Oracle} (hπ : π.IsKeccak) (P a x : Spec.Bytes) :
    (run π (Spec.th P a x)).length = 20 := by
  rw [run_th hπ]; simp [Keccak.digestBytes, Keccak.wordBytes]

private theorem pkStream_succ (π : Oracle) (P S : Spec.Bytes) (e i : ℕ) :
    pkStream π P S e (i + 1) = pkStream π P S e i ++ chainEnd π P S e i := by
  simp [pkStream, List.range_succ]

private theorem pkStream_length {π : Oracle} (hπ : π.IsKeccak) {P : Spec.Bytes} (hP : P.length = 20)
    (S : Spec.Bytes) (e i : ℕ) : (pkStream π P S e i).length = 42 + 20 * i := by
  have h : ∀ j, (chainEnd π P S e j).length = 20 := fun j => run_length hπ _ _ _
  induction i with
  | zero => simp [pkStream, hP, adrs_length]
  | succ i ih => rw [pkStream_succ, List.length_append, ih, h]; omega

/-- The sponge of the public key after the ends of its first `i` chains. -/
def pkAfter (π : Oracle) (P S : Spec.Bytes) (e i : ℕ) : Model.KeccakState :=
  absorbFrom 0 (Vector.replicate 25 0) (pkStream π P S e i)

/-- The loop over the chains absorbs the 80 ends of each lane. -/
theorem chains_spec (h : KeccakF) {π : Oracle} (hπ : π.IsKeccak) {P S : Spec.Bytes}
    (hS : S.length = 32) (e : ℕ → ℕ) (b : Std.Usize) (hW : b.val ≤ W.val) (h8 : b.val ≤ 8)
    (sh ch pk : Array St W) (p0 p1 p2 : Std.U64) (hP : IsDigest P p0.val p1.val p2.val)
    (l3 l4 d0 d1 d2 : Regs) (sw pw : Std.Usize) (ha : Addr b.val e l3 l4)
    (hs : AtWord (fun l => shakeStart P S (e l)) b.val 0 sh sw)
    (hp : AtByte (fun l => pkAfter π P S (e l) 0) b.val 42 pk pw) :
    ∃ r, xmss.fused.wots_leaves_with_loop0_loop1 ⟨0#usize, 80#usize⟩ sh ch pk p0 p1 p2 l3 l4
        d0 d1 d2 b sw pw = ok r ∧
      AtByte (fun l => pkAfter π P S (e l) 80) b.val 1642 r.2.2.1 r.2.2.2.2.2.2 := by
  refine range_loop (fun it (x : Array St W × Array St W × Array St W × Regs × Regs × Regs ×
      Std.Usize × Std.Usize) =>
    xmss.fused.wots_leaves_with_loop0_loop1 it x.1 x.2.1 x.2.2.1 p0 p1 p2 l3 l4 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 b x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) 80#usize
    (fun j x => (j < 80 → AtWord (fun l => shakeStart P S (e l)) b.val (secretWord j) x.1
        x.2.2.2.2.2.2.1) ∧
      AtByte (fun l => pkAfter π P S (e l) j) b.val (42 + 20 * j) x.2.2.1 x.2.2.2.2.2.2.2) _
    (fun i x hi h => ⟨(x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2), ?_, h.2⟩)
    (fun i x hi hx => ?_) _ (sh, ch, pk, d0, d1, d2, sw, pw) (by simp) ⟨fun _ => hs, hp⟩
  · rw [xmss.fused.wots_leaves_with_loop0_loop1, next_none i _ hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i _ hi
    have hi : i.val < 80 := hi
    obtain ⟨sh1, sw1, c0, c1, c2, e1, a1, v1⟩ := pull_start_spec h P S hP.1 hS e i b hi hW h8 x.1
      x.2.2.2.2.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 (hx.1 hi)
    obtain ⟨r, e2, v2⟩ := walk_chain_spec h hπ P e _ i b hi hW h8 x.2.1 l3 l4 c0 c1 c2 p0 p1 p2
      hP ha v1
    obtain ⟨pk1, pw1, e3, a3⟩ := push_end_spec h i b hW h8 _ _ x.2.2.1 x.2.2.2.2.2.2.2 _ _ _ hx.2 v2
    refine ⟨(sh1, r.1, pk1, r.2.1, r.2.2.1, r.2.2.2, sw1, pw1), ⟨fun hlt => a1 (by omega), a3.1,
      fun l hl => ?_⟩, i', hi', ?_⟩
    · rw [a3.2 l hl]
      simp only [pkAfter]
      rw [pkStream_succ, absorbFrom_append, pkStream_length hπ hP.1, Nat.zero_add]
      rfl
    · rw [xmss.fused.wots_leaves_with_loop0_loop1, hn]
      simp only [bind_ok, e1, e2, e3, uncurry]

/-- The last loop before the permutation XORs the padding in. -/
theorem pad_spec (b : Std.Usize) (hW : b.val ≤ W.val) (pk : Array St W) :
    ∃ r, xmss.fused.wots_leaves_with_loop0_loop2 ⟨0#usize, b⟩ pk = ok r ∧
      Filled (fun l => xorWord (xorWord (pk.val[l]!) 1#usize
        (shl (core.convert.num.FromU64U8.from 1#u8) 16)) 16#usize 9223372036854775808#u64)
        pk b.val r := by
  refine range_loop (fun it x => xmss.fused.wots_leaves_with_loop0_loop2 it x) b (Filled _ pk) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.wots_leaves_with_loop0_loop2, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have hiW : i.val < W.val := by omega
    have e : x.val[i.val]! = pk.val[i.val]! := by rw [h]; simp
    have hset : ∀ v w : St, (x.set i v).set i w = x.set i w := fun v w => by
      rw [Array.eq_iff]; simp [Array.set_val_eq]
    refine ⟨_, h.set hiW rfl, i', hi', ?_⟩
    rw [xmss.fused.wots_leaves_with_loop0_loop2, hn]
    simp only [bind_ok, uncurry_apply_pair, lift, keccak.simd.KECCAK_PAD, shl_16,
      index_eq _ i hiW, index_mut_eq _ i hiW, set_get _ _ _ _ hiW, ↓reduceIte, padLast_eq,
      index25 _ 1#usize (by simp), update25 _ 1#usize _ (by simp),
      index25 _ 16#usize (by simp), update25 _ 16#usize _ (by simp), e, xorWord, hset]

/-- The padding of the public key's message, as the kernel writes it. -/
theorem absorb_padding (s : Model.KeccakState) :
    absorbFrom 1642 s (padding Keccak.padFirst 10) =
      Keccak.keccakF1600 (xorLane (xorLane s 1 (2 ^ 16)) 16 (2 ^ 63)) := by
  have h1 := absorbFrom_piece 1642 s [Keccak.padFirst] (by simp) (by simp)
  have h2 := absorbFrom_zeros 1643 124 (xorLane s 1 (2 ^ 16)) (by norm_num)
  have h3 := absorbFrom_piece 1767 (xorLane s 1 (2 ^ 16)) [0x80] (by simp) (by simp)
  have e : padding Keccak.padFirst 10 =
      [Keccak.padFirst] ++ (List.replicate 124 0 ++ [0x80]) := by simp [padding]
  rw [e, absorbFrom_append, absorbFrom_append, h1]
  simp only [List.length_replicate, List.length_singleton]
  norm_num [Keccak.padFirst, leNat_cons] at h2 h3 ⊢
  rw [h2, h3]

/-- After the last permutation, each state starts with the public key of its lane. -/
theorem final_spec {π : Oracle} (hπ : π.IsKeccak) {P S : Spec.Bytes} (hP : P.length = 20) (e : ℕ)
    (st : St) (h : lanes st = absorbFrom 1642 (pkAfter π P S e 80) (padding Keccak.padFirst 10)) :
    IsDigest (run π (Spec.wotsPk P S e)) (st.val[0]!).val (st.val[1]!).val
      ((st.val[2]!).val % 2 ^ 32) := by
  have hl := pkStream_length hπ hP S e 80
  have hs : lanes st = absorbFrom 0 (Vector.replicate 25 0)
      (pkStream π P S e 80 ++ padding Keccak.padFirst 10) := by
    rw [h, absorbFrom_append, hl]; rfl
  rw [wotsPk_eq hπ, ← lane_lanes_toNat st 0 (by omega), ← lane_lanes_toNat st 1 (by omega),
    ← lane_lanes_toNat st 2 (by omega)]
  exact isDigest_th hπ _ _ _ 10 (by rw [← pkStream, hl]) (by norm_num) hs

end EthXmssKeygen.Wots
