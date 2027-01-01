module

public import EthXmssKeygen.Statements.Tree
public import EthXmssKeygen.Statements.Keccak
public import EthXmssKeygen.Proofs.Externals
import EthXmssKeygen.Proofs.Lanes
import Proof.Spec.Lists

/-!
# Addresses, key values, surrogates and nodes

The functions of `src/xmss/primitives.rs` and the hashes of `src/xmss/keygen.rs`, given the two
sponges.
-/

public section

open Aeneas Aeneas.Std Result WP eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

/-! ### Bytes -/

private theorem bytes_append (l m : List Std.U8) : bytes (l ++ m) = bytes l ++ bytes m :=
  List.map_append

/-- The first byte of a word is the word modulo 256. -/
private theorem byte_eq {w : ℕ} (v : BitVec w) (n : ℕ) (h : v.toNat % 256 = n % 256) :
    UInt8.ofBitVec (v.setWidth 8) = n.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simpa using h

/-- The four bytes of an integer, big-endian. -/
private theorem toBEBytes_cases (x : Std.U32) :
    ∃ a b c d, x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) = [a, b, c, d] ∧
      Spec.be 4 x.val = bytes [a, b, c, d] := by
  have hlen : (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)).length = 4 := by simp
  obtain ⟨a, b, c, d, h⟩ := List.length_eq_four.mp hlen
  exact ⟨a, b, c, d, h, by
    rw [← bytes_to_be_bytes, ← h]; simp [core.num.U32.to_be_bytes]⟩

private theorem be_one (x : Std.U8) : Spec.be 1 x.val = bytes [x] := by
  obtain ⟨v⟩ := x
  change BitVec 8 at v
  have hv : (UScalar.mk v : Std.U8).val = v.toNat := rfl
  have := byte_eq v v.toNat rfl
  simp [Spec.be, bytes, hv, ← this]

/-! ### Addresses -/

/-- `adrs` is the specification's 22-byte address. -/
@[step]
theorem adrs_spec (typ : Std.U8) (kp w2 w3 : Std.U32) :
    xmss.primitives.adrs typ kp w2 w3 ⦃ a =>
      bytes a.val = Spec.adrs typ.val kp.val w2.val w3.val ⦄ := by
  unfold xmss.primitives.adrs
  step*
  obtain ⟨k0, k1, k2, k3, hk, hk'⟩ := toBEBytes_cases kp
  obtain ⟨m0, m1, m2, m3, hm, hm'⟩ := toBEBytes_cases w2
  obtain ⟨n0, n1, n2, n3, hn, hn'⟩ := toBEBytes_cases w3
  have ha1 : a1.val = (List.replicate 22 0#u8).set 9 typ := by simp [a1_post, Array.repeat]
  rw [Spec.adrs, hk', hm', hn', be_one, s6_post2, s3_post2, s_post2, ha1, s8_post, s7_post,
    s5_post, s4_post, s2_post, s1_post, Array.val_to_slice, Array.val_to_slice,
    Array.val_to_slice, a2_post, a4_post, a6_post, hk, hm, hn]
  simp [bytes, Spec.be, List.setSlice!, List.range_succ]

/-! ### Hashes -/

private theorem bytes_take (l : List Std.U8) (n : ℕ) : bytes (l.take n) = (bytes l).take n :=
  List.map_take

private theorem try_from_ok {N : Std.Usize} (inst : core.marker.Copy Std.U8) (s : Slice Std.U8)
    (hs : s.val.length = N.val) :
    core.array.TryFromArrayCopySlice.try_from N inst s ⦃ r => ∃ v, r = .Ok v ∧ v.val = s.val ⦄ := by
  have hs' : s.length = N := hs
  simp [core.array.TryFromArrayCopySlice.try_from, hs']

private theorem N_val : xmss.N.val = 20 := by rw [xmss.N]; rfl

/-- `th` is the specification's tweakable hash. -/
private theorem th_spec {π : Oracle} (hπ : π.IsKeccak) (h : Hash3) (P : Array Std.U8 20#usize)
    (a : Array Std.U8 22#usize) (x : Slice Std.U8) :
    xmss.primitives.th P a x ⦃ d =>
      bytes d.val = run π (Spec.th (bytes P.val) (bytes a.val) (bytes x.val)) ⦄ := by
  have h' (a b c : Slice Std.U8) : keccak.scalar.hash3 a b c ⦃ d =>
      bytes d.val = Keccak.digestBytes
        (Keccak.keccak256 (bytes a.val ++ bytes b.val ++ bytes c.val)) ⦄ := by
    obtain ⟨d, hd, hd'⟩ := h a b c
    rw [hd]
    simpa using hd'
  unfold xmss.primitives.th xmss.primitives.truncate
  step as ⟨sP, hP⟩
  step
  step with h'
  step
  · simp [N_val]
  step with try_from_ok
  · exact s_post1.trans N_val
  subst r_post
  simp only [core.result.Result.unwrap, spec_ok]
  rw [r_post1, s_post, run_th hπ, N_val, Array.val_to_slice, List.slice, List.drop_zero, bytes_take,
    a1_post, hP, s1_post, Array.val_to_slice, Array.val_to_slice]

/-- Four bytes hold an integer modulo `2^32`. -/
private theorem be_mod (n : ℕ) : Spec.be 4 (n % 2 ^ 32) = Spec.be 4 n := by
  refine List.map_congr_left fun i hi => UInt8.toNat_inj.mp ?_
  have hi : i < 4 := by simpa using hi
  interval_cases i <;> simp <;> omega

/-- The cast of a level to 32 bits does not change its address. -/
private theorem adrs_cast (typ kp w3 : ℕ) (x : Std.Usize) :
    Spec.adrs typ kp (UScalar.cast .U32 x).val w3 = Spec.adrs typ kp x.val w3 := by
  have h : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := UScalar.cast_val_eq _ _
  rw [h, Spec.adrs, Spec.adrs, be_mod]

private theorem adrs_tree_val : xmss.primitives.ADRS_TREE.val = Spec.TREE := by
  rw [xmss.primitives.ADRS_TREE]; rfl

private theorem adrs_surrogate_val : xmss.primitives.ADRS_SURROGATE.val = Spec.SURROGATE := by
  rw [xmss.primitives.ADRS_SURROGATE]; rfl

private theorem adrs_keys_val : xmss.primitives.ADRS_KEYS.val = Spec.KEYS := by
  rw [xmss.primitives.ADRS_KEYS]; rfl

/-- `node` is the specification's tree node. -/
theorem node {π : Oracle} (hπ : π.IsKeccak) (h : Hash3) : Node π := by
  intro P level j children
  apply exists_of_spec
  unfold xmss.primitives.node xmss.primitives.node_adrs xmss.primitives.th_digests
  step*
  apply spec_mono (th_spec hπ h P a s1)
  intro d hd
  rw [hd, a_post, x_post, adrs_cast, adrs_tree_val, s1_post, s_post,
    Array.val_to_slice, ← digests_flatten]
  rfl

private theorem spec_of_shake3 (h : Shake3) (a b c out : Slice Std.U8) :
    keccak.scalar.shake3 a b c out ⦃ out' => out'.val.length = out.val.length ∧
      bytes out'.val = (Keccak.shake256 (bytes a.val ++ bytes b.val ++ bytes c.val)
        out.val.length).toList ⦄ := by
  obtain ⟨d, hd, hd'⟩ := h a b c out
  have := congrArg List.length hd'
  rw [hd, spec_ok]
  exact ⟨by simpa [bytes] using this, hd'⟩

private theorem bytes_rows (N n : ℕ) (l : List Std.U8) :
    (rows N n l).map bytes = rows N n (bytes l) := by
  simp [rows, bytes, List.map_take, List.map_drop]

/-- `secrets` fills its output with the specification's secrets. -/
private theorem secrets_spec {π : Oracle} (hπ : π.IsKeccak) (h : Shake3) (P : Array Std.U8 20#usize)
    (S : Array Std.U8 32#usize) (a : Array Std.U8 22#usize)
    (out : Slice (Array Std.U8 20#usize)) (hout : out.val.length * 20 ≤ Usize.max) :
    xmss.keygen.secrets P S a out ⦃ out' => out'.val.length = out.val.length ∧
      digests out'.val =
        run π (Spec.secrets (bytes P.val) (bytes S.val) out.val.length (bytes a.val)) ⦄ := by
  have h' := spec_of_shake3 h
  unfold xmss.keygen.secrets
  step*
  have hs4 : s4.val.length = out.val.length * 20 := by rw [s4_post, s3_post1]
  obtain ⟨hlen, hrows, -⟩ := s3_post2 s4 hs4
  refine ⟨hlen, ?_⟩
  have hdig (l : List (Array Std.U8 20#usize)) : digests l = (l.map (·.val)).map bytes := by
    simp [digests]
  rw [hdig, hrows, bytes_rows, Spec.secrets, run_map, run_shake256 hπ, Spec.chunks]
  have hlen' : (bytes s4.val).length = out.val.length * 20 := by simpa [bytes] using hs4
  rw [s4_post1, s_post, s1_post, s2_post, s3_post1, Array.val_to_slice, Array.val_to_slice,
    Array.val_to_slice] at hlen' ⊢
  exact (Spec.toChunks_mul 20 (by decide) _ _ hlen').symm

/-- `surrogate` is the specification's surrogate. -/
theorem surrogate {π : Oracle} (hπ : π.IsKeccak) (h : Shake3) : Surrogate π := by
  intro P S level
  have h' := secrets_spec hπ h
  apply exists_of_spec
  unfold xmss.keygen.surrogate
  step*
  have hs : s.val.length = 1 := by rw [s_post]; rfl
  rw [hs] at s1_post s1_post1
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp s1_post
  have hx' : x = d := by
    rw [x_post]
    simp [to_slice_mut_back_post, Array.from_slice_val, hd]
  rw [Spec.surrogate, run_map, ← adrs_cast, ← i_post, ← adrs_surrogate_val, hx',
    show Spec.adrs xmss.primitives.ADRS_SURROGATE.val 0 i.val 1 = bytes a1.val from a1_post.symm,
    ← s1_post1, hd]
  rfl

private theorem seed_tag_val :
    xmss.SEED_TAG.val = [108#u8, 101#u8, 97#u8, 110#u8, 88#u8, 77#u8, 83#u8, 83#u8] := by
  rw [xmss.SEED_TAG]; rfl

private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have hloop : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r h ih =>
      rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hi : i < bs.data.toList.length := by
        rw [_root_.Array.length_toList]; exact h
      have hget : bs.get! i = bs.data.toList[i] := by
        rw [ByteArray.get!, getElem!_pos bs.data i h]
        rfl
      rw [hget, List.cons_getElem_drop_succ]
    | case2 i r h =>
      have hi : bs.data.toList.length ≤ i := by
        rw [_root_.Array.length_toList]; exact Nat.le_of_not_lt h
      rw [List.drop_of_length_le hi, List.append_nil]
  simpa [ByteArray.toList] using hloop 0 []

private theorem tag_eq : Spec.TAG = bytes xmss.SEED_TAG.val := by
  have hstr : ("leanXMSS" : String) =
      String.ofList ['l', 'e', 'a', 'n', 'X', 'M', 'S', 'S'] := by decide
  rw [Spec.TAG, hstr, String.toUTF8_eq_toByteArray, String.toByteArray_ofList,
    byteArray_toList_eq, seed_tag_val]
  simp only [List.utf8Encode, List.toList_data_toByteArray]
  decide

private theorem split_cases {s : Slice Std.U8} {o : Option (Array Std.U8 20#usize × Slice Std.U8)}
    {a : Array Std.U8 20#usize} {rest : Slice Std.U8} (hs : 20 ≤ s.val.length)
    (h : if 20 ≤ s.val.length then
        ∃ a rest, o = some (a, rest) ∧ a.val = s.val.take 20 ∧ rest.val = s.val.drop 20
      else o = none) (ho : o = some (a, rest)) :
    a.val = s.val.take 20 ∧ rest.val = s.val.drop 20 := by
  rw [ite_eq_left hs] at h
  obtain ⟨a', rest', h, ha, hrest⟩ := h
  obtain ⟨rfl, rfl⟩ : a = a' ∧ rest = rest' := by simpa using ho.symm.trans h
  exact ⟨ha, hrest⟩

/-- `key_values` is the specification's derivation of a key's values. -/
theorem keyValues {π : Oracle} (hπ : π.IsKeccak) (h : Shake3) : KeyValues π := by
  intro S leaves
  have h' := spec_of_shake3 h
  suffices xmss.keygen.key_values S leaves ⦃ P prf =>
      bytes P.val ++ bytes prf.val = run π (Spec.shake256
        (Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 leaves.start.val ++
          Spec.be 4 leaves.«end».val ++ Spec.adrs Spec.KEYS ++ bytes S.val) (Spec.N + 32)) ⦄ by
    obtain ⟨⟨P, prf⟩, hr, hr'⟩ := exists_of_spec this
    exact ⟨P, prf, hr, hr'⟩
  have htag : xmss.SEED_TAG.len.val = 8 := by rw [Slice.len_val, Slice.length, seed_tag_val]; rfl
  unfold xmss.keygen.key_values
  step*
  · have h12 : s12.val.length = 52 := by rw [s12_post, s11_post]; rfl
    have h13 : s13.val = s12.val := by
      rw [s13_post, Array.val_to_slice, to_slice_mut_back_post, Array.from_slice_val _ _ h12]
    have h20 : 20 ≤ s13.val.length := by rw [h13, h12]; decide
    rw [ite_eq_left h20] at o_post
    obtain ⟨a', rest, rfl, -⟩ := o_post
    rfl
  · rename_i ho _
    have h12 : s12.val.length = 52 := by rw [s12_post, s11_post]; rfl
    have h13 : s13.val = s12.val := by
      rw [s13_post, Array.val_to_slice, to_slice_mut_back_post, Array.from_slice_val _ _ h12]
    have hsplit := split_cases (by rw [h13, h12]; decide) ho o_post
    cases r with
    | Ok v => exact ⟨v, rfl⟩
    | Err e =>
      refine absurd ?_ r_post
      change sk_prf.val.length = 32
      rw [hsplit.2, List.length_drop, h13, h12]
  · have h12 : s12.val.length = 52 := by rw [s12_post, s11_post]; rfl
    have h13 : s13.val = s12.val := by
      rw [s13_post, Array.val_to_slice, to_slice_mut_back_post, Array.from_slice_val _ _ h12]
    rename_i ho _ _ hr
    have hsplit := split_cases (by rw [h13, h12]; decide) ho o_post
    subst r_post
    have hprefix : bytes s8.val = Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 leaves.start.val ++
        Spec.be 4 leaves.«end».val := by
      obtain ⟨k0, k1, k2, k3, hk, hk'⟩ := toBEBytes_cases leaves.start
      obtain ⟨m0, m1, m2, m3, hm, hm'⟩ := toBEBytes_cases leaves.«end»
      rw [hk', hm', tag_eq, s8_post, Array.val_to_slice, s5_post2, s2_post2, s_post2, s1_post,
        s7_post, s6_post, s4_post, s3_post, Array.val_to_slice, Array.val_to_slice, a_post,
        a1_post, i1_post, i2_post, hk, hm, seed_tag_val]
      rfl
    have h11 : s11.val.length = 52 := by rw [← s12_post, h12]
    rw [← bytes_append, hr.1, hsplit.1, hsplit.2, List.take_append_drop, h13, s12_post1, hprefix,
      s9_post, s10_post, Array.val_to_slice, Array.val_to_slice, a2_post, adrs_keys_val, h11,
      run_shake256 hπ]
    rfl

end EthXmssKeygen
