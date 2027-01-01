module
public import Aeneas
public import EthXmssKeygen.Code.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/-!
# Models of the standard library functions that Aeneas's library lacks

Each definition below is trusted to describe the Rust function that its attribute names.
Where Rust panics, the model returns a failure.
-/

/-- The elements `i * N` to `i * N + N - 1` of a list that holds them. -/
def model.chunk {T : Type _} (N : Std.Usize) (l : List T) (i : Nat)
    (h : i * N.val + N.val ≤ l.length) : Array T N :=
  Array.make N ((l.drop (i * N.val)).take N.val)
    (by simp only [List.length_take, List.length_drop]; omega)

/-- Appends the elements that an iterator still yields, one `next` at a time. -/
def model.extendLoop {T I : Type _} (next : I → Result (Option T × I)) (v : alloc.vec.Vec T)
    (it : I) : Result (alloc.vec.Vec T) := do
  let (o, it') ← next it
  match o with
  | none => ok v
  | some x =>
    let v' ← alloc.vec.Vec.push v x
    model.extendLoop next v' it'
partial_fixpoint

open eth_xmss_vrf

/-- [core::array::{impl core::borrow::Borrow<[T]> for [T; N]}::borrow]:
    Source: '/rustc/library/core/src/array/mod.rs', lines 224:4-224:28
    Name pattern: [core::array::{core::borrow::Borrow<[@T; @N], [@T]>}::borrow]
    Visibility: public -/
@[rust_fun "core::array::{core::borrow::Borrow<[@T; @N], [@T]>}::borrow"]
def Array.Insts.CoreBorrowBorrowSlice.borrow
  {T : Type _} {N : Std.Usize} : Array T N → Result (Slice T) :=
  fun a => ok a.to_slice

/-- [core::num::{u64}::trailing_zeros]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 254:8-254:48; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1331:4-1355:5
    Name pattern: [core::num::{u64}::trailing_zeros]
    Visibility: public -/
@[rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros : Std.U64 → Result Std.U32 :=
  fun x =>
  ok ⟨BitVec.ofNat _ ((List.range 64).findIdx fun i => x.bv.getLsbD i)⟩

/-- [core::ops::range::{core::ops::range::RangeInclusive<Idx>}::start]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 424:4-424:37
    Name pattern: [core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::start]
    Visibility: public -/
@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::start"]
def core.ops.range.RangeInclusive.start
  {Idx : Type _} : core.ops.range.RangeInclusive Idx → Result Idx :=
  fun r => ok r.start

/-- [core::ops::range::{core::ops::range::RangeInclusive<Idx>}::end]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 449:4-449:35
    Name pattern: [core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::end]
    Visibility: public -/
@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::end"]
def core.ops.range.RangeInclusive.end
  {Idx : Type _} : core.ops.range.RangeInclusive Idx → Result Idx :=
  fun r => ok r.«end»

/-- [core::option::{core::option::Option<T>}::filter]:
    Source: '/rustc/library/core/src/option.rs', lines 1576:4-1579:28
    Name pattern: [core::option::{core::option::Option<@T>}::filter]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter
  {T : Type _} {P : Type _} (opsfunctionFnOncePTupleSharedTBoolInst :
  core.ops.function.FnOnce P T Bool) :
  Option T → P → Result (Option T) :=
  fun o p =>
  match o with
  | none => ok none
  | some x => do
    let b ← opsfunctionFnOncePTupleSharedTBoolInst.call_once p x
    ok (if b then some x else none)

/-- [core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch]:
    Source: '/rustc/library/core/src/option.rs', lines 2875:4-2875:64
    Name pattern: [core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch]
    Visibility: public -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} :
  Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  fun o =>
  match o with
  | none => ok (.Break none)
  | some x => ok (.Continue x)

/-- [core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual]:
    Source: '/rustc/library/core/src/option.rs', lines 2889:4-2889:49
    Name pattern: [core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual]
    Visibility: public -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) : Option Never → Result (Option T) :=
  fun _ => ok none

/-- [core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a mut T, core::slice::iter::IterMut<'a, T>> for &'a mut [T]}::into_iter]:
    Source: '/rustc/library/core/src/slice/iter.rs', lines 33:4-33:40
    Name pattern: [core::slice::iter::{core::iter::traits::collect::IntoIterator<&'a mut [@T], &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::collect::IntoIterator<&'a mut [@T], &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter"]
def MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  {T : Type _} :
  Slice T → Result ((core.slice.iter.IterMut T) × (core.slice.iter.IterMut T
    → Slice T)) :=
  fun s => ok ({ slice := s }, fun it => it.slice)

/-- [core::slice::{[T]}::last]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 303:4-303:42
    Name pattern: [core::slice::{[@T]}::last]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::last"]
def core.slice.Slice.last {T : Type _} : Slice T → Result (Option T) :=
  fun s => ok s.val.getLast?

/-- [core::slice::{[T]}::split_first_chunk]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 409:4-409:84
    Name pattern: [core::slice::{[@T]}::split_first_chunk]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::split_first_chunk"]
def core.slice.Slice.split_first_chunk
  {T : Type _} (N : Std.Usize) :
  Slice T → Result (Option ((Array T N) × (Slice T))) :=
  fun s =>
  if h : N.val ≤ s.val.length then
    ok (some (Array.make N (s.val.take N.val) (by simp only [List.length_take]; omega), s.drop N))
  else ok none

/-- [core::slice::{[T]}::as_chunks]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 1419:4-1419:96
    Name pattern: [core::slice::{[@T]}::as_chunks]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks
  {T : Type _} (N : Std.Usize) :
  Slice T → Result ((Slice (Array T N)) × (Slice T)) :=
  fun s =>
  if N.val = 0 then fail .panic
  else
    ok (Slice.from (List.ofFn fun i : Fin (s.val.length / N.val) => model.chunk N s.val i.val (by
          have := Nat.mul_le_mul_right N.val (Nat.succ_le_of_lt i.isLt)
          have := Nat.div_mul_le_self s.val.length N.val
          rw [Nat.succ_mul] at *; omega)) (by
        rw [List.length_ofFn]; exact (Nat.div_le_self _ _).trans s.property),
      Slice.from (s.val.drop (s.val.length / N.val * N.val)) (by
        rw [List.length_drop]; exact (Nat.sub_le _ _).trans s.property))

/-- [core::slice::{[[T; N]]}::as_flattened]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 5508:4-5508:44
    Name pattern: [core::slice::{[[@T; @N]]}::as_flattened]
    Visibility: public -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened
  {T : Type _} {N : Std.Usize} : Slice (Array T N) → Result (Slice T) :=
  fun s =>
  if h : (s.val.flatMap (·.val)).length ≤ Usize.max then ok (Slice.from (s.val.flatMap (·.val)) h)
  else fail .panic

/-- [core::slice::{[[T; N]]}::as_flattened_mut]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 5550:4-5550:56
    Name pattern: [core::slice::{[[@T; @N]]}::as_flattened_mut]
    Visibility: public -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened_mut"]
def core.slice.SliceArray.as_flattened_mut
  {T : Type _} {N : Std.Usize} :
  Slice (Array T N) → Result ((Slice T) × (Slice T → Slice (Array T N))) :=
  fun s =>
  if h : (s.val.flatMap (·.val)).length ≤ Usize.max then
    ok (Slice.from (s.val.flatMap (·.val)) h, fun t =>
      if ht : t.val.length = s.val.length * N.val then
        Slice.from (List.ofFn fun i : Fin s.val.length => model.chunk N t.val i.val (by
            have := Nat.mul_le_mul_right N.val (Nat.succ_le_of_lt i.isLt)
            rw [Nat.succ_mul] at this; omega)) (by
          rw [List.length_ofFn]; exact s.property)
      else s)
  else fail .panic

/-- [alloc::slice::{[T]}::concat]:
    Source: '/rustc/library/alloc/src/slice.rs', lines 596:4-598:27
    Name pattern: [alloc::slice::{[@T]}::concat]
    Visibility: public -/
@[rust_fun "alloc::slice::{[@T]}::concat"]
def alloc.slice.Slice.concat
  {T : Type _} {Item : Type _} {Clause0_Output : Type _}
  (ConcatSliceItemClause0_OutputInst : alloc.slice.Concat (Slice T) Item
  Clause0_Output) :
  Slice T → Result Clause0_Output :=
  fun s => ConcatSliceItemClause0_OutputInst.concat s

/-- [alloc::slice::{impl alloc::slice::Concat<T, alloc::vec::Vec<T>> for [V]}::concat]:
    Source: '/rustc/library/alloc/src/slice.rs', lines 744:4-744:37
    Name pattern: [alloc::slice::{alloc::slice::Concat<[@V], @T, alloc::vec::Vec<@T>>}::concat]
    Visibility: public -/
@[rust_fun
  "alloc::slice::{alloc::slice::Concat<[@V], @T, alloc::vec::Vec<@T>>}::concat"]
def Slice.Insts.AllocSliceConcatTVec.concat
  {T : Type _} {V : Type _} (corecloneCloneInst : core.clone.Clone T)
  (coreborrowBorrowVSliceInst : core.borrow.Borrow V (Slice T)) :
  Slice V → Result (alloc.vec.Vec T) :=
  fun s =>
  s.val.foldlM (fun (acc : alloc.vec.Vec T) v => do
    let b ← coreborrowBorrowVSliceInst.borrow v
    alloc.vec.Vec.extend_from_slice corecloneCloneInst acc b) (alloc.vec.Vec.new T)

/-- [alloc::vec::{impl core::iter::traits::collect::Extend<&'a T> for alloc::vec::Vec<T>}::extend]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4542:4-4542:64
    Name pattern: [alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, &'a @T>}::extend]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, &'a @T>}::extend"]
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
  {T : Type _} (A : Type _) {I : Type _} {Clause1_IntoIter : Type _}
  (coremarkerCopyInst : core.marker.Copy T)
  (coreitertraitscollectIntoIteratorISharedATClause1_IntoIterInst :
  core.iter.traits.collect.IntoIterator I T Clause1_IntoIter) :
  alloc.vec.Vec T → I → Result (alloc.vec.Vec T) :=
  fun v i => do
  let it ← coreitertraitscollectIntoIteratorISharedATClause1_IntoIterInst.into_iter i
  model.extendLoop coreitertraitscollectIntoIteratorISharedATClause1_IntoIterInst.iteratorInst.next v it
