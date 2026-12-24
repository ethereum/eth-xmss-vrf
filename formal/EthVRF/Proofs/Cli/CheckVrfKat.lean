import EthVRF.Spec.LeanVrf
import EthXmss.Proofs.Fast.Keccak
import EthXmss.Proofs.Fast.Copy

-- Compile `EthVRF.Spec` (and `EthXmss.Spec.Keccak`) with the unrolled fast Keccak-f[1600].
fast_copy_modules EthXmss.Spec EthVRF.Spec

/-!
# End-to-end KAT check of `LeanVrf` (`publicKeyBytes`, `proveBytes`, `verifyBytes`)

Cross-checks the Lean 4 specification in `EthVRF.Spec.LeanVrf` against the shared test vectors
in `tests/lean_vrf/known_answer.hex` (4 valid cases: checks keygen root, proof bytes, and verify)
and `tests/lean_vrf/known_answer_rejects.hex` (11 reject cases, including `slot + 2^32` and
`u64::MAX`).
-/

namespace CheckVrfKat

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

partial def hexBytes (s : String) : Option (List UInt8) :=
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        return UInt8.ofNat (16 * hi + lo) :: (← go rest)
    | [_] => none
  go s.toList

def expectedValidVectors : Nat := 4
def expectedRejectVectors : Nat := 11

end CheckVrfKat

open CheckVrfKat in
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := match args with
    | [dir] => dir
    | _ => "../tests/lean_vrf"
  let knownAnswerFile := dir / "known_answer.hex"
  let rejectsFile := dir / "known_answer_rejects.hex"
  for file in [knownAnswerFile, rejectsFile] do
    unless ← file.pathExists do
      IO.eprintln s!"missing {file}"
      return 2
  let mut validPassed : Nat := 0
  let mut invalidPassed : Nat := 0
  let mut mismatches : Nat := 0
  let kaLines := (← IO.FS.readFile knownAnswerFile).splitOn "\n" |>.filter (· ≠ "")
  if kaLines.length != expectedValidVectors then
    IO.eprintln s!"expected {expectedValidVectors} lines in {knownAnswerFile}, got {kaLines.length}"
    return 2
  for line in kaLines do
    let some (name, seed, first, last, slot, pk, proof) := (match line.splitOn " " with
      | [name, seedHex, firstStr, lastStr, slotStr, pkHex, proofHex] => do
          return (name, ← hexBytes seedHex, ← firstStr.toNat?, ← lastStr.toNat?,
            ← slotStr.toNat?, ← hexBytes pkHex, ← hexBytes proofHex)
      | _ => none)
      | do IO.eprintln s!"malformed line in {knownAnswerFile}: {line.take 40}"; return 2
    let gotPk := LeanVrf.publicKeyBytes seed first last
    let gotProof := LeanVrf.proveBytes seed first last slot
    let gotVerify := LeanVrf.verifyBytes pk (UInt64.ofNat slot) proof
    let ok := gotPk == pk && gotProof == proof && gotVerify == true
    IO.println s!"{name}: pk_eq={gotPk == pk} proof_eq={gotProof == proof} verify={gotVerify} ({if ok then "ok" else "MISMATCH"})"
    if ok then validPassed := validPassed + 1 else mismatches := mismatches + 1
  let rejectLines := (← IO.FS.readFile rejectsFile).splitOn "\n" |>.filter (· ≠ "")
  if rejectLines.length != expectedRejectVectors then
    IO.eprintln s!"expected {expectedRejectVectors} lines in {rejectsFile}, got {rejectLines.length}"
    return 2
  for line in rejectLines do
    let some (name, pk, slotNat, proof) := (match line.splitOn " " with
      | [name, pkHex, slotStr, proofHex] => do
          return (name, ← hexBytes pkHex, ← slotStr.toNat?, ← hexBytes proofHex)
      | _ => none)
      | do IO.eprintln s!"malformed line in {rejectsFile}: {line.take 40}"; return 2
    let gotVerify := LeanVrf.verifyBytes pk (UInt64.ofNat slotNat) proof
    let ok := gotVerify == false
    IO.println s!"{name}: verify={gotVerify} expected=false ({if ok then "ok" else "MISMATCH"})"
    if ok then invalidPassed := invalidPassed + 1 else mismatches := mismatches + 1
  let checked := validPassed + invalidPassed + mismatches
  IO.println s!"summary: {checked} leanVRF vectors checked ({validPassed} valid, {invalidPassed} invalid), {mismatches} mismatches"
  if validPassed != expectedValidVectors || invalidPassed != expectedRejectVectors || mismatches != 0 then
    return 1
  return 0
