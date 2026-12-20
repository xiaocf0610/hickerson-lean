import Hickerson.Planes
import Lean.Data.Json

/-! Optional correspondence audit. This file is not imported by the proof.
It compares the *types in the checked environment* against the original
submission data. Run from formal/ (the working directory of check34.py). -/
namespace Hickerson.Planes.Audit
open Lean

example : BandCover 2 97528 (2^18-1) 16
    [[(2,9),(3,4),(5,2)],[(2,14),(3,3)],[(3,8),(2,9)]] := planes_0

set_option exponentiation.threshold 40000 in
example : BandCover 19 (2^31818) (10^10000) 45052 [] := planes_2548

private def number (n : ℕ) := mkRawNatLit n

private def power (base k : ℕ) : Expr :=
  mkApp2 (mkConst ``Nat.pow) (number base) (number k)

private def checkJobs (x : Expr) (jobs : List (List (ℕ × ℕ))) : Bool := Id.run do
  let mut rest := x
  for job in jobs do
    if !rest.isAppOfArity ``List.cons 3 then return false
    let mut entries := rest.getAppArgs[1]!
    for (p,e) in job do
      if !entries.isAppOfArity ``List.cons 3 then return false
      let pe := entries.getAppArgs[1]!
      if !pe.isAppOfArity ``Prod.mk 4 || pe.getAppArgs[2]! != number p ||
          pe.getAppArgs[3]! != number e then return false
      entries := entries.appArg!
    if !entries.isAppOfArity ``List.nil 1 then return false
    rest := rest.appArg!
  return rest.isAppOfArity ``List.nil 1

set_option exponentiation.threshold 10000 in
set_option maxHeartbeats 0 in
run_cmd do
  let raw ← IO.FS.readFile "../output/submission/verification/bands.jsonl"
  -- Recompute the exact cap independently of the generator.  M+1 must be
  -- prime and beyond the cap. Its preceding prime must still be within it.
  let mut fact := 1
  let mut floors := #[0]
  let mut previous := #[0]
  for u in [1:45054] do
    fact := fact*u
    floors := floors.push fact.log2
    previous := previous.push (if u ≥ 2 && trial u (Nat.sqrt u - 1) then u else previous.back!)
  let mut lo := number 97528
  let mut i := 0
  let mut total := 0
  let mut length := 2
  for line in raw.splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let .ok (.arr #[dj,kj,js]) := Json.parse line | throwError "bad JSON record {i}"
    let .ok d := dj.getNat? | throwError "bad length for {i}"
    let .ok k := kj.getNat? | throwError "bad endpoint code for {i}"
    let .ok jobs := fromJson? (α := List (List (ℕ × ℕ))) js | throwError "bad jobs for {i}"
    let hi := if k == 0 then power 10 10000 else
      mkApp2 (mkConst ``Nat.sub) (power 2 k) (number 1)
    let name := `Hickerson ++ s!"planes_{i}".toName
    let .thmInfo thm ← getConstInfo name | throwError "missing theorem {name}"
    let args := thm.type.getAppArgs
    unless thm.type.isAppOfArity ``BandCover 5 && length == d &&
        args[0]! == number d && args[1]! == lo && args[2]! == hi &&
        checkJobs args[4]! jobs do
      throwError "mismatched statement for {name}"
    let some M := args[3]!.rawNatLit? | throwError "nonliteral cap for {name}"
    let h := if k == 0 then Nat.log2 (10^10000) + 1 else k
    unless M < 45053 && previous[M+1]! == M+1 && floors[M+1]! > h*d &&
        floors[previous[M]!]! ≤ h*d do
      throwError "cap mismatch for {name}"
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    if k == 0 then length := length+1
    lo := if k == 0 then number 97528 else power 2 k
    total := total+jobs.length
    i := i+1
  unless i == 2549 && length == 20 && total == 17819 do
    throwError "unexpected counts"
  logInfo m!"Matched {i} checked BandCover theorems and {total} jobs. Axiom audit passed."

#print axioms Hickerson.planes_0
#print axioms Hickerson.planes_631
#print axioms Hickerson.planes_2548

end Hickerson.Planes.Audit
