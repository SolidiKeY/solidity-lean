import Solidity.Tools.Goal

/-! The plan goal `specStrengthChecked` (`ag2-spec-strength`), one module per goal.

`scripts/spec-strength/` mutates each fixture function under
`scripts/spec-strength/fixtures/` and reruns certified verification: a mutant
whose obligations all still prove survives, so the spec is weak; a function whose
`requires` the precondition audit finds impossible is vacuous. `recorded` is the
hand-assigned verdict of each fixture function; `reported` is the tool's report
(`fixtures/report.json`), written here by `spec-strength.mjs --emit-lean` and
compared with a fresh run by `spec-strength.test.mjs`. This statement checks the
committed tables only; it does not run the tool. -/

namespace Solidity.Goals.SpecStrength

/-- A spec verdict; a weak verdict names its surviving mutants. -/
inductive Verdict where
  | strong
  | weak (survivors : List String)
  | vacuous
  deriving DecidableEq, Repr

def Verdict.isStrong : Verdict → Bool
  | .strong => true | _ => false

def Verdict.isWeak : Verdict → Bool
  | .weak (_ :: _) => true | _ => false

def Verdict.isVacuous : Verdict → Bool
  | .vacuous => true | _ => false

structure Row where
  fixture : String
  function : String
  verdict : Verdict
  deriving DecidableEq, Repr

-- BEGIN GENERATED spec-strength.mjs --emit-lean
/-- The verdict recorded for each fixture function (`fixtures/expected.json`). -/
def recorded : List Row := [
  ⟨"Ledger.sol", "Ledger.deposit", .strong⟩,
  ⟨"Ledger.sol", "Ledger.withdraw", .weak ["Ledger.withdraw/delete-statement-2"]⟩,
  ⟨"Ledger.sol", "Ledger.burn", .vacuous⟩]

/-- The verdict the tool reported for each fixture function (`fixtures/report.json`). -/
def reported : List Row := [
  ⟨"Ledger.sol", "Ledger.deposit", .strong⟩,
  ⟨"Ledger.sol", "Ledger.withdraw", .weak ["Ledger.withdraw/delete-statement-2"]⟩,
  ⟨"Ledger.sol", "Ledger.burn", .vacuous⟩]
-- END GENERATED

/-- Every recorded row is the reported row, in order, and the table exercises all
three verdicts (a weak row with at least one survivor). -/
def checked (recorded reported : List Row) : Bool :=
  recorded == reported &&
  recorded.any (·.verdict.isStrong) &&
  recorded.any (·.verdict.isWeak) &&
  recorded.any (·.verdict.isVacuous)

end Solidity.Goals.SpecStrength

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.SpecStrength.checked "ag2-spec-strength"]
def specStrengthChecked : Prop :=
  SpecStrength.checked SpecStrength.recorded SpecStrength.reported = true

end Solidity.Goals
