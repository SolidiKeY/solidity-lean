import Solidity.Tools.Goal

/-! The plan goal `specStrengthChecked` (`ag2-spec-strength`), one module per goal.

`scripts/spec-strength/` mutates each fixture function under
`scripts/spec-strength/fixtures/` and reruns certified verification: a mutant
whose obligations all still prove survives, so the spec is weak; a function whose
`requires` the precondition audit finds impossible is vacuous. `recorded` is the
expected verdict of each fixture function (`fixtures/expected.json`: the fixtures
were written to be strong, weak or vacuous, and each survivor's diff was reviewed
by hand; its survivor ids are the tool's); `reported` is the tool's report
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
  ⟨"Accounts.sol", "Accounts.bump", .strong⟩,
  ⟨"Accounts.sol", "Accounts.credit", .strong⟩,
  ⟨"Accounts.sol", "Accounts.unpause", .vacuous⟩,
  ⟨"Ledger.sol", "Ledger.deposit", .strong⟩,
  ⟨"Ledger.sol", "Ledger.withdraw", .weak ["Ledger.withdraw/drop-require-1", "Ledger.withdraw/comparison-off-by-one-1", "Ledger.withdraw/swap-operands-1", "Ledger.withdraw/unchecked-2", "Ledger.withdraw/delete-statement-3", "Ledger.withdraw/early-return-2", "Ledger.withdraw/compound-to-assign-2"]⟩,
  ⟨"Ledger.sol", "Ledger.burn", .vacuous⟩,
  ⟨"Registry.sol", "Registry.isAdult", .strong⟩,
  ⟨"Registry.sol", "Registry.snapshot", .strong⟩,
  ⟨"Registry.sol", "Registry.mint", .weak ["Registry.mint/unchecked-1", "Registry.mint/comparison-off-by-one-1", "Registry.mint/bound-off-by-one-2", "Registry.mint/unchecked-2", "Registry.mint/delete-statement-2", "Registry.mint/early-return-1", "Registry.mint/compound-to-assign-1"]⟩,
  ⟨"Registry.sol", "Registry.cut", .weak ["Registry.cut/drop-if-guard-1", "Registry.cut/delete-statement-1", "Registry.cut/comparison-off-by-one-1", "Registry.cut/swap-operands-1", "Registry.cut/delete-statement-2", "Registry.cut/unchecked-1", "Registry.cut/delete-statement-3", "Registry.cut/early-return-1", "Registry.cut/swap-operands-2", "Registry.cut/default-return-1"]⟩]

/-- The verdict the tool reported for each fixture function (`fixtures/report.json`). -/
def reported : List Row := [
  ⟨"Accounts.sol", "Accounts.bump", .strong⟩,
  ⟨"Accounts.sol", "Accounts.credit", .strong⟩,
  ⟨"Accounts.sol", "Accounts.unpause", .vacuous⟩,
  ⟨"Ledger.sol", "Ledger.deposit", .strong⟩,
  ⟨"Ledger.sol", "Ledger.withdraw", .weak ["Ledger.withdraw/drop-require-1", "Ledger.withdraw/comparison-off-by-one-1", "Ledger.withdraw/swap-operands-1", "Ledger.withdraw/unchecked-2", "Ledger.withdraw/delete-statement-3", "Ledger.withdraw/early-return-2", "Ledger.withdraw/compound-to-assign-2"]⟩,
  ⟨"Ledger.sol", "Ledger.burn", .vacuous⟩,
  ⟨"Registry.sol", "Registry.isAdult", .strong⟩,
  ⟨"Registry.sol", "Registry.snapshot", .strong⟩,
  ⟨"Registry.sol", "Registry.mint", .weak ["Registry.mint/unchecked-1", "Registry.mint/comparison-off-by-one-1", "Registry.mint/bound-off-by-one-2", "Registry.mint/unchecked-2", "Registry.mint/delete-statement-2", "Registry.mint/early-return-1", "Registry.mint/compound-to-assign-1"]⟩,
  ⟨"Registry.sol", "Registry.cut", .weak ["Registry.cut/drop-if-guard-1", "Registry.cut/delete-statement-1", "Registry.cut/comparison-off-by-one-1", "Registry.cut/swap-operands-1", "Registry.cut/delete-statement-2", "Registry.cut/unchecked-1", "Registry.cut/delete-statement-3", "Registry.cut/early-return-1", "Registry.cut/swap-operands-2", "Registry.cut/default-return-1"]⟩]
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
