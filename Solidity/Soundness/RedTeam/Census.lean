import Lean.Data.Name

/-! Validate the classification of an ordered corpus of red-team modules. -/

namespace Solidity.Soundness.RedTeam

/-- The first classification error, with the module that triggered it. -/
inductive CensusError where
  | unclassified (moduleName : Lean.Name)
  | extraneous (moduleName : Lean.Name)
  | duplicate (moduleName : Lean.Name)
  | partialOutsideCovered (moduleName : Lean.Name)
  deriving DecidableEq, Repr

/-- Counts returned after validating all classifications. -/
structure CensusCounts where
  covered : Nat
  uncovered : Nat
  modules : Nat
  deriving DecidableEq, Repr

/-- Check discovered modules first, then covered and uncovered entries in listing order,
then partial evidence. Each listed entry is checked for corpus membership before duplication. -/
def checkCensus (corpus : Array Lean.Name) (covered uncovered partialEvidence : List Lean.Name) :
    Except CensusError CensusCounts := do
  let listed := covered ++ uncovered
  for m in corpus do
    unless listed.contains m do throw (.unclassified m)
  for m in listed do
    unless corpus.contains m do throw (.extraneous m)
    unless (listed.filter (· == m)).length == 1 do throw (.duplicate m)
  for m in partialEvidence do
    unless covered.contains m do throw (.partialOutsideCovered m)
  return ⟨covered.length, uncovered.length, corpus.size⟩

example : checkCensus #[`A, `B, `C] [`A, `C] [`B] [`C] = .ok ⟨2, 1, 3⟩ := rfl

example :
    checkCensus #[`B, `C, `A] [`A, `A] [`D] [`D] = .error (.unclassified `B) := rfl

example : checkCensus #[`A] [`B, `B, `A, `A] [] [`C] = .error (.extraneous `B) := rfl

example : checkCensus #[`A] [`A] [`B, `A] [`B] = .error (.duplicate `A) := rfl

example : checkCensus #[`A, `B] [`A] [`B] [`A, `B, `C] =
    .error (.partialOutsideCovered `B) := rfl

end Solidity.Soundness.RedTeam
