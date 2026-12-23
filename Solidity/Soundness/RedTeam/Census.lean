import Lean.Data.Name

namespace Solidity.Soundness.RedTeam

def checkCensus (corpus : Array Lean.Name) (covered uncovered partialEvidence : List Lean.Name) :
    Except (String × Lean.Name) (Nat × Nat × Nat) := do
  let listed := covered ++ uncovered
  for m in corpus do
    unless listed.contains m do throw ("corpus module not classified", m)
  for m in listed do
    unless corpus.contains m do throw ("classified module not in the corpus", m)
    unless (listed.filter (· == m)).length == 1 do throw ("classified twice", m)
  for m in partialEvidence do
    unless covered.contains m do throw ("partial evidence for an uncovered module", m)
  return (covered.length, uncovered.length, corpus.size)

example : checkCensus #[`A, `B, `C] [`A, `C] [`B] [`C] = .ok (2, 1, 3) := rfl

example : checkCensus #[`B, `C, `A] [`A, `A] [`D] [`D] =
    .error ("corpus module not classified", `B) := rfl

example : checkCensus #[`A] [`B, `B, `A, `A] [] [`C] =
    .error ("classified module not in the corpus", `B) := rfl

example : checkCensus #[`A] [`A] [`B, `A] [`B] = .error ("classified twice", `A) := rfl

example : checkCensus #[`A, `B] [`A] [`B] [`A, `B, `C] =
    .error ("partial evidence for an uncovered module", `B) := rfl

end Solidity.Soundness.RedTeam
