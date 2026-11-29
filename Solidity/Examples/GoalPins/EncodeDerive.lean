import Solidity.Tools.GoalPins.EncodeDerive

namespace Solidity.Examples.GoalPins.EncodeDerive

open Lean Solidity.Goals

/-- Every successful goal-pin recomputation has a digest: its derived tree encodes. -/
theorem recompute_digest (env : Environment) (fuel : Nat) (name : Lean.Name)
    (tree : GoalPinSpecV2.Tree) (h : Solidity.GoalPins.recompute env fuel name = .ok tree) :
    ∃ bytes, Solidity.GoalPins.digest env fuel name = .ok bytes := by
  have graph := (Solidity.GoalPins.recompute_exact env fuel name (.ok tree)).1 h
  obtain ⟨encoded, he⟩ := Solidity.GoalPins.Encode.success_encodes env fuel name tree graph
  exact ⟨Solidity.Hashes.sha256 encoded, by
    simp [Solidity.GoalPins.digest, h, he, bind, Except.bind, Pure.pure, Except.pure]⟩

end Solidity.Examples.GoalPins.EncodeDerive
