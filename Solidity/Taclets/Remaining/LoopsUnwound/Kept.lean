import Solidity.Taclets.Remaining.LoopsDoWhileJumps
import Solidity.Taclets.Remaining.LoopsUnwound.Turns

/-!
# One turn of a `do … while`, the invariant kept as written: a false leaf

For the three loops whose invariant goes on past the first turn, "body preserves invariant"
fails at a head with `first = true`, which `{anon(…)}` allows though no run reaches it.
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity LoopsDoWhileJumps

/-- A `uint` of a loop head. -/
private def word (n : Int) : Semantics.CallValue := .uint (PrimTy.ofIntD .uint n)

/-- Leaf `k` of the walk of `⊢ φ`, counted from 0, is not valid. -/
def FalseLeaf (k : Nat) (φ : Fml Solkey.Taclets.Loops []) : Prop :=
  ∃ ψ, (leaves φ)[k]? = some ψ ∧ ¬ Fml.Valid ψ

/-- `i++` from `i = 10` gives `i = 11`, against `1 <= i && i <= 10`; `++x` from `x = n = 3`
gives `x = 4`, against `x <= n`; `i++` from `i = n = 3`, `s = 2` gives `i = 4`, against `i <= n`. -/
theorem kept_residual :
    FalseLeaf 1 (turnKept% Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem) ∧
    FalseLeaf 1 (turnKept% Solkey.Taclets.Loops.invariantDoWhileCounter.problem) ∧
    FalseLeaf 6
      (turnKept% Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem) :=
  ⟨⟨_, rfl, not_valid_of_fails three [(1, .bool true), (2, word 10)] σ0 (by decide +kernel)⟩,
    ⟨_, rfl, not_valid_of_fails three [(1, .bool true), (2, word 3)] σ0 (by decide +kernel)⟩,
    ⟨_, rfl, not_valid_of_fails three [(1, .bool true), (2, word 2), (3, word 3)] σ0
      (by decide +kernel)⟩⟩

end Solidity.Taclets.Remaining.LoopsUnwound
