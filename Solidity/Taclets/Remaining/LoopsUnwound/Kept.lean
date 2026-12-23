import Solidity.Taclets.Remaining.LoopsDoWhileJumps
import Solidity.Taclets.Remaining.LoopsUnwound.Turns

/-!
# One turn of a `do … while`, the invariant kept as written: a false leaf

For the three loops whose invariant goes on past the first turn, "body preserves invariant"
fails at a head with `first = true`, which `{anon(…)}` allows though no run reaches it.  Each
theorem names the leaf of the walk, numbered from 0, and the head where it fails.
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity LoopsDoWhileJumps

/-- A `uint` of a loop head. -/
private def word (n : Int) : Semantics.CallValue := .uint (PrimTy.ofIntD .uint n)

/-- `i++` from `i = 10` gives `i = 11`, against `1 <= i && i <= 10`. -/
theorem exitsAtBoundKept_residual :
    ∃ ψ, (leaves (turnKept% Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem))[1]? =
      some ψ ∧ ¬ Fml.Valid ψ :=
  ⟨_, rfl, not_valid_of_fails three [(1, .bool true), (2, word 10)] σ0 (by decide +kernel)⟩

/-- `++x` from `x = n = 3` gives `x = 4`, against `x <= n`. -/
theorem counterKept_residual :
    ∃ ψ, (leaves (turnKept% Solkey.Taclets.Loops.invariantDoWhileCounter.problem))[1]? =
      some ψ ∧ ¬ Fml.Valid ψ :=
  ⟨_, rfl, not_valid_of_fails three [(1, .bool true), (2, word 3)] σ0 (by decide +kernel)⟩

/-- The body from `i = n = 3`, `s = 2` gives `i = 4`, against `i <= n`. -/
theorem doWhileContinueKept_residual :
    ∃ ψ, (leaves (turnKept%
      Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem))[6]? =
      some ψ ∧ ¬ Fml.Valid ψ :=
  ⟨_, rfl, not_valid_of_fails three [(1, .bool true), (2, word 2), (3, word 3)] σ0
    (by decide +kernel)⟩

end Solidity.Taclets.Remaining.LoopsUnwound
