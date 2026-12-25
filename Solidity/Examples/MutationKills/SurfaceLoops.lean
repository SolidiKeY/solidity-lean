import Solidity.Examples.Semantics.Surface.Fuel

/-!
# Mutation kill: a jump out of a lowered block

One checked program that fails under a one-change mutant of `XStmt.lower`
(`Semantics/Surface/Lower.lean`): the clause for `{ … }` reports that the block sets no flag.
The program is run from one state; this is not a proof of `LowerLoopsCorrect`.
-/

namespace Solidity.Examples.MutationKills.SurfaceLoops

open SurfaceFuel

/-- `{ x++; return; }  y++;` -/
def blockReturn : XProg C0 G G := seq [.block (seq [.stmt (inc x), .ret]), .stmt (inc y)]

/-- The final `x` and `y`, none where the run halts. -/
def locals {H : HTy} : TRes (Out C0 H G) → Option (Int × Int)
  | .ok o => some ((TEnv.get x o.st.env).1, (TEnv.get y o.st.env).1)
  | .error _ => none

-- Only the kernel evaluates a run: a check that fails stops at once, without unfolding it.
attribute [local irreducible] locals

/-- `return` inside a block ends the whole body, on the surface and lowered: from `x = y = 0`
both typed runs end with `x = 1` and `y = 0`.  Under the mutant the lowered `y++` is not
guarded and runs. -/
theorem return_leaves_block : locals (blockReturn.runTop (st 0 0)) = some (1, 0) ∧
    blockReturn.lowerLoops.toOption.bind (fun s => locals (s.run (st 0 0))) = some (1, 0) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- info: 'Solidity.Examples.MutationKills.SurfaceLoops.return_leaves_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms return_leaves_block

end Solidity.Examples.MutationKills.SurfaceLoops
