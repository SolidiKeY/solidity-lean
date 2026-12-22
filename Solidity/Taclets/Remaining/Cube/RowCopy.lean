import Solidity.Taclets.Remaining.Cube.Slots

/-!
# `cubeRowCopyIsDeep`

`fdf[1] = fdf[0]` copies a two-row array over a one-row one of the same cube.
The walk leaves three leaves, one per `assert` and one after the last, each
run from the cases of `fdf`'s old slots.
-/

open Solidity Solidity.Taclets.Cube
open scoped Scoped

namespace Solidity.Taclets.Cube

theorem cubeRowCopy : ⊢ Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals
    refine valid_of fun r e₀ e₁ f₀ f₁ H hp ω => ?_
    cube_run 3 keep e₀.defaultOf, e₁.defaultOf
    cube_old2 e₀ <;> cube_old2 e₁ <;>
    cube_eval

end Solidity.Taclets.Cube
