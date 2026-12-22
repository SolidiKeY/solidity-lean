import Solidity.Taclets.Remaining.Cube.Slots

/-!
# `cubeStorageCopyIsDeep`

`fdfTarget = fdf` copies a cube over one deleted and then refilled.  The walk
leaves four leaves, one per `assert` and one after the last.  Each runs from
the cases of `fdf`'s old slots up to `delete fdfTarget`, then from those of
`fdfTarget`'s.
-/

open Solidity Solidity.Taclets.Cube
open scoped Scoped

namespace Solidity.Taclets.Cube

theorem cubeStorageCopy : ⊢ Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals
    refine valid_of fun r e₀ e₁ f₀ f₁ H hp ω => ?_
    cube_run 3 keep e₀.defaultOf, e₁.defaultOf
    cube_old1 e₀ <;> cube_old2 e₁ <;>
    cube_run 35 keep f₀.defaultOf, f₁.defaultOf <;>
    cube_old2 f₀ <;> cube_old2 f₁ <;>
    cube_eval

end Solidity.Taclets.Cube
