import Solidity.Taclets.Remaining.Cube.Slots

/-!
# `cubeMemoryToStorageIsDeep`

`fdfTarget = m` copies a cube, three objects deep in memory, over the old
rows of a cleared one.  The walk leaves four leaves, one per `assert` and one
after the last.  They read only the memory they make, so each runs from the
empty heap (`chk_noMem`), up to `delete fdfTarget` and then from the cases of
`fdfTarget`'s old slots.
-/

open Solidity Solidity.Taclets.Cube
open scoped Scoped

namespace Solidity.Taclets.Cube

theorem cubeMemoryToStorage : ⊢ Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals
    refine valid_of_noMem (by cube_eval) fun r e₀ e₁ f₀ f₁ ω => ?_
    cube_run 34 keep f₀.defaultOf, f₁.defaultOf
    cube_old1 f₀ <;> cube_old2 f₁ <;>
    cube_eval

end Solidity.Taclets.Cube
