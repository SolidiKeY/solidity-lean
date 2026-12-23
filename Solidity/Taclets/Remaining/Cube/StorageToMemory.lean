import Solidity.Taclets.Remaining.Cube.Slots

/-!
# `cubeStorageToMemoryIsDeep`

`m = fdf` copies a cube into fresh memory objects, three deep.  The walk
leaves three leaves, one per `assert` and one after the last.  They read only
the memory they make, so each runs from the empty heap (`chk_noMem`), from
the cases of `fdf`'s old slots.
-/

open Solidity Solidity.Taclets.Cube
open scoped Scoped

namespace Solidity.Taclets.Cube

theorem cubeStorageToMemory : ⊢ Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals
    refine valid_of_noMem (by cube_eval) fun r e₀ e₁ f₀ f₁ ω => ?_
    cube_run 3 keep e₀.defaultOf, e₁.defaultOf
    cube_old1 e₀ <;> cube_old2 e₁ <;>
    cube_eval

end Solidity.Taclets.Cube
