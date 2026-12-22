import Solidity.Taclets.Remaining.Cube.StorageCopy
import Solidity.Taclets.Remaining.Cube.RowCopy

/-!
# The cube copies of `taclets/NestedArrays.sol` within storage

`fdf` and `fdfTarget` are `uint[2][][2]`.  `sol_prove` walks each function and
leaves the leaves its closer cannot decide, each `wt(storage) → {U₁} … {Uₙ} φ`
with the function's own writes and no premise on the old slots:

* `cubeStorageCopyIsDeep` (4): `fdfTarget = fdf` over a cube deleted and then
  given two rows, then `fdf[0][0][0] = 99`; `φ` is `fdfTarget[0].length == 1`,
  `fdfTarget[0][0][0] == 11`, and past `fdfTarget[1][1][1] = 77`
  `fdf[1][1][1] == 122` and `true`;
* `cubeRowCopyIsDeep` (3): `fdf[1] = fdf[0]`, two rows over one, then
  `fdf[0][0][0] = 99`; `φ` is `fdf[1].length == 2`, `fdf[1][0][0] == 11` and
  `true`.

The closer stops because a push or copy over a deleted array of arrays
exposes slots any earlier run may have left.  `Cube/Run.lean` runs a leaf on a
state in the kernel, soundly for `holds`; `Cube/Slots.lean` splits the two
cubes' old slots.
-/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.problem :=
  Solidity.Taclets.Cube.cubeStorageCopy

theorem Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.problem :=
  Solidity.Taclets.Cube.cubeRowCopy

/-- info: 'Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved

/-- info: 'Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved
