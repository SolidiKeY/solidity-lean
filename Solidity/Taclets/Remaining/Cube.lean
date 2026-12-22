import Solidity.Taclets.Remaining.Cube.StorageCopy
import Solidity.Taclets.Remaining.Cube.RowCopy
import Solidity.Taclets.Remaining.Cube.StorageToMemory
import Solidity.Taclets.Remaining.Cube.MemoryToStorage

/-!
# The four cube copies of `taclets/NestedArrays.sol`

`fdf` and `fdfTarget` are `uint[2][][2]`.  `sol_prove` walks each function and
leaves the leaves its closer cannot decide, each `wt(storage) → {U₁} … {Uₙ} φ`
with the function's own writes and no premise on the old slots:

* `cubeStorageCopyIsDeep` (4): `fdfTarget = fdf` over a cube deleted and then
  given two rows, then `fdf[0][0][0] = 99`; `φ` is `fdfTarget[0].length == 1`,
  `fdfTarget[0][0][0] == 11`, and past `fdfTarget[1][1][1] = 77`
  `fdf[1][1][1] == 122` and `true`;
* `cubeRowCopyIsDeep` (3): `fdf[1] = fdf[0]`, two rows over one, then
  `fdf[0][0][0] = 99`; `φ` is `fdf[1].length == 2`, `fdf[1][0][0] == 11` and
  `true`;
* `cubeStorageToMemoryIsDeep` (3): `memory := copySt(memory, find(storage,
  fdf))`, then `fdf[0][0][0] = 99`; `φ` is `m[0][0][0] == 11`, and past
  `m[1][1][1] = 77` `fdf[1][1][1] == 122` and `true`;
* `cubeMemoryToStorageIsDeep` (4): `fdfTarget = copyMem(mtSt, memory, m)` over
  a cube deleted and then given one row, then `m[0][0][0] = 99`; `φ` is
  `fdfTarget[1].length == 2`, `fdfTarget[0][0][0] == 11`, and past
  `fdfTarget[1][1][1] = 77` `m[1][1][1] == 122` and `true`.

The closer stops at two places.  A push or copy over a deleted array of
arrays exposes slots any earlier run may have left, and its memory laws do
not follow an identity held in an array's element.  Under `Cube/`, the first
three modules serve any contract and the last these two variables:

* `Cube/Run.lean` runs a leaf on a state in the kernel, soundly for `holds`;
* `Cube/Shift.lean` has the deep copies' laws: at every depth, a copy into
  memory and one out of it are the same over any older heap;
* `Cube/Transfer.lean` lifts them to a leaf, which then runs from no memory;
* `Cube/Slots.lean` splits the two cubes' old slots.
-/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.problem :=
  Solidity.Taclets.Cube.cubeStorageCopy

theorem Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.problem :=
  Solidity.Taclets.Cube.cubeRowCopy

theorem Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.problem :=
  Solidity.Taclets.Cube.cubeStorageToMemory

theorem Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.problem :=
  Solidity.Taclets.Cube.cubeMemoryToStorage

/-- info: 'Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved

/-- info: 'Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved

/-- info: 'Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.proved

/-- info: 'Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.proved
