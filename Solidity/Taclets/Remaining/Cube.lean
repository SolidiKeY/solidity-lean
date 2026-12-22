import Solidity.Taclets.Remaining.Cube.StorageCopy
import Solidity.Taclets.Remaining.Cube.RowCopy
import Solidity.Taclets.Remaining.Cube.StorageToMemory
import Solidity.Taclets.Remaining.Cube.MemoryToStorage

/-!
# The four cube copies of `taclets/NestedArrays.sol`

`fdf` and `fdfTarget` are `uint[2][][2]`.  `sol_prove` walks each function and
leaves the leaves its closer cannot decide, each `wt(storage) → {U₁} … {Uₙ} φ`
with the function's own writes and no premise on the old slots:

* `cubeStorageCopyIsDeep` (4): `fdfTarget` after `fdfTarget = fdf` over two
  cleared rows, `φ` being `fdfTarget[0].length == 1`,
  `fdfTarget[0][0][0] == 11` past a write to `fdf`, `fdf[1][1][1] == 122` past
  a write to `fdfTarget`, and `true` after them;
* `cubeRowCopyIsDeep` (3): `fdf` after `fdf[1] = fdf[0]`, `φ` being
  `fdf[1].length == 2`, `fdf[1][0][0] == 11` past a write to `fdf[0]`, `true`;
* `cubeStorageToMemoryIsDeep` (3): `memory` after `copySt(memory, find(storage,
  fdf))`, `φ` being `m[0][0][0] == 11` past a write to `fdf`,
  `fdf[1][1][1] == 122` past a write to `m`, `true`;
* `cubeMemoryToStorageIsDeep` (4): `fdfTarget` after `copyMem(mtSt, memory, m)`
  over its cleared rows, `φ` being `fdfTarget[1].length == 2`,
  `fdfTarget[0][0][0] == 11` past a write to `m`, `m[1][1][1] == 122` past a
  write to `fdfTarget`, `true`.

The closer stops at two places.  A copy or push over a cleared array of
arrays exposes slots any earlier run may have left, and its memory laws
follow a struct's members, not an array's elements.  The helpers under
`Cube/` serve all four and any nested array:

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

/-- info: 'Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.proved

/-- info: 'Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.proved
