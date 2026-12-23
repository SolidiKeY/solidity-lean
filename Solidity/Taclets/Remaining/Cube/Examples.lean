import Solidity.Taclets.Remaining.Cube.Shift
import Solidity.Taclets.Remaining.Cube.Slots

/-!
# Cubes copied into any memory

`Heap.Over` at work on the copies of `taclets/NestedArrays.sol`: what a
function reads back from a cube it copied into memory does not depend on the
objects already there, so the empty heap, where the kernel computes, decides.
-/

namespace Solidity.Taclets.Cube.Examples

open Solidity

variable {H : HTy}

/-- `uint[2][][2]`, the type of `fdf`. -/
abbrev CubeTy : Ty := .ref (.fixed Slot 2)

/-- The memory after `m = fdf`, `fdf` being `v` and the memory `h`. -/
def copied (h : Heap H) (v : SVal CubeTy) : Grown H fun _ => Unit :=
  let g := v.copyStToM h rfl
  ⟨g.ext, g.heap, ()⟩

/-- `m = fdf; fdfTarget = m;` stores one cube, whatever the memory held. -/
theorem cube_through_memory (h : Heap H) (v : SVal CubeTy) :
    (v.copyStToM h rfl).val.copyMToSt (v.copyStToM h rfl).heap =
      (v.copyStToM Heap.empty rfl).val.copyMToSt (v.copyStToM Heap.empty rfl).heap :=
  have c := SVal.over_copyStToM v rfl (.empty h)
  (MVal.over_copyMToSt c.1 c.2).symm

/-- `m.length` of a copied `uint[2][]` is the same in any memory. -/
theorem slot_length (h : Heap H) (v : SVal Slot) :
    (v.copyStToM h rfl).heap.lenU (v.copyStToM h rfl).val =
      (v.copyStToM Heap.empty rfl).heap.lenU (v.copyStToM Heap.empty rfl).val :=
  have c := SVal.over_copyStToM v rfl (.empty h)
  (c.1.lenU c.2).symm

/-- `m = fdf; m[…][j] = x;` and then a read of `m[…][j']`: what the empty heap
returns, any heap returns, its objects numbered after the older ones. -/
theorem write_then_read (h : Heap H) (v : SVal CubeTy) {i i' : Nat}
    {j j' x w : PrimTy.uint.Denote} {μ : Grown [] fun _ => Unit}
    (hw : (copied Heap.empty v).writeT (T := .prim .uint) (.index i (.fixed (n := 2)) j) x =
      some μ)
    (hr : μ.readT (T := .prim .uint) (.index i' (.fixed (n := 2)) j') = some w) :
    ∃ μ', (copied h v).writeT (T := .prim .uint) (.index (H.length + i) (.fixed (n := 2)) j) x =
        some μ' ∧
      μ'.readT (T := .prim .uint) (.index (H.length + i') (.fixed (n := 2)) j') = some w := by
  have ha (k : Nat) (l : PrimTy.uint.Denote) : MAddrT.Over (T := .prim .uint) H.length
      (.index k (.fixed (n := 2)) l) (.index (H.length + k) .fixed l) := rfl
  obtain ⟨μ', hw', ho⟩ := Grown.over_writeT (m' := copied h v)
    (SVal.over_copyStToM v rfl (.empty h)).1 (ha i j) (x := x) (y := x) rfl hw
  obtain ⟨w', hr', e⟩ := Grown.over_readT ho (ha i' j') hr
  cases e
  exact ⟨μ', hw', hr'⟩

/-- The cube `[[[11, 0]], [[0, 0], [0, 122]]]`. -/
def cube : SVal CubeTy :=
  let z : PrimTy.uint.Denote := ⟨0, rfl⟩
  .fixed (.cons (.array (.cons (row ⟨11, rfl⟩ z) .nil) .nil (by decide))
    (.cons (.array (.cons (row z z) (.cons (row z ⟨122, rfl⟩) .nil)) .nil (by decide)) .nil))

/-- In any memory, `m = fdf; m[1][1][1] = 77;` leaves `m[0][0][0] == 11`: the
copy makes `m[0][0]` its first object and `m[1][1]` its fourth. -/
theorem cube_reads (h : Heap H) : ∃ μ,
    (copied h cube).writeT (T := .prim .uint)
      (.index (H.length + 3) (.fixed (n := 2)) ⟨1, rfl⟩) ⟨77, rfl⟩ = some μ ∧
    μ.readT (T := .prim .uint) (.index (H.length + 0) (.fixed (n := 2)) ⟨0, rfl⟩) =
      some ⟨11, rfl⟩ := by
  have e : (((copied Heap.empty cube).writeT (T := .prim .uint)
      (.index 3 (.fixed (n := 2)) ⟨1, rfl⟩) ⟨77, rfl⟩).bind fun μ =>
        μ.readT (T := .prim .uint) (.index 0 (.fixed (n := 2)) ⟨0, rfl⟩) :
      Option PrimTy.uint.Denote) = some ⟨11, rfl⟩ := by decide +kernel
  obtain ⟨μ, hw, hr⟩ := Option.bind_eq_some_iff.1 e
  exact write_then_read h cube hw hr

end Solidity.Taclets.Cube.Examples
