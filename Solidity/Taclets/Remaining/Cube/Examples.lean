import Solidity.Taclets.Remaining.Cube.Slots
import Solidity.Taclets.Remaining.Cube.Transfer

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

/-! ## Terms

The same as terms, `m` being `freshId(copySt(memory, find(storage, fdf)))`. -/

/-- A `uint` literal. -/
def lit (k : PrimTy.uint.Denote) : Tm NA [] (.val .uint) := .app0 (.lit k)

/-- `find(storage, fdf)` -/
def fdf : Tm NA [] (.sv CubeTy) := .app2 .sfind (.app0 .storage) (.app0 (.root "fdf" rfl))

/-- `copySt(memory, find(storage, fdf))` -/
def mem : Tm NA [] .mem := .app2 (.copySt rfl) (.app0 .memory) fdf

/-- `m` -/
def m : Tm NA [] (.ident (.fixed Slot 2)) := .app2 (.copy rfl) (.app0 .memory) fdf

/-- `read(copySt(…), m[i])` -/
def slotAt (i : PrimTy.uint.Denote) : Tm NA [] (.ident (.array Row)) :=
  .app2 .iread mem (.app2 (.mat .fixed) m (lit i))

/-- The address `m[i][j][k]`. -/
def wordAt (i j k : PrimTy.uint.Denote) : Tm NA [] (.addr (.prim .uint)) :=
  .app2 (.mat .fixed) (.app2 .iread mem (.app2 (.mat .dyn) (slotAt i) (lit j))) (lit k)

/-- `fdfTarget[i][j][k]` -/
def targetAt (i j k : PrimTy.uint.Denote) : Tm NA [] (.path (.prim .uint)) :=
  .app2 (.at (.arr .fixed)) (.app2 (.at (.arr .dyn)) (.app2 (.at (.arr .fixed))
    (.app0 (.root "fdfTarget" rfl)) (lit i)) (lit j)) (lit k)

/-- `uint[2][]` with the one row `[a, b]`. -/
def oneRow (a b : PrimTy.uint.Denote) : SVal Slot :=
  .array (.cons (row a b) .nil) .nil (by decide)

variable (r : Rest) (hp : Heap H) (a b c d : PrimTy.uint.Denote)

/-- A state where `fdf` is `[[[11, a]], [[b, 122]]]` and `fdfTarget` is
`[[[c, d]], [[c, d]]]`, its memory `hp`. -/
def twoRows : State NA [] :=
  r.state (oneRow ⟨11, rfl⟩ a) (oneRow b ⟨122, rfl⟩) (oneRow c d) (oneRow c d) hp

/-- A term that computes to `v` with no memory is `v` in any. -/
theorem eval_of_noMem {t : Tm NA [] (.val .uint)} {v : PrimTy.uint.Denote} {σ : State NA []}
    (ht : t.elemMem = true) (h : eqB (t.eval (noMem σ)) (some v) = true) :
    t.eval σ = some v := by
  refine Tm.eval_noMem t ht σ ?_
  cases e : t.eval (noMem σ) with
  | none => rw [e] at h; cases h
  | some w => rw [e] at h; exact congrArg some (of_decide_eq_true h)

/-- `m[1][0][1]` reads `fdf[1][0][1]`. -/
theorem copied_word : (Tm.app2 .read mem (wordAt ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩)).eval
    (twoRows r hp a b c d) = some ⟨122, rfl⟩ :=
  eval_of_noMem rfl (by cube_eval)

/-- `m[0].length == 1` -/
theorem copied_length : (Tm.app2 .mlen mem (slotAt ⟨0, rfl⟩)).eval
    (twoRows r hp a b c d) = some ⟨1, rfl⟩ :=
  eval_of_noMem rfl (by cube_eval)

/-- After `m[1][0][1] = 77`, `m[0][0][0]` still reads `fdf[0][0][0]`. -/
theorem word_past_write : (Tm.app2 .read (.app3 .write mem (wordAt ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩)
      (.app1 .mval (lit ⟨77, rfl⟩))) (wordAt ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩)).eval
    (twoRows r hp a b c d) = some ⟨11, rfl⟩ :=
  eval_of_noMem rfl (by cube_eval)

/-- After `fdfTarget = m`, `fdfTarget[1][0][1]` reads `fdf[1][0][1]`. -/
theorem stored_word : (Tm.app2 .find (.app3 .save (.app0 .storage) (.app0 (.root "fdfTarget" rfl))
      (.app2 .copyMem mem m)) (targetAt ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩)).eval
    (twoRows r hp a b c d) = some ⟨122, rfl⟩ :=
  eval_of_noMem rfl (by cube_eval)

end Solidity.Taclets.Cube.Examples
