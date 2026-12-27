import Solidity.Examples.RecursiveStorage
import Solidity.Semantics.RecursiveStorage.Admission

/-!
# Recursive storage hunt: a copy between a node and its own child

For `struct N { uint value; N[] children; }`, the copies `n = n.children[0]` and
`n.children[0] = n` have a source and a destination that overlap.

**Solidity's rule.** A storage-to-storage copy takes no snapshot. It copies member by member and,
in a dynamic array, first sets the destination length (which clears a shortened tail) and then
copies element by element, reading each source element from the storage as it is by then.

**Claim.** `Solidity/Semantics/RecursiveStorage/Copy.lean`, `Value.copyAt`: "Capture the source
before modifying the destination, including when the two paths overlap".

**Culprit.** `Value.copyAt` reads the whole source with `find` before `write`. `Value.assignAt`, the
"source-facing path copy", is the same function, and its `CopyPermit` is about mappings only, so
an overlapping copy is accepted. The backend's `recursiveCopyAt` computes the same value
(`recursiveCopyAt_eq_semantics`), and `captured_overlap` and `wrong_capture_order` in
`Solidity/Backend/StorageOps/RecursiveCopyControls.lean` pin its order.
`docs/feature-work/recursive-types.md` says that "overlapping paths are fine", and
`docs/solc-alignment.md` does not list the difference.

**Outside source.** solc 0.8.38 (legacy and via-IR, optimizer off and on), run on
`@ethereumjs/evm` 10.2.0 (Osaka). With `n = {5, [{7, [{9, []}, {11, []}]}]}`:

* `n = n.children[0];` leaves `n.value`, `n.children.length`, `n.children[0].value`,
  `n.children[1].value` at `7, 2, 9, 0`. The model leaves `7, 2, 9, 11` (`childOntoParent`).
  Copying child 0 empties `n.children[0].children`, which holds the source of child 1.
* The same copy written as single statements gives `7, 2, 9, 0` in solc and, with the model's own
  operations, in the model (`inPlace`).
* With `n = {5, [{7, []}]}`, `n.children[0] = n;` never finishes: each new child is again its own
  source, and the EVM halts with a stack overflow. The model ends with a finite tree
  (`parentOntoChild`).

**Scope.** The graph storage of `Solidity/Semantics/RecursiveStorage/` is a separate API; ordinary
`Contract`/`Stmt` programs do not use it yet (`Solidity/Examples/RecursiveStorage.lean`), so this is a
wrong result of that API and says nothing about the calculus. The solc runs are external evidence;
no theorem here speaks of solc.
-/

namespace Solidity.HuntRecursiveStorage

open Solidity.TypeGraph Solidity.TypeGraph.Examples

def z : Fin 1 := ⟨0, by decide⟩
def i0 : Index := ⟨0, by decide⟩
def i1 : Index := ⟨1, by decide⟩
def word (n : Fin 100) : PrimTy.uint.Denote := ⟨(n.val : Nat), by
  simp only [PrimTy.inRange, decide_eq_true_eq]
  omega⟩

abbrev Node := Value arraySchema (.node z)
abbrev Nodes := Value arraySchema (.array (.node z))

def node (value : Fin 100) (children : Nodes) : Node :=
  .node (fun p => match p with
    | .here => .prim (word value)
    | .there .here => children)

def none' : Nodes := Value.dflt _
def one (a : Node) : Nodes :=
  .array ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (fun _ => .present a)
def two (a b : Node) : Nodes :=
  .array ⟨2, by decide⟩ ⟨2, by decide⟩ (by decide)
    (fun i => if i.val = 0 then .present a else .present b)

/-- `n.value` -/
def value : Path arraySchema (.node z) (.prim .uint) := .cons (.field .here) .nil
/-- `n.children` -/
def children : Path arraySchema (.node z) (.array (.node z)) :=
  .cons (.field (.there .here)) .nil
/-- `n.children[i]` -/
def child (i : Index) : Path arraySchema (.node z) (.node z) :=
  .cons (.field (.there .here)) (.cons (.index i) .nil)

/-- The recursive type is mapping-free, so the model admits its copies. -/
def permit : CopyPermit arraySchema (.node z) := CopyPermit.checked (fun _ => true) (by decide)

/-- A live read of a word, as Solidity's checked index does. -/
def live (n : Node) (p : Path arraySchema (.node z) (.prim .uint)) : Option PrimTy.uint.Denote :=
  (p.readLive Value.dflt n).map Value.head

/-- `n.value`, `n.children.length`, `n.children[0].value`, `n.children[1].value`. -/
def seen (n : Node) :=
  (live n value, (n.find children).map (fun a => a.length.val),
    live n ((child i0).append value), live n ((child i1).append value))

/-- `{5, [{7, [{9, []}, {11, []}]}]}` -/
def start : Node := node 5 (one (node 7 (two (node 9 none') (node 11 none'))))

/-- Actual: `n = n.children[0];` is accepted and keeps `n.children[1].value` at 11. solc: 0. -/
theorem childOntoParent : (start.assignAt .nil (child i0) permit).map seen =
    some (some (word 7), some 2, some (word 9), some (word 11)) := rfl

/-- The same copy in solc's order, one statement at a time:
`n.value = n.children[0].value; n.children.push();`
`n.children[0] = g0; n.children[1] = g1;` where the storage pointers `g0` and `g1` are
`n.children[0].children[0]` and `n.children[0].children[1]`. -/
def steps : Option Node := do
  let n ← start.assignAt value ((child i0).append value)
    (CopyPermit.checked (fun _ => false) (by decide))
  let n ← n.save children (← (← n.find children).push)
  let n ← n.assignAt (child i0) ((child i0).append (child i0)) permit
  n.assignAt (child i1) ((child i0).append (child i1)) permit

/-- Expected: in solc's order, `n.children[1].value` ends at 0, with the model's own operations. -/
theorem inPlace : steps.map seen =
    some (some (word 7), some 2, some (word 9), some (word 0)) := rfl

/-- The accepted copy and solc's order differ in a word that a program can read. -/
theorem copy_differs : (start.assignAt .nil (child i0) permit).map seen ≠ steps.map seen := by
  rw [childOntoParent, inPlace]
  decide

/-- Actual: `n.children[0] = n;` on `{5, [{7, []}]}` ends with the values 5, 5 and 7 along the
first children, and an innermost array of length 0. The lengths of the outer two arrays are not read. solc's code does not finish. -/
theorem parentOntoChild :
    ((node 5 (one (node 7 none'))).assignAt (child i0) .nil permit).map (fun n =>
      (live n value, live n ((child i0).append value),
        live n ((child i0).append ((child i0).append value)),
        (n.find ((child i0).append ((child i0).append children))).map (fun a => a.length.val))) =
    some (some (word 5), some (word 5), some (word 7), some 0) := rfl

/--
info: 'Solidity.HuntRecursiveStorage.childOntoParent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms childOntoParent

open Lean Elab Command in
run_elab do
  for target in [``childOntoParent, ``inPlace, ``copy_differs, ``parentOntoChild] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntRecursiveStorage
