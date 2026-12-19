import Solidity.Tools.Goal
import Solidity.Controls.ImportClosure

/-! The end-of-project cleanup goals (`ec0-end-cleanup-goals`, H10287), one module per goal
step. Context: `docs/audits/size-reduction.md` and `docs/audits/direction.md`.

The three goals are checks of committed data, as `docLintClean` checks its corpus:

* `committedTree`: every `.lean` module under `Solidity/` with its `Solidity` imports and
  line count, the registered `@[goal]` declarations still open, and the observed statement
  and `#print axioms` line of each pinned declaration. Regenerated from the file tree and
  the environment by a script, never edited by hand; the gate refuses a stale copy.
* `cleanupPins`: the pinned kept headline statements (`policy.finish_goals` and the roots
  the `ec1` step lists), the kept examples and each area's post-cut line count.
* `sizeGate`: the size component of `scripts/coord-tools/gate.sh`, as the Lean function the
  gate evaluates on the merge base and the head of a change.

All three are `opaque` here: the step that commits the generator, the pins and the gate
defines them in place (same names) and leaves the goal statements below unchanged. Until
then the goals are open and cannot be proved. Nothing in Lean certifies that a generator
reads the tree faithfully or that `gate.sh` runs `sizeGate`; those are checked by the
scripts that regenerate and compare the data. -/

namespace Solidity.EndCleanup

/-- One module of the tree: its name, its imports of `Solidity` modules and its line count. -/
structure Module where
  name : String
  imports : List String
  lines : Nat
  deriving Inhabited, DecidableEq

/-- A declaration's statement as observed: its module, its printed type and its
`#print axioms` line, compared byte for byte. -/
structure Statement where
  decl : String
  module : String
  type : String
  axioms : String
  deriving Inhabited, DecidableEq

/-- The regenerable snapshot: every module under `Solidity/`, the open `@[goal]`
declarations, and the observed statements of the pinned declarations. -/
structure Tree where
  modules : List Module
  openGoals : List String
  statements : List Statement
  deriving Inhabited

/-- The pins: kept headline statements, kept example modules and per-area line caps. -/
structure Pins where
  statements : List Statement
  keptExamples : List String
  areaCaps : List (String × Nat)
  deriving Inhabited

/-- The area of `Solidity.A.B…` is `A` (the directory directly under `Solidity/`). Over
character lists, so that `decide` evaluates it. -/
def area (module : String) : String :=
  String.mk (((module.toList.dropWhile (· ≠ '.')).drop 1).takeWhile (· ≠ '.'))

def isGoalModule (module : String) : Bool := "Solidity.Goals.".toList.isPrefixOf module.toList

def isExample (module : String) : Bool := "Solidity.Examples.".toList.isPrefixOf module.toList

/-- `parent` imports `child` in the tree. -/
def Tree.Imports (t : Tree) (parent child : String) : Prop :=
  ∃ m ∈ t.modules, m.name = parent ∧ child ∈ m.imports

/-- The kept roots: every goal module, the module of every pinned headline statement and
every pinned kept example. A kept example lies under `Solidity/Examples/`, so a library
module is a root only as a goal module or as the home of a pinned headline statement. -/
def Tree.Root (t : Tree) (p : Pins) (r : String) : Prop :=
  (r ∈ t.modules.map Module.name ∧ isGoalModule r = true) ∨
  (∃ s ∈ p.statements, s.module = r) ∨
  (r ∈ p.keptExamples ∧ isExample r = true)

/-- Every module of the tree is in the import closure of some kept root. -/
def Tree.HeadlineCone (t : Tree) (p : Pins) : Prop :=
  ∀ m ∈ t.modules, ∃ r, t.Root p r ∧ Solidity.Controls.ImportClosure t.Imports r m.name

/-- The lines of an area, summed over its modules. -/
def Tree.areaLines (t : Tree) (a : String) : Nat :=
  ((t.modules.filter fun m => area m.name == a).map Module.lines).foldl (· + ·) 0

def Tree.areas (t : Tree) : List String := t.modules.map (area ·.name)

/-- Each pinned statement is observed byte for byte (type and axioms), and each area has
a pinned cap, which its line count does not exceed. -/
def Tree.Preserves (t : Tree) (p : Pins) : Prop :=
  (∀ s ∈ p.statements, s ∈ t.statements) ∧
  ∀ a ∈ t.areas, ∃ cap, (a, cap) ∈ p.areaCaps ∧ t.areaLines a ≤ cap

/-- A change: the tree at the merge base, the tree at the head, and the `@[goal]`
declarations it names as advanced. -/
structure Change where
  base : Tree
  head : Tree
  advances : List String
  deriving Inhabited

/-- The size ratchet admits a change when no area grows, or when it names a registered
`@[goal]` that is open at its base. -/
def Change.SizeAdmitted (c : Change) : Prop :=
  (∀ a ∈ c.head.areas, c.head.areaLines a ≤ c.base.areaLines a) ∨
  ∃ g ∈ c.advances, g ∈ c.base.openGoals

/-- The committed regenerated snapshot (see the module comment). -/
opaque committedTree : Tree

/-- The committed pins (see the module comment). -/
opaque cleanupPins : Pins

/-- The size component of the gate, evaluated on a change (see the module comment). -/
opaque sizeGate : Change → Bool

end Solidity.EndCleanup

namespace Solidity.Goals

open Solidity.Goal Solidity.EndCleanup

/-- Every module under `Solidity/` is in the import closure of the kept roots: the goal
modules, the modules of the pinned headline statements and the pinned kept examples. -/
@[goal Solidity.EndCleanup.master_is_headline_cone "ec0-end-cleanup-goals"]
def masterIsHeadlineCone : Prop := committedTree.HeadlineCone cleanupPins

/-- The pinned headline statements and their axioms are unchanged, and each area's line
count is at most its pinned post-cut figure. -/
@[goal Solidity.EndCleanup.end_cleanup_preserves "ec0-end-cleanup-goals"]
def endCleanupPreserves : Prop := committedTree.Preserves cleanupPins

/-- The gate accepts exactly the changes the size ratchet admits: it refuses growth of an
area's line count unless the change names an open `@[goal]` it advances. -/
@[goal Solidity.EndCleanup.size_ratchet_gated "ec0-end-cleanup-goals"]
def sizeRatchetGated : Prop := ∀ c : Change, sizeGate c = true ↔ c.SizeAdmitted

end Solidity.Goals
