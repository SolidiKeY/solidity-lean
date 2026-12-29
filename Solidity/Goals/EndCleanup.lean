import Solidity.Tools.Goal
import Solidity.Controls.ImportClosure

/-! The end-of-project cleanup goals: checks of committed data.

* `committedTree` is to be regenerated from the file tree and the environment by a script,
  never to be edited by hand; the gate is to refuse a stale copy. Its `goalProofs` are the
  proof names the registered `@[goal]`s name.
* `cleanupPins` is to hold the pinned statements, the kept examples and the line caps per area.
* `sizeGate` is the size component of `scripts/coord-tools/gate.sh`, evaluated on the merge
  base and the head of a change. `gate.sh` runs it only with `GATE_SIZE_RATCHET=1`; that it
  does is for the gate's own tests, not for Lean.

`committedTree` and `cleanupPins` are `none` here, so `masterIsHeadlineCone` and
`endCleanupPreserves` are open and false: the step that commits the generator and the pins
sets them in place (same names) and leaves the goal statements unchanged. Nothing in Lean
certifies that a generator reads the tree faithfully; the scripts that will regenerate and
compare the data are to check it. -/

namespace Solidity.EndCleanup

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
  goalProofs : List String
  statements : List Statement
  deriving Inhabited

/-- The pins: kept headline statements, kept example modules and per-area line caps. -/
structure Pins where
  statements : List Statement
  keptExamples : List String
  areaCaps : List (String × Nat)
  deriving Inhabited

/-- The area of `Solidity.A.B…` is `A`: the directory directly under `Solidity/`, together
with the file of the same name directly under `Solidity/`, if there is one. Over character lists, so that `decide`
evaluates it. -/
def area (module : String) : String :=
  String.mk (((module.toList.dropWhile (· ≠ '.')).drop 1).takeWhile (· ≠ '.'))

/-- A goal module, its checks, or a generated goal index (`Solidity.Goals`,
`Solidity.Examples.Goals`). -/
def isGoalModule (module : String) : Bool :=
  module == "Solidity.Goals" || module == "Solidity.Examples.Goals" ||
  "Solidity.Goals.".toList.isPrefixOf module.toList ||
  "Solidity.Examples.Goals.".toList.isPrefixOf module.toList

def isExample (module : String) : Bool := "Solidity.Examples.".toList.isPrefixOf module.toList

def Tree.Imports (t : Tree) (parent child : String) : Prop :=
  ∃ m ∈ t.modules, m.name = parent ∧ child ∈ m.imports

/-- The kept roots: a library module is a root only as a goal module or as the home of
the proof of a goal. -/
def Tree.Root (t : Tree) (p : Pins) (r : String) : Prop :=
  (r ∈ t.modules.map Module.name ∧ isGoalModule r = true) ∨
  (∃ s ∈ p.statements, s.module = r ∧ s.decl ∈ t.goalProofs) ∨
  (r ∈ p.keptExamples ∧ isExample r = true)

def Tree.HeadlineCone (t : Tree) (p : Pins) : Prop :=
  ∀ m ∈ t.modules, ∃ r, t.Root p r ∧ Solidity.Controls.ImportClosure t.Imports r m.name

def Tree.areaLines (t : Tree) (a : String) : Nat :=
  ((t.modules.filter fun m => area m.name == a).map Module.lines).foldl (· + ·) 0

def Tree.areas (t : Tree) : List String := t.modules.map (area ·.name)

/-- The declarations the pins must include, one per component of `Solidity.Goals.projectFinished`;
for loops it is the family theorem, which does not prove `lowerLoopsCorrect`. -/
def finishProofs : List String :=
  ["Solidity.Main.compiler_correct", "Solidity.Backend.compiler_endpoint_correct",
    "Solidity.Correctness.Lowering.lowerLoopsFamily_correct",
    "Solidity.Hash.compiler_correct_collisionFree", "Solidity.Semantics.run_panic_codes",
    "Solidity.RuleShapes.taclets_partitioned", "Solidity.Backend.compiler_total"]

/-- Lines per area at the plan base `e475f485` (1492693 in all), counted as `Tree.areaLines`
counts them. -/
def preCutLines : List (String × Nat) := [
  ("AST", 1408), ("AuditData", 16), ("Automation", 842), ("Backend", 299239),
  ("Calculus", 172962), ("Controls", 587), ("Corpus", 4204), ("Correctness", 146991),
  ("Counterexamples", 251), ("Dedup", 8), ("DocLint", 261), ("Docs", 1161),
  ("ERC7201", 38), ("Eqns", 46), ("Evm", 46377), ("Examples", 179740), ("Finish", 67),
  ("FreshNames", 144), ("Frontend", 106417), ("Goals", 7158), ("Hash", 4582),
  ("Hashes", 199), ("Interfaces", 163), ("Keccak", 123), ("KeySort", 271),
  ("Language", 5269), ("LeanInventory", 331), ("Lowering", 109042), ("Optimizer", 6035),
  ("Precompiles", 1654), ("RevertBytes", 75), ("Roadmap", 5323), ("Scope", 286),
  ("Secp256k1", 130), ("Semantics", 30553), ("Signature", 612), ("Site", 2503),
  ("SolcValidation", 7691), ("Solkey", 244), ("SortCheck", 973), ("Soundness", 450),
  ("Source", 60791), ("SpecSyntax", 220), ("Stipend", 197), ("Storage", 3679),
  ("Syntax", 44442), ("TestSuite", 4440), ("Theorems", 488), ("Theory", 7558),
  ("Tools", 16807), ("TrustSurface", 676), ("TypeGraph", 147), ("Typing", 6119),
  ("Update", 58), ("WordLevel", 1539), ("Yul", 201106)
]

def total (l : List (String × Nat)) : Nat := (l.map Prod.snd).foldl (· + ·) 0

def Pins.CapsCut (p : Pins) : Prop :=
  (∀ a cap pre, (a, cap) ∈ p.areaCaps → (a, pre) ∈ preCutLines → cap ≤ pre) ∧
  total p.areaCaps < total preCutLines

/-- Every name in `finishProofs` is pinned, the caps satisfy `CapsCut`, each pinned statement is
observed unchanged (module, type and axioms), and every area of the tree meets its cap. -/
def Tree.Preserves (t : Tree) (p : Pins) : Prop :=
  (∀ n ∈ finishProofs, ∃ s ∈ p.statements, s.decl = n) ∧ p.CapsCut ∧
  (∀ s ∈ p.statements, s ∈ t.statements) ∧
  ∀ a ∈ t.areas, ∃ cap, (a, cap) ∈ p.areaCaps ∧ t.areaLines a ≤ cap

/-- A change: the tree at the merge base, the tree at the head, and the `@[goal]`
declarations it names as advanced. -/
structure Change where
  base : Tree
  head : Tree
  advances : List String
  deriving Inhabited

/-- The cleanup goals themselves, which no change may name to grow an area. -/
def cleanupGoals : List String :=
  ["Solidity.Goals.masterIsHeadlineCone", "Solidity.Goals.endCleanupPreserves",
    "Solidity.Goals.sizeRatchetGated"]

/-- The size ratchet admits a change when no area grows, or when it names a registered
`@[goal]`, open at its base and not a cleanup goal, that it advances. -/
def Change.SizeAdmitted (c : Change) : Prop :=
  (∀ a ∈ c.head.areas, c.head.areaLines a ≤ c.base.areaLines a) ∨
  ∃ g ∈ c.advances, g ∈ c.base.openGoals ∧ g ∉ cleanupGoals

def committedTree : Option Tree := none

def cleanupPins : Option Pins := none

/-- No area of the head grows, or the change names a goal open at its base that is not a
cleanup goal. Each area is summed once. -/
def ratchet (c : Change) : Bool :=
  ((c.head.areas.foldr List.insert []).all fun a =>
    decide (c.head.areaLines a ≤ c.base.areaLines a)) ||
  c.advances.any fun g => c.base.openGoals.contains g && !cleanupGoals.contains g

theorem ratchet_iff (c : Change) : ratchet c = true ↔ c.SizeAdmitted := by
  have once (l : List String) (a : String) : a ∈ l.foldr List.insert [] ↔ a ∈ l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.foldr_cons, List.mem_insert_iff, ih, List.mem_cons]
  simp only [ratchet, Change.SizeAdmitted, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    once, decide_eq_true_eq, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true',
    ← Bool.not_eq_true]

def sizeGate : Option (Change → Bool) := some ratchet

end Solidity.EndCleanup

namespace Solidity.Goals

open Solidity.Goal Solidity.EndCleanup

/-- Every module under `Solidity/` is in the import closure of the kept roots: the goal
modules, the modules of the pinned headline statements and the pinned kept examples. -/
@[goal Solidity.EndCleanup.master_is_headline_cone "ec0-end-cleanup-goals"]
def masterIsHeadlineCone : Prop :=
  ∃ t p, committedTree = some t ∧ cleanupPins = some p ∧ t.HeadlineCone p

/-- The pinned headline statements (covering the finish goals) and their axioms are
unchanged, and each area's line count is at most its pinned post-cut figure. -/
@[goal Solidity.EndCleanup.end_cleanup_preserves "ec0-end-cleanup-goals"]
def endCleanupPreserves : Prop :=
  ∃ t p, committedTree = some t ∧ cleanupPins = some p ∧ t.Preserves p

/-- The gate accepts exactly the changes the size ratchet admits: it refuses growth of an
area's line count unless the change names an open `@[goal]` it advances. -/
@[goal Solidity.EndCleanup.size_ratchet_gated "ec0-end-cleanup-goals"]
def sizeRatchetGated : Prop :=
  ∃ gate, sizeGate = some gate ∧ ∀ c : Change, gate c = true ↔ c.SizeAdmitted

end Solidity.Goals

theorem Solidity.EndCleanup.size_ratchet_gated : Solidity.Goals.sizeRatchetGated :=
  ⟨ratchet, rfl, ratchet_iff⟩
