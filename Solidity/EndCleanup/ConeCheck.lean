import Solidity.Goals.EndCleanup

/-! A proved checker for `Tree.HeadlineCone` (`Solidity.Goals.masterIsHeadlineCone`).

A `Certificate` numbers the modules of a tree, with each import list as a list of numbers,
and lists its `entries` in order: each names one module and gives either a root reason of
`Tree.Root` or a parent named by an earlier entry. `run` checks a list of entries, given the
set of modules already justified as a bit mask, and returns the new mask.

* `accepts_sound`: an accepted certificate for `t` and `p` proves `t.HeadlineCone p`.
* `run_append`, `run_sound`: accepted batches compose, and the composed run proves the cone.
* `refuses_missing`, `refuses_nonimporter`, `refuses_cycle`: what `accepts` refuses.

* `Certificate.slice_append`, `modules_of_slice`: batches of the premise
  `t.modules = c.modules`, which links the numbered modules to the tree.

No name is compared for a parent entry, only for a root entry. Every name of a tree written out
as literals is matched once, in that premise; there `rfl` meets equal literals and is much
cheaper than `decide`, which compares characters. This module holds no data of the committed tree and does not prove the goal. -/

namespace Solidity.EndCleanup.ConeCheck

/-- A module with its imports as module numbers. -/
structure Node where
  name : String
  imports : List Nat
  lines : Nat

/-- The numbered modules as a search tree, so that a lookup takes logarithmically many steps.
Nothing is assumed of the pivots: `Certificate.modules` is defined by the lookup itself. -/
inductive Table
  | leaf (node : Node)
  | branch (pivot : Nat) (below above : Table)

def Table.get : Table → Nat → Node
  | .leaf node, _ => node
  | .branch pivot below above, i => bif Nat.blt i pivot then below.get i else above.get i

/-- Why a module is in the cone: the three disjuncts of `Tree.Root`, with positions in
`Pins.statements`, `Tree.goalProofs` and `Pins.keptExamples`, or an importing module. -/
inductive Reason
  | goal
  | proof (statement goalProof : Nat)
  | kept (position : Nat)
  | parent (importer : Nat)

structure Entry where
  module : Nat
  reason : Reason

structure Certificate where
  size : Nat
  table : Table
  entries : List Entry

/-- The module numbered `i`, with its imports named. -/
def Table.module (table : Table) (i : Nat) : Module :=
  let node := table.get i
  ⟨node.name, node.imports.map (table.get · |>.name), node.lines⟩

/-- The `Tree.modules` a certificate describes. -/
def Certificate.modules (c : Certificate) : List Module :=
  (List.range c.size).map c.table.module

/-- The modules numbered from `start`, `count` of them: a batch of `Certificate.modules`. -/
def Certificate.slice (c : Certificate) (start count : Nat) : List Module :=
  (List.range' start count).map c.table.module

/-- Batches of the module list compose. -/
theorem Certificate.slice_append {c : Certificate} {start m n : Nat} {ms ns : List Module}
    (first : ms = c.slice start m) (second : ns = c.slice (start + m) n) :
    ms ++ ns = c.slice start (m + n) := by
  rw [first, second, slice, slice, slice, ← List.map_append, List.range'_append_1]

theorem Certificate.modules_of_slice {c : Certificate} {ms : List Module}
    (all : ms = c.slice 0 c.size) : ms = c.modules := by
  rw [all, slice, modules, List.range_eq_range']

variable (t : Tree) (p : Pins) (c : Certificate)

/-- The reason of one entry holds, given the mask `seen` of the modules justified before. -/
def reasonOk (seen i : Nat) : Reason → Bool
  | .goal => isGoalModule (c.table.get i).name
  | .proof s g =>
    match p.statements[s]?, t.goalProofs[g]? with
    | some s, some d => s.module == (c.table.get i).name && s.decl == d
    | _, _ => false
  | .kept k =>
    match p.keptExamples[k]? with
    | some r => r == (c.table.get i).name && isExample r
    | none => false
  | .parent j => seen.testBit j && (c.table.get j).imports.any (Nat.beq i)

/-- Check entries from the mask `seen`: each module is in range, new, and has a valid reason. -/
def run (seen : Nat) : List Entry → Option Nat
  | [] => some seen
  | e :: es =>
    bif Nat.blt e.module c.size && !seen.testBit e.module && reasonOk t p c seen e.module e.reason
    then run (seen ||| 1 <<< e.module) es else none

/-- The whole check. One evaluation suffices for a small tree; for a large one `accepts_iff`
reduces it to composed batches of both parts. -/
def accepts : Bool :=
  decide (t.modules = c.modules) && run t p c 0 c.entries == some (2 ^ c.size - 1)

variable {t p c}

theorem testBit_insert (seen i k : Nat) :
    (seen ||| 1 <<< i).testBit k = true ↔ seen.testBit k = true ∨ k = i := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_iff, eq_comm (a := i)]

theorem run_cons {seen last : Nat} {e : Entry} {es : List Entry}
    (h : run t p c seen (e :: es) = some last) :
    e.module < c.size ∧ seen.testBit e.module = false ∧
      reasonOk t p c seen e.module e.reason = true ∧
      run t p c (seen ||| 1 <<< e.module) es = some last := by
  rw [run, cond_eq_if] at h
  split at h
  case isTrue ok =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact ⟨Nat.le_of_ble_eq_true ok.1.1, ok.1.2, ok.2, h⟩
  case isFalse => cases h

/-- Batches compose: a batch that starts at the mask where the previous one ended extends it. -/
theorem run_append {seen mid last : Nat} {es fs : List Entry}
    (first : run t p c seen es = some mid) (second : run t p c mid fs = some last) :
    run t p c seen (es ++ fs) = some last := by
  induction es generalizing seen with
  | nil => cases first; exact second
  | cons e es ih =>
    obtain ⟨bound, new, ok, rest⟩ := run_cons first
    have bound' : Nat.blt e.module c.size = true := Nat.ble_eq_true_of_le bound
    simp only [List.cons_append, run, bound', new, ok, Bool.not_false, Bool.and_self, cond_true]
    exact ih rest

/-- `i` numbers a module in the cone of a kept root. -/
def InCone (t : Tree) (p : Pins) (c : Certificate) (i : Nat) : Prop :=
  i < c.size ∧
    ∃ r, t.Root p r ∧ Solidity.Controls.ImportClosure t.Imports r (c.table.get i).name

theorem mem_modules {i : Nat} (same : t.modules = c.modules) (bound : i < c.size) :
    c.table.module i ∈ t.modules :=
  same ▸ List.mem_map.mpr ⟨i, List.mem_range.mpr bound, rfl⟩

theorem reasonOk_sound (same : t.modules = c.modules) {seen i : Nat} {reason : Reason}
    (bound : i < c.size) (before : ∀ k, seen.testBit k = true → InCone t p c k)
    (ok : reasonOk t p c seen i reason = true) : InCone t p c i := by
  refine ⟨bound, ?_⟩
  cases reason with
  | goal => exact ⟨_, .inl ⟨List.mem_map.mpr ⟨_, mem_modules same bound, rfl⟩, ok⟩, .root⟩
  | proof s g =>
    simp only [reasonOk] at ok
    split at ok
    case h_1 s' d hs hd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨_, .inr (.inl ⟨s', List.mem_of_getElem? hs, ok.1,
        ok.2 ▸ List.mem_of_getElem? hd⟩), .root⟩
    case h_2 => cases ok
  | kept k =>
    simp only [reasonOk] at ok
    split at ok
    case h_1 r hr =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨_, .inr (.inr ⟨ok.1 ▸ List.mem_of_getElem? hr, ok.1 ▸ ok.2⟩), .root⟩
    case h_2 => cases ok
  | parent j =>
    simp only [reasonOk, Bool.and_eq_true, List.any_eq_true] at ok
    obtain ⟨old, k, mem, eq⟩ := ok
    cases Nat.eq_of_beq_eq_true eq
    obtain ⟨boundJ, r, root, reach⟩ := before j old
    exact ⟨r, root, .step reach ⟨_, mem_modules same boundJ, rfl, List.mem_map.mpr ⟨i, mem, rfl⟩⟩⟩

theorem run_inCone (same : t.modules = c.modules) {seen last : Nat} {es : List Entry}
    (h : run t p c seen es = some last) (before : ∀ k, seen.testBit k = true → InCone t p c k) :
    ∀ k, last.testBit k = true → InCone t p c k := by
  induction es generalizing seen with
  | nil => cases h; exact before
  | cons e es ih =>
    obtain ⟨bound, -, ok, rest⟩ := run_cons h
    refine ih rest fun k hk => ?_
    rcases (testBit_insert ..).mp hk with old | rfl
    · exact before k old
    · exact reasonOk_sound same bound before ok

/-- A run over any entries, such as composed batches, that ends with every module justified
proves the cone. `full` is a premise of its own so that `decide +kernel` proves it: the
elaborator does not evaluate a large power. -/
theorem run_sound (same : t.modules = c.modules) {last : Nat} {es : List Entry}
    (h : run t p c 0 es = some last) (full : last = 2 ^ c.size - 1) : t.HeadlineCone p := by
  subst full
  intro m hm
  rw [same] at hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact (run_inCone same h (by simp) i (by simpa using hi)).2

theorem accepts_iff : accepts t p c = true ↔
    t.modules = c.modules ∧ run t p c 0 c.entries = some (2 ^ c.size - 1) := by
  simp [accepts]

theorem accepts_sound (h : accepts t p c = true) : t.HeadlineCone p :=
  run_sound (accepts_iff.mp h).1 (accepts_iff.mp h).2 rfl

/-! ## Refusals -/

theorem run_mem {seen last k : Nat} {es : List Entry} (h : run t p c seen es = some last)
    (hk : last.testBit k = true) : seen.testBit k = true ∨ ∃ e ∈ es, e.module = k := by
  induction es generalizing seen with
  | nil => cases h; exact .inl hk
  | cons e es ih =>
    rcases ih (run_cons h).2.2.2 with old | ⟨e', mem, eq⟩
    · rcases (testBit_insert ..).mp old with old | rfl
      · exact .inl old
      · exact .inr ⟨e, .head _, rfl⟩
    · exact .inr ⟨e', .tail _ mem, eq⟩

/-- A certificate with no entry for one of its modules is refused. -/
theorem refuses_missing {i : Nat} (bound : i < c.size) (missing : ∀ e ∈ c.entries, e.module ≠ i) :
    accepts t p c = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  rcases run_mem (accepts_iff.mp h).2 (k := i) (by simpa using bound) with h | ⟨e, mem, eq⟩
  · simp at h
  · exact missing e mem eq

/-- A certificate that does not describe the modules of the tree, in particular one that omits
a module of the tree altogether, is refused. -/
theorem refuses_other_modules (other : t.modules ≠ c.modules) : accepts t p c = false :=
  Bool.eq_false_iff.mpr fun h => other (accepts_iff.mp h).1

/-- `i` has an entry whose parent is `j`. -/
def ParentOf (es : List Entry) (i j : Nat) : Prop := ⟨i, .parent j⟩ ∈ es

/-- Every parent of an accepted run imports its child and has a smaller rank. -/
theorem run_parents {seen last : Nat} {es : List Entry} (h : run t p c seen es = some last) :
    (∀ e ∈ es, seen.testBit e.module = false) ∧
    (∀ i j, ParentOf es i j → i ∈ (c.table.get j).imports) ∧
    ∃ rank : Nat → Nat, ∀ i j, ParentOf es i j → rank j < rank i := by
  induction es generalizing seen with
  | nil => exact ⟨by simp, by simp [ParentOf], fun _ => 0, by simp [ParentOf]⟩
  | cons e es ih =>
    obtain ⟨-, new, ok, rest⟩ := run_cons h
    obtain ⟨later, edges, rank, lt⟩ := ih rest
    have fresh : ∀ e' ∈ es, seen.testBit e'.module = false := fun e' mem =>
      Bool.eq_false_iff.mpr fun old =>
        Bool.eq_false_iff.mp (later e' mem) ((testBit_insert ..).mpr (.inl old))
    refine ⟨fun e' mem => ?_, fun i j edge => ?_,
      fun k => if seen.testBit k then 0 else rank k + 1, fun i j edge => ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact new
      · exact fresh e' mem
    · rcases List.mem_cons.mp edge with rfl | edge
      · simp only [reasonOk, Bool.and_eq_true, List.any_eq_true] at ok
        obtain ⟨-, k, mem, eq⟩ := ok
        exact Nat.eq_of_beq_eq_true eq ▸ mem
      · exact edges i j edge
    · rcases List.mem_cons.mp edge with rfl | edge
      · simp only [reasonOk, Bool.and_eq_true] at ok
        simp only at new
        simp [ok.1, new]
      · have := lt i j edge
        have := fresh _ edge
        simp only at this
        simp only [this, Bool.false_eq_true, if_false]
        split <;> omega

/-- A certificate with a parent that does not import its child is refused. -/
theorem refuses_nonimporter {i j : Nat} (edge : ParentOf c.entries i j)
    (no : i ∉ (c.table.get j).imports) : accepts t p c = false :=
  Bool.eq_false_iff.mpr fun h => no ((run_parents (accepts_iff.mp h).2).2.1 i j edge)

/-- A certificate whose parents form a cycle, of any length, is refused. -/
theorem refuses_cycle {i : Nat} (cycle : Relation.TransGen (ParentOf c.entries) i i) :
    accepts t p c = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨-, -, rank, lt⟩ := run_parents (accepts_iff.mp h).2
  have descends : ∀ k, Relation.TransGen (ParentOf c.entries) i k → rank k < rank i := by
    intro k path
    induction path with
    | single edge => exact lt _ _ edge
    | tail _ edge ih => exact Nat.lt_trans (lt _ _ edge) ih
  exact Nat.lt_irrefl _ (descends i cycle)

/-! ## Examples: one accepted certificate and one per refusal -/

namespace Example

/-- `Goals.G` imports `Backend.A`, and `Backend.A` and `Yul.B` import each other; `Main.H` is
the home of a pinned proof and `Examples.E` a kept example. -/
def table : Table :=
  .branch 2 (.branch 1 (.leaf ⟨"Solidity.Goals.G", [1], 3⟩) (.leaf ⟨"Solidity.Backend.A", [2], 5⟩))
    (.branch 3 (.leaf ⟨"Solidity.Yul.B", [1], 7⟩)
      (.branch 4 (.leaf ⟨"Solidity.Main.H", [], 2⟩) (.leaf ⟨"Solidity.Examples.E", [], 1⟩)))

def modules₀ : List Module := [⟨"Solidity.Goals.G", ["Solidity.Backend.A"], 3⟩,
  ⟨"Solidity.Backend.A", ["Solidity.Yul.B"], 5⟩, ⟨"Solidity.Yul.B", ["Solidity.Backend.A"], 7⟩]

def modules₁ : List Module := [⟨"Solidity.Main.H", [], 2⟩, ⟨"Solidity.Examples.E", [], 1⟩]

def tree : Tree where
  modules := modules₀ ++ modules₁
  openGoals := []
  goalProofs := ["Solidity.Main.h"]
  statements := []

def pins : Pins := ⟨[⟨"Solidity.Main.h", "Solidity.Main.H", "P", "[propext]"⟩],
  ["Solidity.Examples.E"], []⟩

def certificate (entries : List Entry) : Certificate := ⟨5, table, entries⟩

def first : List Entry := [⟨0, .goal⟩, ⟨3, .proof 0 0⟩]
def second : List Entry := [⟨1, .parent 0⟩, ⟨2, .parent 1⟩, ⟨4, .kept 0⟩]

example : accepts tree pins (certificate (first ++ second)) = true := by decide +kernel

/-- The same tree from two batches of entries and two of modules, each checked alone. -/
theorem batched : tree.HeadlineCone pins :=
  have one : run tree pins (certificate []) 0 first = some 0b01001 := by decide +kernel
  have two : run tree pins (certificate []) 0b01001 second = some 0b11111 := by decide +kernel
  have three : modules₀ = (certificate []).slice 0 3 := rfl
  have four : modules₁ = (certificate []).slice 3 2 := rfl
  run_sound (Certificate.modules_of_slice (Certificate.slice_append three four))
    (run_append one two) (by decide +kernel)

-- `Examples.E` has no entry.
example : accepts tree pins (certificate (first ++ [⟨1, .parent 0⟩, ⟨2, .parent 1⟩])) = false :=
  refuses_missing (i := 4) (by decide) (by decide)

-- `Goals.G` comes earlier but does not import `Yul.B`.
example : accepts tree pins
    (certificate (first ++ [⟨1, .parent 0⟩, ⟨2, .parent 0⟩, ⟨4, .kept 0⟩])) = false :=
  refuses_nonimporter (i := 2) (j := 0) (by simp [ParentOf, certificate]) (by decide)

-- `Backend.A` and `Yul.B` import each other and name each other as parent.
example : accepts tree pins
    (certificate (first ++ [⟨1, .parent 2⟩, ⟨2, .parent 1⟩, ⟨4, .kept 0⟩])) = false :=
  refuses_cycle (i := 1) (.tail (.single (b := 2) (by simp [ParentOf, certificate]))
    (by simp [ParentOf, certificate]))

end Example

-- The build fails if one of these depends on an axiom other than Lean's three standard ones.
open Lean Elab Command in
run_cmd
  for target in [``accepts_sound, ``run_append, ``run_sound, ``Certificate.slice_append,
      ``Certificate.modules_of_slice, ``refuses_missing, ``refuses_other_modules,
      ``refuses_nonimporter, ``refuses_cycle, ``Example.batched] do
    let axioms ← liftCoreM <| collectAxioms target
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{target} depends on {axioms}"

end Solidity.EndCleanup.ConeCheck
