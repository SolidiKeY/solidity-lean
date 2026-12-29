import Solidity.Goals.EndCleanup

/-! A proved Boolean checker for `Tree.Preserves` (`Solidity/Goals/EndCleanup.lean`), written
for the kernel: `preservesCheck_iff` for a whole tree, `preserves_of_batches` for a tree whose
module list is split into separately checked batches.

* `coversCheck`, `capsCutCheck`, `observedCheck` and `areasCheck` decide the four conjuncts,
  each with an `iff` against the unchanged definitions.
* `areaTable` counts lines in one pass. It keeps one entry per run of consecutive modules of
  one area, so a list sorted by name gives one entry per area; on any order `lookup` agrees with
  `Tree.areaLines` at every area (`lookup_areaTable`), but an unsorted list makes the table long
  and `areasCheck`, which is quadratic in the table, slow.
* `Counts.append` and `Counts.flatten` add up the tables of the parts of a module list.

This module checks no committed data: it neither supplies a tree or pins nor proves
`Solidity.Goals.endCleanupPreserves`. -/

namespace Solidity.EndCleanup.PreservesCheck

/-! ## Comparisons by code point -/

private theorem toNat_inj {c d : Char} : c.toNat = d.toNat ↔ c = d :=
  ⟨fun h => Char.ext (UInt32.toNat_inj.mp h), fun h => h ▸ rfl⟩

/-- Character lists compared by code point. -/
def charsEq : List Char → List Char → Bool
  | [], [] => true
  | c :: cs, d :: ds => bif Nat.beq c.toNat d.toNat then charsEq cs ds else false
  | _, _ => false

theorem charsEq_iff : ∀ {cs ds}, charsEq cs ds = true ↔ cs = ds
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [charsEq]
  | c :: cs, d :: ds => by
    have h : c.toNat = d.toNat ↔ c = d := toNat_inj
    simp only [charsEq, Bool.cond_eq_ite, List.cons.injEq, ← h, ← charsEq_iff (cs := cs),
      Nat.beq_eq]
    split <;> simp_all

def strEq (a b : String) : Bool := charsEq a.toList b.toList

theorem strEq_iff {a b : String} : strEq a b = true ↔ a = b :=
  charsEq_iff.trans String.ext_iff.symm

def statementEq (s s' : Statement) : Bool :=
  strEq s.decl s'.decl && (strEq s.axioms s'.axioms &&
    (strEq s.module s'.module && strEq s.type s'.type))

theorem statementEq_iff {s s' : Statement} : statementEq s s' = true ↔ s = s' := by
  cases s; cases s'
  simp only [statementEq, Bool.and_eq_true, strEq_iff, Statement.mk.injEq]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, d, b⟩, fun ⟨a, c, d, b⟩ => ⟨a, b, c, d⟩⟩

/-! ## The pins: covered finish proofs, cutting caps, observed statements -/

def coversCheck (p : Pins) : Bool :=
  finishProofs.all fun n => p.statements.any fun s => strEq s.decl n

theorem coversCheck_iff {p : Pins} :
    coversCheck p = true ↔ ∀ n ∈ finishProofs, ∃ s ∈ p.statements, s.decl = n := by
  simp only [coversCheck, List.all_eq_true, List.any_eq_true, strEq_iff]

def capsCutCheck (p : Pins) : Bool :=
  (p.areaCaps.all fun c => preCutLines.all fun b => Nat.ble c.2 b.2 || !strEq c.1 b.1) &&
    Nat.blt (total p.areaCaps) (total preCutLines)

theorem capsCutCheck_iff {p : Pins} : capsCutCheck p = true ↔ p.CapsCut := by
  simp only [capsCutCheck, Pins.CapsCut, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', ← Bool.not_eq_true, strEq_iff]
  refine and_congr_left fun _ => ⟨fun h a cap pre hc hp => ?_, fun h c hc b hb => ?_⟩
  · exact (h _ hc _ hp).resolve_right fun hn => hn rfl
  · obtain ⟨a, cap⟩ := c
    obtain ⟨a', pre⟩ := b
    by_cases e : a = a'
    · subst e; exact .inl (h _ _ _ hc hb)
    · exact .inr e

def observedCheck (t : Tree) (p : Pins) : Bool :=
  p.statements.all fun s => t.statements.any fun s' => statementEq s s'

theorem observedCheck_iff {t : Tree} {p : Pins} :
    observedCheck t p = true ↔ ∀ s ∈ p.statements, s ∈ t.statements := by
  simp only [observedCheck, List.all_eq_true, List.any_eq_true, statementEq_iff,
    exists_eq_right']

/-! ## Line counts of all areas in one pass -/

/-- The characters after the first `.`. -/
def afterDot : List Char → List Char
  | [] => []
  | c :: cs => bif Nat.beq c.toNat 46 then cs else afterDot cs

/-- The characters before the first `.`. -/
def upToDot : List Char → List Char
  | [] => []
  | c :: cs => bif Nat.beq c.toNat 46 then [] else c :: upToDot cs

/-- `area`, by code points. -/
def fastArea (module : String) : String := String.mk (upToDot (afterDot module.toList))

private theorem beq_dot (c : Char) : Nat.beq c.toNat 46 = decide (c = '.') := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  exact toNat_inj (d := '.')

theorem fastArea_eq (module : String) : fastArea module = area module := by
  have after : ∀ cs, afterDot cs = (cs.dropWhile (· ≠ '.')).drop 1 := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => by_cases h : c = '.' <;> simp [afterDot, beq_dot, h, ih]
  have upTo : ∀ cs, upToDot cs = cs.takeWhile (· ≠ '.') := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => by_cases h : c = '.' <;> simp [upToDot, beq_dot, h, ih]
  rw [fastArea, area, after, upTo]

/-- Lines per area. An area may have several entries, which `lookup` adds. -/
abbrev Table := List (String × Nat)

def lookup : Table → String → Nat
  | [], _ => 0
  | e :: tbl, a => bif strEq e.1 a then e.2 + lookup tbl a else lookup tbl a

/-- Evaluates `n` before `k` receives it: without this the kernel keeps the running sum of a
long run as a term as deep as the run. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- The pass: `a` is the area of the current run, `n` its lines so far, `done` the finished
runs. -/
def countRuns : List Module → String → Nat → Table → Table
  | [], a, n, done => (a, n) :: done
  | m :: ms, a, n, done =>
    bif strEq (fastArea m.name) a then force (n + m.lines) fun n => countRuns ms a n done
    else countRuns ms (fastArea m.name) m.lines ((a, n) :: done)

/-- The lines of every area of a module list, in one pass. -/
def areaTable : List Module → Table
  | [] => []
  | m :: ms => countRuns ms (fastArea m.name) m.lines []

/-- `Tree.areaLines` of a module list. -/
def moduleLines (ms : List Module) (a : String) : Nat :=
  ((ms.filter fun m => area m.name == a).map Module.lines).foldl (· + ·) 0

theorem moduleLines_append (ms ns : List Module) (a : String) :
    moduleLines (ms ++ ns) a = moduleLines ms a + moduleLines ns a := by
  simp only [moduleLines, List.filter_append, List.map_append, List.foldl_append]
  exact List.foldl_assoc (op := (· + ·)) (a₂ := 0)

theorem moduleLines_cons (m : Module) (ms : List Module) (a : String) :
    moduleLines (m :: ms) a = (if area m.name = a then m.lines else 0) + moduleLines ms a := by
  rw [← List.singleton_append, moduleLines_append]
  by_cases h : area m.name = a <;> simp [moduleLines, h]

theorem lookup_cons (e : String × Nat) (tbl : Table) (a : String) :
    lookup (e :: tbl) a = (if e.1 = a then e.2 else 0) + lookup tbl a := by
  simp only [lookup, Bool.cond_eq_ite, strEq_iff]
  split <;> simp

theorem lookup_append (tbl tbl' : Table) (a : String) :
    lookup (tbl ++ tbl') a = lookup tbl a + lookup tbl' a := by
  induction tbl with
  | nil => simp [lookup]
  | cons e tbl ih => rw [List.cons_append, lookup_cons, lookup_cons, ih, Nat.add_assoc]

/-- `tbl` counts the lines of `ms`: at every area the same total, and the same areas. -/
structure Counts (ms : List Module) (tbl : Table) : Prop where
  lines : ∀ a, lookup tbl a = moduleLines ms a
  areas : ∀ a, a ∈ tbl.map Prod.fst ↔ a ∈ ms.map (area ·.name)

theorem countRuns_counts : ∀ ms a n done,
    (∀ b, lookup (countRuns ms a n done) b = lookup ((a, n) :: done) b + moduleLines ms b) ∧
    ∀ b, b ∈ (countRuns ms a n done).map Prod.fst ↔
      b ∈ ((a, n) :: done).map Prod.fst ∨ b ∈ ms.map (area ·.name)
  | [], a, n, done => ⟨fun _ => rfl, fun b => by simp [countRuns]⟩
  | m :: ms, a, n, done => by
    simp only [countRuns, fastArea_eq, force_eq, Bool.cond_eq_ite, strEq_iff]
    split
    · rename_i h
      have ih := countRuns_counts ms a (n + m.lines) done
      refine ⟨fun b => ?_, fun b => ?_⟩
      · rw [ih.1, lookup_cons, lookup_cons, moduleLines_cons, h]
        by_cases hb : a = b <;> simp [hb] <;> omega
      · rw [ih.2]; simp only [List.map_cons, List.mem_cons, h]; grind
    · have ih := countRuns_counts ms (area m.name) m.lines ((a, n) :: done)
      refine ⟨fun b => ?_, fun b => ?_⟩
      · rw [ih.1, lookup_cons, moduleLines_cons]; dsimp only; omega
      · rw [ih.2]; simp only [List.map_cons, List.mem_cons]; grind

theorem areaTable_counts : ∀ ms, Counts ms (areaTable ms)
  | [] => ⟨fun _ => rfl, fun _ => .rfl⟩
  | m :: ms => by
    have h := countRuns_counts ms (area m.name) m.lines []
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [areaTable, fastArea_eq]
    · rw [h.1, lookup_cons, moduleLines_cons]; rfl
    · rw [h.2]; simp

/-- The one-pass table agrees with `Tree.areaLines` at every area. -/
theorem lookup_areaTable (t : Tree) (a : String) :
    lookup (areaTable t.modules) a = t.areaLines a :=
  (areaTable_counts t.modules).lines a

/-! ## Batches -/

/-- The partial counts of two parts add up. -/
theorem Counts.append {ms ns tbl tbl'} (h : Counts ms tbl) (h' : Counts ns tbl') :
    Counts (ms ++ ns) (tbl ++ tbl') where
  lines a := by rw [lookup_append, moduleLines_append, h.lines, h'.lines]
  areas a := by simp only [List.map_append, List.mem_append, h.areas, h'.areas]

/-- A part of a module list with its claimed table. -/
abbrev Batch := List Module × Table

/-- The partial counts of any number of batches add up. -/
theorem Counts.flatten : ∀ {bs : List Batch}, (∀ b ∈ bs, Counts b.1 b.2) →
    Counts (bs.map Prod.fst).flatten (bs.map Prod.snd).flatten
  | [], _ => ⟨fun _ => rfl, fun _ => .rfl⟩
  | _ :: _, h => (h _ (.head _)).append (flatten fun b hb => h b (.tail _ hb))

def tableEq : Table → Table → Bool
  | [], [] => true
  | e :: tbl, e' :: tbl' => Nat.beq e.2 e'.2 && (strEq e.1 e'.1 && tableEq tbl tbl')
  | _, _ => false

theorem tableEq_eq : ∀ {tbl tbl'}, tableEq tbl tbl' = true → tbl = tbl'
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [tableEq, Bool.and_eq_true, Nat.beq_eq, strEq_iff] at h
    rw [h.1, h.2.1, tableEq_eq h.2.2]

/-- One batch: its claimed table is the one the pass computes. -/
def batchCheck (b : Batch) : Bool := tableEq (areaTable b.1) b.2

theorem batchCheck_counts {b : Batch} (h : batchCheck b = true) : Counts b.1 b.2 :=
  tableEq_eq h ▸ areaTable_counts b.1

/-! ## Caps, and the combined check -/

/-- Every area of the table has a cap, which its total does not exceed. -/
def areasCheck (tbl : Table) (p : Pins) : Bool :=
  tbl.all fun e => p.areaCaps.any fun c => strEq c.1 e.1 && Nat.ble (lookup tbl e.1) c.2

theorem areasCheck_iff {t : Tree} {p : Pins} {tbl : Table} (h : Counts t.modules tbl) :
    areasCheck tbl p = true ↔
      ∀ a ∈ t.areas, ∃ cap, (a, cap) ∈ p.areaCaps ∧ t.areaLines a ≤ cap := by
  have lines : ∀ a, lookup tbl a = t.areaLines a := h.lines
  simp only [areasCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, strEq_iff,
    Nat.ble_eq, lines, Tree.areas, ← h.areas, List.mem_map]
  constructor
  · rintro h _ ⟨e, he, rfl⟩
    obtain ⟨⟨_, cap⟩, hc, rfl, hle⟩ := h e he
    exact ⟨cap, hc, hle⟩
  · intro h e he
    obtain ⟨cap, hc, hle⟩ := h _ ⟨e, he, rfl⟩
    exact ⟨_, hc, rfl, hle⟩

/-- The four conjuncts, given a table of the tree's line counts. -/
def tableCheck (t : Tree) (tbl : Table) (p : Pins) : Bool :=
  coversCheck p && (capsCutCheck p && (observedCheck t p && areasCheck tbl p))

theorem tableCheck_iff {t : Tree} {p : Pins} {tbl : Table} (h : Counts t.modules tbl) :
    tableCheck t tbl p = true ↔ t.Preserves p := by
  simp only [tableCheck, Tree.Preserves, Bool.and_eq_true, coversCheck_iff, capsCutCheck_iff,
    observedCheck_iff, areasCheck_iff h]

/-- The combined check of a whole tree. -/
def preservesCheck (t : Tree) (p : Pins) : Bool := tableCheck t (areaTable t.modules) p

theorem preservesCheck_iff {t : Tree} {p : Pins} :
    preservesCheck t p = true ↔ t.Preserves p :=
  tableCheck_iff (areaTable_counts t.modules)

/-- What the combined check accepts, preserves the pins. -/
theorem preserves_of_check {t : Tree} {p : Pins} (h : preservesCheck t p = true) :
    t.Preserves p :=
  preservesCheck_iff.mp h

/-- The combined check in batches: each batch is one kernel check, and the last check counts
from the claimed tables, not from the module list, which only `split` compares as a whole. -/
theorem preserves_of_batches {t : Tree} {p : Pins} (bs : List Batch)
    (split : t.modules = (bs.map Prod.fst).flatten) (batches : ∀ b ∈ bs, batchCheck b = true)
    (check : tableCheck t (bs.map Prod.snd).flatten p = true) : t.Preserves p :=
  (tableCheck_iff (split ▸ Counts.flatten fun b hb => batchCheck_counts (batches b hb))).mp check

/-! ## Checked examples

One accepted pair, whole and in two batches (which split the area `Backend`), and refusals for
a missing finish proof, a changed type, a changed axiom line, an area without a cap, an area
over its cap (also counted in batches) and a cap above its pre-cut count. -/

section Examples

private def seen (decl : String) : Statement := ⟨decl, "Solidity.Main", "P → Q", "[propext]"⟩

private def goalsPart : List Module :=
  [⟨"Solidity.Goals.G", ["Solidity.Backend.H"], 10⟩, ⟨"Solidity.Backend", [], 2⟩]

private def backendPart : List Module := [⟨"Solidity.Backend.H", [], 30⟩, ⟨"Solidity.Yul.A", [], 7⟩]

private def tree : Tree where
  modules := goalsPart ++ backendPart
  openGoals := []
  goalProofs := finishProofs
  statements := seen "Solidity.Other.unpinned" :: finishProofs.map seen

private def pins : Pins where
  statements := finishProofs.map seen
  keptExamples := []
  areaCaps := [("Backend", 32), ("Goals", 12), ("Yul", 7)]

private theorem accepted : tree.Preserves pins := preserves_of_check (by decide +kernel)

private def batches : List Batch :=
  [(goalsPart, [("Backend", 2), ("Goals", 10)]), (backendPart, [("Yul", 7), ("Backend", 30)])]

private theorem goals_batch : batchCheck (goalsPart, [("Backend", 2), ("Goals", 10)]) = true := by
  decide +kernel

private theorem backend_batch :
    batchCheck (backendPart, [("Yul", 7), ("Backend", 30)]) = true := by
  decide +kernel

example : tree.Preserves pins :=
  preserves_of_batches batches rfl
    (List.forall_mem_cons.mpr ⟨goals_batch, List.forall_mem_cons.mpr
      ⟨backend_batch, List.forall_mem_nil _⟩⟩)
    (by decide +kernel)

private theorem refused {t : Tree} {p : Pins} (h : preservesCheck t p = false) :
    ¬ t.Preserves p := fun hp => by simp [preservesCheck_iff.mpr hp] at h

-- A finish proof is not pinned; every other conjunct is accepted.
private def missingProof : Pins := { pins with statements := finishProofs.tail.map seen }

example : coversCheck missingProof = false ∧ capsCutCheck missingProof = true ∧
    observedCheck tree missingProof = true ∧
    areasCheck (areaTable tree.modules) missingProof = true := by
  decide +kernel
example : ¬ tree.Preserves missingProof := refused (by decide +kernel)

/-- `tree` with the last finish proof observed as `s`. -/
private def observing (s : Statement) : Tree :=
  { tree with statements := s :: finishProofs.dropLast.map seen }

-- The observed type of a pinned statement changed.
private def changedType : Tree :=
  observing { seen "Solidity.Backend.compiler_total" with type := "P → R" }

example : (observing (seen "Solidity.Backend.compiler_total")).Preserves pins :=
  preserves_of_check (by decide +kernel)
example : observedCheck changedType pins = false := by decide +kernel
example : ¬ changedType.Preserves pins := refused (by decide +kernel)

-- Its `#print axioms` line changed.
private def changedAxioms : Tree :=
  observing { seen "Solidity.Backend.compiler_total" with axioms := "[propext, Classical.choice]" }

example : observedCheck changedAxioms pins = false := by decide +kernel
example : ¬ changedAxioms.Preserves pins := refused (by decide +kernel)

-- An area without a cap.
private def uncapped : Pins := { pins with areaCaps := [("Backend", 32), ("Goals", 12)] }

example : areasCheck (areaTable tree.modules) uncapped = false := by decide +kernel
example : ¬ tree.Preserves uncapped := refused (by decide +kernel)

-- An area over its cap: `Backend` has 2 + 30 lines.
private def overCap : Pins :=
  { pins with areaCaps := [("Backend", 31), ("Goals", 12), ("Yul", 7)] }

example : areasCheck (areaTable tree.modules) overCap = false := by decide +kernel
example : ¬ tree.Preserves overCap := refused (by decide +kernel)
example : tableCheck tree (batches.map Prod.snd).flatten overCap = false := by decide +kernel

-- A cap above the pre-cut count.
example : ¬ tree.Preserves { pins with areaCaps := ("Dedup", 9) :: pins.areaCaps } :=
  refused (by decide +kernel)

end Examples

/-- info: 'Solidity.EndCleanup.PreservesCheck.preserves_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms preserves_of_check

/-- info: 'Solidity.EndCleanup.PreservesCheck.preserves_of_batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms preserves_of_batches

/-- info: 'Solidity.EndCleanup.PreservesCheck.lookup_areaTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lookup_areaTable

end Solidity.EndCleanup.PreservesCheck
