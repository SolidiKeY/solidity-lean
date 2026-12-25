import Solidity.Tools.GoalPins.Split

/-!
# Mutation kills: the goal-pin checker

Each theorem or checked example before the last section states a property of a definition of
`Tools/GoalPins/` that one small change of the definition breaks, although the modules checked
in the mutation run (the goal-pin modules, their examples and one pin table; protocol of
`docs/audits/direction-tools/mutation-run/`) still checked under it. The comments name the
change. The `run_cmd` examples pin temporary statements; no committed pin is involved.

The last section is about the original split route: it shows statements, one true and one
false, that share a split pin.
-/

namespace Solidity.Examples.MutationKills.GoalPinChecker

open Lean Elab Command
open Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2 Solidity.GoalPins

/-- The active names of a sort are irrelevant to its normalized task.
Mutant: `normalizeTask` keeps the active names of atoms. -/
theorem normalizeTask_sort (ps : List Name) (ls : List Local) (a b : List Name) (u : Level) :
    ActiveMembership.normalizeTask ⟨ps, ls, a, .sort u⟩ =
      ActiveMembership.normalizeTask ⟨ps, ls, b, .sort u⟩ := rfl

/-- The shallow source of a lambda keeps its binder annotation.
Mutant: `shallow` gives every lambda the default annotation. -/
theorem shallow_lam_info {t b t' b' : Canonical} {i j : BinderInfo}
    (h : Split.shallow (.lam t b i) = Split.shallow (.lam t' b' j)) : i = j := by
  simpa [Split.shallow] using h

/-- The shallow source of a quantifier keeps its binder annotation.
Mutant: `shallow` gives every quantifier the default annotation. -/
theorem shallow_forallE_info {t b t' b' : Canonical} {i j : BinderInfo}
    (h : Split.shallow (.forallE t b i) = Split.shallow (.forallE t' b' j)) : i = j := by
  simpa [Split.shallow] using h

/-- A lambda and a quantifier have different shallow sources.
Mutant: `shallow` turns a lambda into a quantifier. -/
theorem shallow_lam_ne_forallE (t b t' b' : Canonical) (i j : BinderInfo) :
    Split.shallow (.lam t b i) ≠ Split.shallow (.forallE t' b' j) := by
  simp [Split.shallow]

/-- The shallow source of a projection keeps the field index.
Mutant: `shallow` replaces the index by `0`. -/
theorem shallow_proj_index {n m : Name} {i j : Nat} {e e' : Canonical}
    (h : Split.shallow (.proj n i e) = Split.shallow (.proj m j e')) : i = j := by
  have both : n = m ∧ i = j := by simpa [Split.shallow] using h
  exact both.2

-- 8192 bytes are 65536 bits, so the length field needs its third byte.
-- Mutant: `Sha256.hash` pads with the length modulo `65536`.
#guard
  let msg := List.replicate 8192 97
  Sha256.hashList msg == Solidity.Hashes.sha256 msg

/-- Elaborate `sources` in a temporary environment and run `act` on it and on the name of
the statement `target` they declare. -/
def withTarget {α : Type} (sources : List String) (act : Environment → Name → CommandElabM α) :
    CommandElabM α :=
  withoutModifyingEnv do
    for source in sources do
      elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command source)
    if (← get).messages.hasErrors then throwError "goal pin fixture: a declaration failed"
    act (← getEnv) ((← getCurrNamespace) ++ `target)

/-- The digest of a fixture, which must exist. -/
def expect : Except Error (List Nat) → CommandElabM (List Nat)
  | .ok bytes => pure bytes
  | .error err => throwError "goal pin fixture: {errorLabel err}"

/-- The split pin of `target` in `sources`. -/
def pin (sources : List String) : CommandElabM (List Nat) :=
  withTarget sources fun env name => expect (Split.digest env 64 256 name)

/-- Fail unless the two versions of `target` have different split pins. -/
def distinct (first second : List String) : CommandElabM Unit := do
  if (← pin first) == (← pin second) then
    throwError "different statements have the same split pin: {first} and {second}"

-- The value of a definition the statement names, `True` or `False`.
-- Mutants: `references` gives an expanded definition by its signature only; `roots` skips the
-- value; `digest` pins the first component only.
run_cmd do
  distinct ["def P : Prop := True", "def target : Prop := P"]
    ["def P : Prop := False", "def target : Prop := P"]

-- The same change below an argument. Mutant: `walk` drops the references of children.
run_cmd do
  distinct ["def P : Prop := True", "def target : Prop := ¬ P"]
    ["def P : Prop := False", "def target : Prop := ¬ P"]

-- The same change two definitions away. Mutant: `components` does not follow the references
-- of a component.
run_cmd do
  distinct ["def Q : Prop := True", "def P : Prop := Q", "def target : Prop := P"]
    ["def Q : Prop := False", "def P : Prop := Q", "def target : Prop := P"]

-- Two values that name the same constants and differ late in their encoding.
-- Mutants: `digest` lists components without their digests; `treeDigest` hashes a prefix, or
-- the first tree only.
run_cmd do
  distinct ["def P : Prop := ∀ a b c : Nat, a = b ∨ b = c", "def target : Prop := P"]
    ["def P : Prop := ∀ a b c : Nat, a = b ∨ a = c", "def target : Prop := P"]

-- The declared type of an expanded definition. Mutant: `roots` skips the type.
run_cmd do
  distinct ["def T : Type := Prop", "def P : Prop := True", "def target : Prop := P"]
    ["def T : Type := Prop", "def P : T := True", "def target : Prop := P"]

-- The signature of a folded data definition. Mutant: `references` skips folded constants.
run_cmd do
  distinct ["def f (_ : Nat) : Nat := 0", "def target : Prop := @f 1 = 0"]
    ["def f {_ : Nat} : Nat := 0", "def target : Prop := @f 1 = 0"]

-- A constructor of a proposition. Mutant: `references` skips the constructors.
run_cmd do
  distinct ["inductive I : Prop where | mk : True → I", "def target : Prop := I"]
    ["inductive I : Prop where | mk : False → I", "def target : Prop := I"]

-- Of what the pin reads, a structure and a class differ in the signature of the projection only.
-- Mutant: `references` skips the projections.
run_cmd do
  distinct ["structure S : Prop where h : True", "def target : Prop := S"]
    ["class S : Prop where h : True", "def target : Prop := S"]

-- The universe of an applied constant, inside a definition: the root label of `target` keeps
-- its whole value, a component only shallow sources. Mutants: `shallow` drops the levels of a
-- constant; `walk` drops the source syntax.
run_cmd do
  distinct ["def P.{u} (_ : True) : Prop := ∀ α : Type u, Nonempty α",
    "def Q : Prop := P.{0} True.intro", "def target : Prop := Q"]
    ["def P.{u} (_ : True) : Prop := ∀ α : Type u, Nonempty α",
     "def Q : Prop := P.{1} True.intro", "def target : Prop := Q"]

-- The second argument of a conjunction, inside a definition. Mutant: `walk` keeps the first
-- argument only.
run_cmd do
  distinct ["def P : Prop := True ∧ (False ∧ True)", "def target : Prop := P"]
    ["def P : Prop := True ∧ (True ∧ False)", "def target : Prop := P"]

-- A budget below the number of components is refused.
-- Mutant: `components` returns the components found when the budget is spent.
run_cmd withTarget ["def P : Prop := True", "def target : Prop := P"] fun env name =>
  match Split.digest env 64 1 name with
  | .error .resource => pure ()
  | _ => throwError "a partial component list was pinned"

/-! ## A limit of the split route

`via` is expanded at its use, but in its template the result sort of `pick` is a universe
parameter, so `pick` contributes its signature only and a change of its value is not seen. -/

/-- Fail unless the split route gives both versions of `target` one pin, with the first
version proved, the second refuted, and different reference digests. -/
def collide (first second : List String) : CommandElabM Unit := do
  let yes := first ++ ["def holds : target := by exact ⟨⟩"]
  let no := second ++ ["def fails : ¬ target := fun h => nomatch h"]
  unless (← pin yes) == (← pin no) do
    throwError "the split pin separates the two statements: the limit is gone"
  let reference := fun sources => withTarget sources fun env name =>
    expect (GoalPins.digest env 64 name)
  if (← reference yes) == (← reference no) then
    throwError "the reference digest does not separate the two statements"

-- `pick` becomes a proposition through its argument, as the header of `Split.lean` says.
run_cmd do
  let picks := fun (body : String) => [
    "def pick.{u} (α : Sort u) (a b : α) : α := " ++ body,
    "def via.{u} (α : Sort u) (a b : α) : α := pick α a b",
    "def target : Prop := via Prop True False"]
  collide (picks "a") (picks "b")

-- `pick` has no argument and becomes a proposition through its universe alone.
run_cmd do
  let picks := fun (body : String) => [
    "def pick.{u} : Sort u := " ++ body, "def via.{u} : Sort u := pick.{u}",
    "def target : Prop := via.{0}"]
  collide (picks "PUnit.{u}") (picks "PEmpty.{u}")

/-- info: 'Solidity.Examples.MutationKills.GoalPinChecker.normalizeTask_sort' does not depend on any axioms -/
#guard_msgs in #print axioms normalizeTask_sort
/-- info: 'Solidity.Examples.MutationKills.GoalPinChecker.shallow_lam_info' depends on axioms: [propext] -/
#guard_msgs in #print axioms shallow_lam_info
/-- info: 'Solidity.Examples.MutationKills.GoalPinChecker.shallow_forallE_info' depends on axioms: [propext] -/
#guard_msgs in #print axioms shallow_forallE_info
/-- info: 'Solidity.Examples.MutationKills.GoalPinChecker.shallow_lam_ne_forallE' depends on axioms: [propext] -/
#guard_msgs in #print axioms shallow_lam_ne_forallE
/-- info: 'Solidity.Examples.MutationKills.GoalPinChecker.shallow_proj_index' depends on axioms: [propext] -/
#guard_msgs in #print axioms shallow_proj_index

end Solidity.Examples.MutationKills.GoalPinChecker
