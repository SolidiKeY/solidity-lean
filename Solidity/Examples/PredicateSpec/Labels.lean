import Solidity.PredicateSpec.Labels
import Solidity.Examples.LabelledOld.Programs

/-!
# Reads at a label, as data

The loop of `Examples/LabelledOld/Programs.lean`, its invariant and the
assertion after it written as clauses that read the label `before`.
-/

namespace Solidity.Examples.PredicateSpec

open Solidity.PredicateSpec Solidity.LabelledOld Solidity.Examples.LabelledOld

local instance : InContract := ⟨StandardExample⟩

/-- `total == \old@before(total) + i && i <= age` -/
def invariant : Clause :=
  .readAt "t" Grow.before (spec!(total)) (.expr (spec!(total == t + i && i <= age)))

/-- `total == \old@before(total) + age`, the read after the loop. -/
def grown : Clause := .readAt "t" Grow.before (spec!(total)) (.expr (spec!(total == t + age)))

/-- `total == \old(total) + 5 + \old(age)` -/
def ensures : Clause := .expr (spec!(total == \old(total) + 5 + \old(age)))

/-- What a claim of the loop reads: two states and `i`. -/
def sc : SpecCtx StandardExample :=
  { storage := .storage, ensures := true, locals := [("i", .uint)], result := none }
def scope : NCtx := [(.user "i", .val .uint)]

/-- `predicate small(uint n) { n <= age }` and `twostate predicate kept() { total == \old(total) }` -/
def preds : List PredDecl :=
  [{ name := "small", params := [("n", .uint)], body := .expr (spec!(n <= age)) },
   { name := "kept", params := [], kind := .two, body := .expr (spec!(total == \old(total))) }]

def claimOf (φ : Clause) : Except SpecError (Claim StandardExample scope.ctx) := do
  let E ← translate StandardExample preds
  φ.claim E sc scope

/-- The formula of a clause's claim, computed here. -/
local syntax "claim!(" term ")" : term
open Lean Elab Term in
elab_rules : term
  | `(claim!($φ)) => do
    elabAgainst (← `(StandardExample)) fun q =>
      `(((claimOf $φ).mapError SpecError.text).map fun A => Fml.quote $q A.body)

/-- The claims translated are those of the program proved in `LabelledOld/Loop.lean`. -/
example : claim!(invariant) = Grow.invariant.body := rfl
example : claim!(grown) = Grow.grown.body := rfl
example : claim!(ensures) = Grow.ensures.body := rfl
#guard [invariant, grown, ensures].map (·.labels.eraseDups) =
  [Grow.invariant.labels, Grow.grown.labels, Grow.ensures.labels]

/-- The same assertion with `before` as the entry of today's `\old`. -/
example : claim!(.since Grow.before (.expr (spec!(total == \old(total) + age)))) =
    Grow.grown.body := rfl

/-- `\old@before(small(total))`, the argument read at `before` too, and
`kept()` since `before`. -/
example : claim!(.and (.old Grow.before (.call "small" [spec!(total)])) (.since Grow.before (.call "kept" []))) =
    cdlIn![uint i, old, oldNet, old, oldNet]{
      find(old, total) <= find(old, age) ∧ find(storage, total) = find(old, total) } := rfl

/-- A ledger entry, as an external call may change it, read at `before`. -/
example : claim!(.since Grow.before (.expr (spec!(net(msg.sender) == \old(net(msg.sender)))))) =
    cdlIn![uint i, old, oldNet]{ net(msg.sender) = net(oldNet, msg.sender) } := rfl

/-- `total = total + 5; label before; uint i = 0; while (i < age) … assert φ;` -/
def loop (φ : Clause) : Except SpecError (Fml StandardExample []) := do
  let I ← claimOf invariant
  let A ← claimOf φ
  let B ← claimOf ensures
  obligation .tt (.code (sol{ total = total + 5; }) <| .label "before" <| .code (sol{ uint i = 0; }) <|
    .loop I Grow.guard (.label "turn" <| .code Grow.body .nil) <| .assert A .nil) B

/-- `total == \old@L(total)` -/
def same (L : Label) : Clause := .readAt "t" L (spec!(total)) (.expr (spec!(total == t)))

def answer {α : Type} : Except SpecError α → String
  | .ok _ => "accepted"
  | .error e => e.text

/--
info: accepted
unknown label befor
label turn is not on every path to its use, or its block has ended
label before is read where there is only one state
-/
#guard_msgs in
#eval IO.println <| "\n".intercalate [
  answer (loop grown), answer (loop (same (.named "befor"))), answer (loop (same (.named "turn"))),
  answer ((same Grow.before).form (C := StandardExample) [] { sc with ensures := false } scope)]

/-- info: 'Solidity.PredicateSpec.obligation_misses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms obligation_misses
/-- info: 'Solidity.PredicateSpec.old_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms old_entry
/-- info: 'Solidity.PredicateSpec.readAt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms readAt_ok
/-- info: 'Solidity.PredicateSpec.claim_entry_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_entry_contract

end Solidity.Examples.PredicateSpec
