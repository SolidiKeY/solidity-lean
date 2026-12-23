import Solidity.Tools.RefuteFirst.All

/-!
# Planted statements

One false statement for each way a tester is built, and true ones beside them. The pinned
output is the test: a planted falsehood that is no longer caught fails this module.
-/

namespace Solidity.Tools.RefuteFirst.SelfTest

open Solidity

/-- `∀`, `∧`, `Decidable`: truncated subtraction. -/
def subtraction : Prop := ∀ a b : Nat, a + b = b + a ∧ a - b + b = a
/-- A premise that bounds the values: the whole statement is decidable. -/
def premise : Prop := ∀ x : Nat, x < 100 → x * 2 < 150
/-- A premise decided at each draw. -/
def guarded : Prop := ∀ x : Nat, x ≠ 7 → x < 3
/-- Equal functions, at a drawn argument. -/
def functions : Prop := (fun x : Nat => x + 1) = fun x => x * 2
/-- `∨`: false at 2. -/
def either : Prop := ∀ n : Nat, n < 2 ∨ n = 3
/-- A definition to unfold. -/
def Small (n : Nat) : Prop := n < 3
def unfolded : Prop := ∀ n : Nat, Small n
/-- Values that print but have no decidable equality. -/
structure Box where
  val : Nat
  deriving Repr
def boxes : Prop := ∀ n : Nat, Box.mk n = Box.mk 0
/-- False, but the two sides print the same: the gap must keep it from passing as tested. -/
structure Blind where
  val : Nat
instance : Repr Blind := ⟨fun _ _ => "blind"⟩
def unprinted : Prop := ∀ n : Nat, Blind.mk n = Blind.mk 0
def unprintedFunctions : Prop := (fun n : Nat => Blind.mk n) = fun _ => Blind.mk 0
/-- A premise with a generator and no decision procedure. -/
def Big (n : Nat) : Prop := 2 < n
instance : Arb {n : Nat // Big n} where
  gen n := do return some ⟨3 + (← randBelow (n + 1)), by unfold Big; omega⟩
  text n := toString n.1
def constrained : Prop := ∀ n : Nat, Big n → n = 3
/-- Refuted by hand, by a model, and by a hook: `∃` has no other tester. -/
def probed : Prop := ∃ n : Nat, n + 1 = 0
instance : Probe probed := ⟨fun _ => pure (.refuted (fun ⟨_, h⟩ => nomatch h) []), []⟩
def modelled : Prop := ∃ n : Nat, n + 2 = 0
instance : ModelProbe modelled := ⟨fun _ => pure (.hit []), []⟩
def hooked : Prop := ∃ n : Nat, n + 3 = 0
@[refute_hook] def hookedSearch : Hook := fun e _ => do
  unless e.isConstOf ``hooked || e == (← Lean.getConstInfo ``hooked).value! do return none
  return some { statement := "hooked", tally := { witness := some [], tried := 1 } }
/-- `∃` is a gap, its neighbour is still tested. -/
def beside : Prop := (∃ n : Nat, n > 3) ∧ ∀ xs : List Nat, xs.length ≤ 1
/-- A random heap. -/
def heap : Prop := ∀ (H : HTy) (_ : Heap H), H.length ≤ 2
/-- A true conjunct over words, and a false one over lists. -/
def words : Prop := ∀ v : PrimTy.uint.Denote, v = v ∧ ∀ xs : List Int, xs.length < 3
/-- True. -/
def reverse : Prop := ∀ xs : List Nat, xs.reverse.reverse = xs
/-- True, a part untested, under a binder. -/
def inner : Prop := ∀ n : Nat, (∃ m : Nat, m > n) ∧ n ≤ n + 1
/-- False only where the premise holds, which no draw reaches: nothing is tested. -/
def rare : Prop := ∀ n : Nat, n = 12345678901 → False
/-- True, one side never reached by a draw: no instance of the whole is tested. -/
def side : Prop := ∀ n : Nat, (n = 12345678901 → n ≠ 0) ∧ n ≤ n + 1
/-- False, and its data is there. -/
def landed : Prop := ∀ a b : Nat, a = b
instance : DataGoal landed := ⟨"nothing", false⟩
/-- False, and its data is not there. -/
def awaited : Prop := ∀ a b : Nat, a + b = 0
instance : DataGoal awaited := ⟨"something", true⟩
/-- True, one side untested. -/
def half : Prop := (∃ n : Nat, n > 3) ∧ ∀ n : Nat, n ≤ n + 1
/-- False, but not on any instance a finite search decides. -/
def unseen : Prop := ∃ n : Nat, ∀ m : Nat, m ≤ n

open Lean Elab Command in
/-- `#refute_verdicts p …`: the verdict of each, without its witness. -/
elab "#refute_verdicts " ids:ident+ : command => do
  let lines ← ids.mapM fun id => liftTermElabM do
    let r ← refuteFirst (← realizeGlobalConstNoOverloadWithInfo id) { cases := 200 }
    return s!"{r.verdict} {id.getId}"
  logInfo ("\n".intercalate lines.toList)

/--
info: statement-false subtraction
statement-false premise
statement-false guarded
statement-false functions
statement-false either
statement-false unfolded
statement-false boxes
statement-false constrained
statement-false probed
statement-false modelled
statement-false hooked
statement-false beside
statement-false heap
statement-false words
no-counterexample reverse
partly-tested half
partly-tested inner
partly-tested unprinted
partly-tested unprintedFunctions
untested rare
untested side
statement-false landed
false-until-data awaited
untested unseen
-/
#guard_msgs in
#refute_verdicts subtraction premise guarded functions either unfolded boxes constrained probed
  modelled hooked beside heap words reverse half inner unprinted
  unprintedFunctions rare side landed awaited unseen

/-- Two conjuncts, tested as one. -/
def kept : Prop := 1 = 1 ∧ 2 = 2
/-- info: parts 2 -/
#guard_msgs in #refute_parts kept
instance : Whole kept := ⟨⟩
/-- info: parts 1 -/
#guard_msgs in #refute_parts kept

end Solidity.Tools.RefuteFirst.SelfTest
