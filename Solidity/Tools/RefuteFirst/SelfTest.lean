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
/-- `∃` is a gap, its neighbour is still tested. -/
def beside : Prop := (∃ n : Nat, n > 3) ∧ ∀ xs : List Nat, xs.length ≤ 1
/-- A random heap. -/
def heap : Prop := ∀ (H : HTy) (_ : Heap H), H.length ≤ 2
/-- Words wrap. -/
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
statement-false beside
statement-false heap
statement-false words
no-counterexample reverse
partly-tested half
partly-tested inner
untested rare
untested side
statement-false landed
untested unseen
-/
#guard_msgs in
#refute_verdicts subtraction premise guarded functions beside heap words reverse half inner rare side landed unseen

end Solidity.Tools.RefuteFirst.SelfTest
