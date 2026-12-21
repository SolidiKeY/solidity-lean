import Lean.Expr
import Solidity.AST
import Init.Data.Array.Find
import Std.Data.DHashMap.Lemmas

/-! Kernel-checked representation laws and compiled v2 memo regressions.
These checks concern retained entries and operation agreement, not the original
quoters' correctness or any external EVM execution. -/
namespace Solidity.Examples.Syntax.QuoteMemoV2

open Solidity.QMemoV2

/-- Agreement holds even when body comparison identifies every pair. -/
example {Body : Type} (b : Body) (hs : List Name) (k : Lean.Expr)
    (q : QMemoV2 Body) :
    lookup (fun _ _ => true) b hs k q = lookupImpl (fun _ _ => true) b hs k q :=
  lookup_eq_lookupImpl _ _ _ _ _

/-- Insertion preserves every entry, with no validity premise. -/
example {Body : Type} (entry : Entry Body) (q : QMemoV2 Body) :
    (insert entry q).model = q.model ++ [entry] := model_insert entry q

private def key : Lean.Expr := .const `context []
private def first : Lean.Expr := .const `first []
private def second : Lean.Expr := .const `second []
private def frames : List Name := ["recursiveFrame"]
private def empty : QMemoV2 Nat := {}

/-- Compiled checks pin all key components and oldest-hit semantics. -/
private def checksWith
    (read : (Nat → Nat → Bool) → Nat → List Name → Lean.Expr → QMemoV2 Nat → Option Lean.Expr)
    (write : Entry Nat → QMemoV2 Nat → QMemoV2 Nat)
    (readM : (Nat → Nat → Bool) → Nat → List Name → Lean.Expr → StateM (QMemoV2 Nat) (Option Lean.Expr))
    (writeM : Nat → List Name → Lean.Expr → Lean.Expr → StateM (QMemoV2 Nat) Unit) : List Bool :=
  let one := write (1, frames, key, first) empty
  let two := write (1, frames, key, second) one
  [ (read (· == ·) 1 frames key empty).isNone,
    read (· == ·) 1 frames key one == some first,
    (read (· == ·) 2 frames key one).isNone,
    (read (· == ·) 1 [] key one).isNone,
    (read (· == ·) 1 ["otherFrame"] key one).isNone,
    (read (· == ·) 1 frames (.const `otherContext []) one).isNone,
    read (· == ·) 1 frames key two == some first,
    read (fun _ _ => true) 999 frames key two == some first,
    (read (fun _ _ => false) 1 frames key two).isNone,
    two.entries.size == 2,
    two.entries[1]?.map (fun (_, _, _, e) => e) == some second,
    ((readM (· == ·) 1 frames key : StateM (QMemoV2 Nat) (Option Lean.Expr)).run two).1
      == some first,
    ((writeM 2 frames key second : StateM (QMemoV2 Nat) Unit).run two).2.entries.size == 3,
    (((writeM 2 frames key second : StateM (QMemoV2 Nat) Unit).run two).2.entries[2]?).map
      (fun (b, hs, k, e) => b == 2 && hs == frames && k == key && e == second) == some true,
    read (· == ·) 2 frames key (write (2, frames, key, second) one) == some second ]

/-- Exercise the list reference and explicit array entrypoints independently. -/
private def checks : List Bool :=
  checksWith lookup insert find add ++ checksWith lookupImpl insertImpl findImpl addImpl

/-- info: QMemoV2: 30 compiled checks passed -/
#guard_msgs in
#eval do
  unless checks.all id do
    throw (IO.userError s!"QMemoV2 regression failure: {checks}")
  IO.println s!"QMemoV2: {checks.length} compiled checks passed"

/-- info: 'Solidity.QMemoV2.lookup_eq_lookupImpl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.lookup_eq_lookupImpl

/-- info: 'Solidity.QMemoV2.insert_eq_insertImpl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.insert_eq_insertImpl

/-- info: 'Solidity.QMemoV2.model_insert' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.model_insert

/-- info: 'Solidity.QMemoV2.lookup_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.lookup_insert

/-- info: 'Solidity.QMemoV2.find_eq_findImpl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.find_eq_findImpl

/-- info: 'Solidity.QMemoV2.add_eq_addImpl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.add_eq_addImpl

/-- info: 'Solidity.QMemoV2.find_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.find_run

/-- info: 'Solidity.QMemoV2.add_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.QMemoV2.add_run

end Solidity.Examples.Syntax.QuoteMemoV2
