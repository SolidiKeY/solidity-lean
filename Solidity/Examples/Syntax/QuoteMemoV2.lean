import Solidity.Syntax.QuoteMemoV2

/-! Kernel-checked representation laws and compiled v2 memo regressions.
These checks concern retained entries and operation agreement, not the original
quoters' correctness or any external EVM execution. -/
namespace Solidity.Examples.Syntax.QuoteMemoV2

open Solidity.QMemoV2

/-- Agreement holds even when body comparison identifies every pair. -/
example {Body : Type} (b : Body) (hs : List Lean.Name) (k : Lean.Expr)
    (q : QMemoV2 Body) :
    lookup (fun _ _ => true) b hs k q = lookupImpl (fun _ _ => true) b hs k q :=
  lookup_eq_lookupImpl _ _ _ _ _

/-- Insertion preserves every entry, with no validity premise. -/
example {Body : Type} (entry : Entry Body) (q : QMemoV2 Body) :
    (insert entry q).model = q.model ++ [entry] := model_insert entry q

private def key : Lean.Expr := .const `context []
private def first : Lean.Expr := .const `first []
private def second : Lean.Expr := .const `second []
private def frames : List Lean.Name := [`recursiveFrame]
private def empty : QMemoV2 Nat := {}
private def one := insert (1, frames, key, first) empty
private def two := insert (1, frames, key, second) one

/-- Compiled checks pin all key components and oldest-hit semantics. -/
private def checks : List Bool :=
  [ (lookup (· == ·) 1 frames key empty).isNone,
    lookup (· == ·) 1 frames key one == some first,
    (lookup (· == ·) 2 frames key one).isNone,
    (lookup (· == ·) 1 [] key one).isNone,
    (lookup (· == ·) 1 [`otherFrame] key one).isNone,
    (lookup (· == ·) 1 frames (.const `otherContext []) one).isNone,
    lookup (· == ·) 1 frames key two == some first,
    lookup (fun _ _ => true) 999 frames key two == some first,
    (lookup (fun _ _ => false) 1 frames key two).isNone,
    two.entries.size == 2,
    two.entries[1]?.map (fun (_, _, _, e) => e) == some second,
    ((find (· == ·) 1 frames key : StateM (QMemoV2 Nat) (Option Lean.Expr)).run two).1
      == some first,
    ((add 2 frames key second : StateM (QMemoV2 Nat) Unit).run two).2.entries.size == 3,
    (((add 2 frames key second : StateM (QMemoV2 Nat) Unit).run two).2.entries[2]?).map
      (fun (b, hs, k, e) => b == 2 && hs == frames && k == key && e == second) == some true,
    lookup (· == ·) 2 frames key (insert (2, frames, key, second) one) == some second ]

/-- info: QMemoV2: 15 compiled checks passed -/
#guard_msgs in
#eval do
  unless checks.all id do
    throw (IO.userError s!"QMemoV2 regression failure: {checks}")
  IO.println s!"QMemoV2: {checks.length} compiled checks passed"

end Solidity.Examples.Syntax.QuoteMemoV2
