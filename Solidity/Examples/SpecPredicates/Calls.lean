import Solidity.Calculus.SpecPredicates.Syntax

/-!
# Predicates and what a call of one stands for

Over `StandardExample` (`uint total; uint owner; uint[] values; …`):

```
predicate isOwner(uint a) { a == owner }
predicate mayAct(uint a) { isOwner(a) && total == owner }
twostate predicate kept() { total == old(total) }
predicate alone(uint a) { forall uint b; isOwner(b) -> b == a }
```
-/

namespace Solidity.Examples.SpecPredicates

open Solidity Solidity.SpecPred

abbrev E := StandardExample

/-- `r` read in the storage `s`. -/
def rootAt {Γ : Ctx} (r : Name) (h : E.rootType r = some (.prim .uint)) (s : Tm E Γ .st) :
    Tm E Γ (.val .uint) := .app2 .find s (.app0 (.root r h))

def lit {Γ : Ctx} (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) :
    Tm E Γ (.val .uint) := .app0 (.lit ⟨n, h⟩)

/-- The arguments `(a)`. -/
abbrev one {Γ : Ctx} (a : Tm E Γ (.val .uint)) : ArgList E Γ [.val .uint] := .cons (.val a) .nil

/-- `predicate isOwner(uint a) { a == owner }` -/
def isOwner : Pred E [.val .uint] :=
  ⟨"isOwner", .eq (.pvV .here) (rootAt "owner" rfl (.app0 .storage))⟩

/-- `predicate mayAct(uint a) { isOwner(a) && total == owner }` -/
def mayAct : Pred E [.val .uint] :=
  ⟨"mayAct", .and (isOwner.call { args := one (.pvV .here) })
    (.eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.app0 .storage)))⟩

/-- `twostate predicate kept() { total == old(total) }` -/
def kept : Pred₂ E [] :=
  ⟨"kept", .eq (rootAt "total" rfl (.app0 .storage)) (rootAt "total" rfl (.pvS (.there .here)))⟩

/-- `predicate alone(uint a) { forall uint b; isOwner(b) -> b == a }` -/
def alone : Pred E [.val .uint] :=
  ⟨"alone", .all (.user "b") .uint (.imp (isOwner.call { args := one (.pvV .here) })
    (.eq (.pvV .here) (.pvV (.there .here))))⟩

/-! ## Unfolding -/

/-- `mayAct(7)` unfolds one step: `isOwner(7)` stays closed. -/
example : mayAct.unfold { args := one (lit (Γ := []) 7) } =
    .and (isOwner.call { args := one (lit 7) })
      (.eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.app0 .storage))) := rfl

/-- `mayAct(7)` as a core formula, both predicates unfolded. -/
example : (mayAct.call { args := one (lit (Γ := []) 7) }).toFml =
    .and (.eq (lit 7) (rootAt "owner" rfl (.app0 .storage)))
      (.eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.app0 .storage))) := rfl

/-- No capture: in `forall uint b; alone(b)` unfolded, the argument `b` is the
outer one. -/
example : (Form.all (.user "b") .uint (alone.unfold { args := one (.pvV .here) }) : Form E []) =
    .all (.user "b") .uint (.all (.user "b") .uint
      (.imp (isOwner.call { args := one (.pvV .here) })
        (.eq (.pvV .here) (.pvV (.there .here))))) := rfl

/-! ## The state a call reads -/

/-- `kept()` between a storage snapshot and now: `\old(total)` reads the
snapshot, `total` the current storage. -/
example : (kept.call₂ (.old (.there .here) .here) .now .nil : Form E Olds).toFml =
    .eq (rootAt "total" rfl (.app0 .storage)) (rootAt "total" rfl (.pvS (.there .here))) := rfl

/-- `\old(isOwner(total))`: the body and the argument read the snapshot, the
call closed. -/
example : (isOwner.call { args := one (rootAt "total" rfl (.app0 .storage)) } : Form E Olds).inst
      (.old (.there .here) .here) =
    isOwner.call ⟨.pvS (.there .here), .oldNet .here,
      one (rootAt "total" rfl (.pvS (.there .here)))⟩ := rfl

/-- `isOwner(total)` at the snapshot: the body reads it, the argument is
today's `total`. -/
example : (isOwner.callAt (.old (.there .here) .here)
      (one (rootAt "total" rfl (.app0 .storage))) : Form E Olds).toFml =
    .eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.pvS (.there .here))) := rfl

/-- What a body reads at another state goes there too: an array's index takes
the bound storage (it checks the length there), `net` the bound ledger. -/
example {Γ : Ctx} (s : Idx Γ .old) (n : Idx Γ .oldNet) (a : Tm E Γ (.val .uint)) :
    instTm (⟨.pvS s, .oldNet n, one a⟩ : Binding E Γ [.val .uint]) (.app1 .net (.pvV .here)) =
      .netOf n a ∧
    instTm (⟨.pvS s, .oldNet n, one a⟩ : Binding E Γ [.val .uint])
      (.app2 (.at (.arr .dyn)) (.app0 (.root "values" (T := .ref (.array (.prim .uint))) rfl))
        (.pvV .here)) =
      .app3 (.atIn (.arr .dyn)) (.pvS s) (.app0 (.root "values" rfl)) a := ⟨rfl, rfl⟩

end Solidity.Examples.SpecPredicates
