import Solidity.Calculus.SpecPredicates.Lemmas
import Solidity.Calculus.SpecPredicates.Print
import Solidity.Calculus.Sound
import Solidity.Calculus.SurfaceNotation

/-!
# Predicates, a two-state predicate and a lemma at work

Over `StandardExample` (`uint total; uint owner; …`):

```
predicate isOwner(uint a) { a == owner }
predicate mayAct(uint a) { isOwner(a) && total == owner }
twostate predicate kept() { total == old(total) }
predicate alone(uint a) { forall uint b; isOwner(b) -> b == a }
lemma mayActOwner(uint a) requires mayAct(a) ensures isOwner(a)
```
-/

namespace Solidity.Examples.SpecPredicates.Owner

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred

local instance : InContract := ⟨StandardExample⟩

abbrev E := StandardExample

/-- `r` read in the storage `s`. -/
def rootAt {Γ : Ctx} (r : Name) (h : E.rootType r = some (.prim .uint)) (s : Tm E Γ .st) :
    Tm E Γ (.val .uint) := .app2 .find s (.app0 (.root r h))

def lit {Γ : Ctx} (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) :
    Tm E Γ (.val .uint) := .app0 (.lit ⟨n, h⟩)

/-- `predicate isOwner(uint a) { a == owner }` -/
def isOwner : Pred E [.val .uint] :=
  ⟨"isOwner", .eq (.pvV .here) (rootAt "owner" rfl (.app0 .storage))⟩

/-- `predicate mayAct(uint a) { isOwner(a) && total == owner }` -/
def mayAct : Pred E [.val .uint] :=
  ⟨"mayAct", .and dl{ pred isOwner(args![.val (.pvV .here)]) }
    (.eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.app0 .storage)))⟩

/-- `twostate predicate kept() { total == old(total) }` -/
def kept : Pred₂ E [] :=
  ⟨"kept", .eq (rootAt "total" rfl (.app0 .storage)) (rootAt "total" rfl (.pvS (.there .here)))⟩

/-- `predicate alone(uint a) { forall uint b; isOwner(b) -> b == a }` -/
def alone : Pred E [.val .uint] :=
  ⟨"alone", .all (.user "b") .uint (.imp dl{ pred isOwner(args![.val (.pvV .here)]) }
    (.eq (.pvV .here) (.pvV (.there .here))))⟩

/-! ## Unfolding and folding -/

/-- `mayAct(7)` unfolds one step: `isOwner(7)` stays closed. -/
example : (dl{ reveal mayAct under { args := args![.val (lit 7)] } } : Form E []) =
    .and dl{ pred isOwner(args![.val (lit 7)]) }
      (.eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.app0 .storage))) := rfl

/-- `mayAct(7)` as a core formula, both predicates unfolded. -/
example : (dl{ pred mayAct(args![.val (lit 7)]) } : Form E []).toFml =
    .and (.eq (lit 7) (rootAt "owner" rfl (.app0 .storage)))
      (.eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.app0 .storage))) := rfl

def goal₀ : Form E [] := .not dl{ pred mayAct(args![.val (lit 7)]) }

/-- Unfold under the negation, then the predicate in the body, then fold back. -/
example : (goal₀.unfoldAt? [0]).bind (·.foldAt? [0] mayAct ({ args := args![.val (lit 7)] } : Binding E [] _)) =
    some goal₀ := by decide +kernel

/-- Refused: no call at the root, no second part of a negation, and a body
that is `mayAct(7)`'s does not fold to `mayAct(8)` or `isOwner(7)`. -/
example : goal₀.unfoldAt? [] = none ∧ goal₀.unfoldAt? [1] = none ∧
    (goal₀.unfoldAt? [0]).bind (·.foldAt? [0] mayAct ({ args := args![.val (lit 8)] } : Binding E [] _)) = none ∧
    (goal₀.unfoldAt? [0]).bind (·.foldAt? [0] isOwner ({ args := args![.val (lit 7)] } : Binding E [] _)) = none := by
  decide +kernel

/-! ## No capture -/

/-- `forall uint b; alone(b)` unfolded: the argument `b` is the outer one. -/
example : (Form.all (.user "b") .uint dl{ pred alone(args![.val (.pvV .here)]) } : Form E []).unfoldAt? [0] =
    some (.all (.user "b") .uint (.all (.user "b") .uint
      (.imp dl{ pred isOwner(args![.val (.pvV .here)]) }
        (.eq (.pvV .here) (.pvV (.there .here)))))) := by decide +kernel

/-! ## The state a call reads -/

/-- `kept()` between a storage snapshot and now: `\old(total)` reads the
snapshot, `total` the current storage. -/
example : ((kept.call₂ (.old (.there .here) .here) .now .nil : Form E Olds)).toFml =
    .eq (rootAt "total" rfl (.app0 .storage)) (rootAt "total" rfl (.pvS (.there .here))) := rfl

/-- `\old(isOwner(total))`: the body and the argument read the snapshot, the
call closed. -/
example : (dl{ pred isOwner(args![.val (rootAt "total" rfl (.app0 .storage))]) } : Form E Olds).inst
      (.old (.there .here) .here) =
    dl{ pred isOwner(args![.val (rootAt "total" rfl (.pvS (.there .here)))]) @
      .pvS (.there .here), .oldNet .here } := rfl

/-- `isOwner(total)` at the snapshot: the body reads it, the argument is
today's `total`. -/
example : (dl{ pred isOwner(args![.val (rootAt "total" rfl (.app0 .storage))]) at
      .old (.there .here) .here } : Form E Olds).toFml =
    .eq (rootAt "total" rfl (.app0 .storage)) (rootAt "owner" rfl (.pvS (.there .here))) := rfl

/-- What a body reads at another state goes there too: an array's index takes
the bound storage (it checks the length there), `net` the bound ledger. -/
example {Γ : Ctx} (s : Idx Γ .old) (n : Idx Γ .oldNet) (a : Tm E Γ (.val .uint)) :
    instTm (Binding.mk (.pvS s) (.oldNet n) args![.val a] : Binding E Γ [.val .uint])
      (.app1 .net (.pvV .here)) = .netOf n a ∧
    instTm (Binding.mk (.pvS s) (.oldNet n) args![.val a] : Binding E Γ [.val .uint])
      (.app2 (.at (.arr .dyn)) (.app0 (.root "values" (T := .ref (.array (.prim .uint))) rfl))
        (.pvV .here)) =
      .app3 (.atIn (.arr .dyn)) (.pvS s) (.app0 (.root "values" rfl)) a := ⟨rfl, rfl⟩

/-! ## Proofs with the predicate closed -/

/-- For every predicate `P`, `∀ uint y; P(7) → [ y = 1; ] P(7)`: the write to
a local goes into the call's binding, which does not name it.  Nothing is
known of `P`'s body, so it cannot have been unfolded. -/
theorem keepsAny (P : Pred E [.val .uint]) :
    Fml.Valid dl![.box]{ ∀ uint y; ‹(dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]).toFml› →
      ⟨[ y = 1; ]⟩ ‹(dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]).toFml› } := by
  refine Proves.fmlValid (R := .all) (.allIntro (.intro (.update rfl (.closeHolds ?_ ?_))))
  · intro σ v h
    refine applyOnPred (η := { args := args![.val (lit 1)] }) rfl
      (dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]) _ ?_
    exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `save(storage, total, 5)`. -/
def saved : Tm E [] .st :=
  .app3 .save (.app0 .storage) (.app0 (.root "total" rfl)) (.app1 .sval (lit 5))

/-- A storage write goes into the call's binding, the call closed: `P(7)`
after `total = 5;` is `P(7)` read in the storage written.  -/
theorem afterWrite (P : Pred E [.val .uint]) :
    Fml.Valid (.imp
      (dl{ pred P(args![.val (lit 7)]) @ saved, .net } : Form E []).toFml
      dl![.box]{ ⟨[ total = 5; ]⟩ ‹(dl{ pred P(args![.val (lit 7)]) } : Form E []).toFml› }) := by
  refine Proves.fmlValid (R := .all) (.intro (.update rfl (.closeHolds ?_ ?_)))
  · intro σ h
    refine applyOnPred (η := { st := saved, args := args![] }) rfl
      (dl{ pred P(args![.val (lit 7)]) } : Form E []) σ ?_
    exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-! ## A lemma -/

/-- `lemma mayActOwner(uint a) requires mayAct(a) ensures isOwner(a)`: proved
by one unfolding, `isOwner` closed. -/
def mayActOwner : Lemma E [.val .uint] where
  name := "mayActOwner"
  requires := dl{ pred mayAct(args![.val (.pvV .here)]) }
  ensures := dl{ pred isOwner(args![.val (.pvV .here)]) }
  proved σ h := ((mayAct.holds_unfold _ σ).1 h).1

/-- `mayAct(7) → isOwner(7)` by the lemma, both predicates closed. -/
theorem byLemma : Fml.Valid (.imp (dl{ pred mayAct(args![.val (lit 7)]) } : Form E []).toFml
    (dl{ pred isOwner(args![.val (lit 7)]) } : Form E []).toFml) :=
  useLemma (Γ := []) mayActOwner { args := args![.val (lit 7)] } (.pre .nil _) _
    (by intro σ _; exact (Binding.holds_returnsF _ σ).2 (Binding.returnsB_binds rfl σ))
    (by intro _ h; exact h) (by intro _ _ h; exact h)

/-- `values[0]`, which reverts on an empty array. -/
def value₀ : Tm E [] (.val .uint) :=
  .app2 .find (.app0 .storage)
    (.app2 (.at (.arr .dyn)) (.app0 (.root "values" (T := .ref (.array (.prim .uint))) rfl)) (lit 0))

/-- `mayAct(values[0]) → isOwner(values[0])`: the lemma owes that `values[0]`
returns, here from an assumption. -/
example : Fml.Valid (.imp (Binding.returnsF { args := args![.val value₀] })
    (.imp (dl{ pred mayAct(args![.val value₀]) } : Form E []).toFml
      (dl{ pred isOwner(args![.val value₀]) } : Form E []).toFml)) :=
  useLemma (Γ := []) mayActOwner { args := args![.val value₀] } (.pre (.pre .nil _) _) _
    (by intro _ h _; exact h) (by intro _ _ h; exact h) (by intro _ _ _ h; exact h)

/-- `isOwner(a) && isOwner(a) ⇝ isOwner(a)` at `a = total`, under a negation,
`isOwner` closed. -/
example : SpecTaclet E (Γ := [])
    (.not (.and dl{ pred isOwner(args![.val (rootAt "total" rfl (.app0 .storage))]) }
      dl{ pred isOwner(args![.val (rootAt "total" rfl (.app0 .storage))]) }))
    (.not dl{ pred isOwner(args![.val (rootAt "total" rfl (.app0 .storage))]) }) :=
  .lemmaRewrite (.not .here)
    (.and dl{ pred isOwner(args![.val (.pvV .here)]) } dl{ pred isOwner(args![.val (.pvV .here)]) })
    dl{ pred isOwner(args![.val (.pvV .here)]) }
    { args := args![.val (rootAt "total" rfl (.app0 .storage))] }
    (fun _ => ⟨And.left, fun h => ⟨h, h⟩⟩)
    (fun _ => ⟨_, _, (_, ()), rfl, rfl, rfl, trivial⟩)

end Solidity.Examples.SpecPredicates.Owner
