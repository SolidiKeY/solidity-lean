import Solidity.Correctness.Elab.ModifiedCallbackClosureV2
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Public

/-! Controls for the modified public triple at unreserved scopes. -/

namespace Solidity.ElabRefine.Controls

open Solidity Semantics ElabV2 ModifiedCallbackClosureV2 Stratified

/-- A functional that observes its own refusal: it answers where the callback
refuses, and refuses where the callback answers. -/
def liar (K : Knot Unit fun _ => Unit) : Knot Unit fun _ => Unit := fun i sc st m =>
  match K i sc st m with
  | .ok _ => .error "answered"
  | .error _ => .ok (((), st), m)

/-- It has no closed knot, so the premise of `close` is not vacuous. -/
theorem liar_open (K : Knot Unit fun _ => Unit) : K ≠ liar K := by
  intro h
  have e := congrFun (congrFun (congrFun (congrFun h ()) { funs := [] }) ([], 0)) {}
  unfold liar at e
  cases hk : K () { funs := [] } ([], 0) {} <;> rw [hk] at e <;> cases e

example : ¬Steps (α := Nat) (fun _ _ => 0) liar := fun h => liar_open _ (close_eq h)

variable [FreshNames] (C : Contract) {sc : ElabScope} (h : Unreserved sc = true)
include h

/-- The recursive callback of an `unchecked` block is the triple's own statement
entry, at the unchecked inner scope; the caller's context is restored, and the
counter, memo and refusals pass through. -/
theorem publicTriple_unchecked (ss : List RawStmt) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (publicTriple C).statement (.unchecked ss) sc (Γ, n) memo = (do
      let prepared ← uncheckStmts ss
      let ((out, final), finalMemo) ← elabStmtsPWith C (publicTriple C).statement prepared
        { sc with unchecked := true, top := false } (Γ, n) memo
      pure ((out, (Γ, final.2)), finalMemo)) := by
  rw [publicTriple_statement h]
  dsimp only [UncheckedPublicEntryV2.step]
  rw [UncheckedPublicEntryV2.statementWith_unchecked, UncheckedPublicEntryV2.unchecked_run]

/-- The empty block answers, from every state and memo. -/
example (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (publicTriple C).statement (.unchecked []) sc (Γ, n) memo = .ok (([], (Γ, n)), memo) := by
  rw [publicTriple_unchecked C h]; simp only [uncheckStmts]; rfl

/-- A refusal of the preprocessing is the triple's refusal. -/
example (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (publicTriple C).statement (.unchecked [.checked .checking []]) sc (Γ, n) memo =
      .error "`checked { … }` inside `unchecked { … }`: its operations wrap there" := by
  rw [publicTriple_unchecked C h]; simp only [uncheckStmts]; rfl

/-- The replaced arm: the guarded negation is the callback-free leaf. -/
example (hu : sc.unchecked = true) (w n : Nat) (ws : List (String × Nat)) (memo : CallMemo) :
    (publicTriple C).statement (.assign (.name "x") (.unop .neg (.name "x"))) sc
        ([("x", .val .int w ws)], n) memo =
      negationLeaf C w "x" "x" sc ([("x", .val .int w ws)], n) memo := by
  rw [publicTriple_statement h]
  exact selected_statement C _ _ "x" "x" w w n ws ws sc memo hu rfl rfl

/-- The unmatched one: outside `unchecked` the same statement is the original arm. -/
example (hu : sc.unchecked = false) (w n : Nat) (ws : List (String × Nat)) (memo : CallMemo) :
    (publicTriple C).statement (.assign (.name "x") (.unop .neg (.name "x"))) sc
        ([("x", .val .int w ws)], n) memo =
      knotF C (closedKnot C) (.stmt (.assign (.name "x") (.unop .neg (.name "x")))) sc
        ([("x", .val .int w ws)], n) memo := by
  refine (congrFun (congrFun (closedKnot_eq C (.stmt _) h) _) memo).trans ?_
  change (if sc.unchecked = true then _ else _ : ElabM _) sc _ memo = _
  rw [hu]; rfl

/-- The expression entry answers a name with itself. -/
example (x : String) (st : ECtx × Nat) (memo : CallMemo) :
    (publicTriple C).hoistCall (.name x) sc st memo = .ok ((([], .name x), st), memo) := by
  refine (congrFun (congrFun (closedKnot_eq C (.hoist _) h) st) memo).trans ?_
  dsimp only [modifiedKnotF, knotF]
  unfold hoistWith
  rfl

/-- The call entry passes on a refusal of its own arm. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    (publicTriple C).callRet callValueName [] none 256 true false false false sc st memo =
      .error "internal: a call through a value with no callee" := by
  refine (congrFun (congrFun (closedKnot_eq C (.callRet ..) h) st) memo).trans ?_
  dsimp only [modifiedKnotF, knotF]
  unfold elabCallRetWith elabCallRetCore
  rfl

omit h in
/-- Where a function bears the reserved name the triple refuses every query: the
equation is not claimed there. -/
example (hr : Unreserved sc = false) (s : RawStmt) (st : ECtx × Nat) (memo : CallMemo) :
    (publicTriple C).statement s sc st memo = .error reservedName := by
  refine (congrFun (congrFun (congrFun (congrFun (close_eq (guarded_steps C)) (.stmt s)) sc)
    st) memo).trans ?_
  unfold guarded; rw [hr]; rfl

end Solidity.ElabRefine.Controls
