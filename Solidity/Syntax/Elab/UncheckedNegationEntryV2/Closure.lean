import Solidity.Syntax.Elab.Stmt
import Solidity.Syntax.Elab.UncheckedNegationProducerV2
import Solidity.Syntax.Elab.UncheckedNegationComputationV2

/-! Rank-independent closure of the guarded negation statement endpoint.
This module supplies a functional, not a recursive public entry. -/
namespace Solidity.UncheckedNegationEntryV2

variable [FreshNames]

/-- Keep the frozen two-step direct-self closure under the guarded endpoint. -/
def closedStatement (C : Contract) (rc : ElabRec C) : RawStmt → ElabM (SProg C) :=
  UncheckedNegationProducerV2.statementRaw C
    { rc with elabStmtP := elabStmtPClosedWith C rc }

/-- The fallback is the complete closed action, not an unclosed arm. -/
theorem fallback_eq (C : Contract) (rc : ElabRec C) :
    elabStmtPWith C { rc with elabStmtP := elabStmtPClosedWith C rc } =
      elabStmtPClosedWith C rc :=
  (elabStmtPClosedWith_eq C rc).symm

/-- Caller-written conversions retain all effects and error ordering. -/
theorem closedStatement_cast (C : Contract) (rc : ElabRec C) (l : RawExpr)
    (f : String) (args : List RawExpr) :
    closedStatement C rc (.assign l (.call f args)) =
      elabStmtPClosedWith C rc (.assign l (.call f args)) := by
  rw [closedStatement, UncheckedNegationProducerV2.statementRaw_cast, fallback_eq]

/-- Total dispatch includes the complete state and memo, and every error. -/
theorem closedStatement_dispatch (C : Contract) (rc : ElabRec C) (s : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    closedStatement C rc s sc (Γ,k) memo =
      (match s with
      | .assign (.name d) (.unop .neg (.name a)) =>
        match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
        | some (.val .int n _), some (.val .int _ _) =>
          if sc.unchecked then
            elabStmtPWith C (UncheckedNegationProducerV2.withRawHook C
              { rc with elabStmtP := elabStmtPClosedWith C rc } n d a) s
          else elabStmtPClosedWith C rc s
        | _, _ => elabStmtPClosedWith C rc s
      | _ => elabStmtPClosedWith C rc s) sc (Γ,k) memo := by
  rw [closedStatement, UncheckedNegationProducerV2.statementRaw_dispatch]
  simp only [fallback_eq]
  rfl

/-- The approved raw read/writeback receipt specializes without extra premises. -/
theorem closedStatement_neg (C : Contract) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n k : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    closedStatement C rc (.assign (.name d) (.unop .neg (.name a))) sc (Γ,k) memo =
      UncheckedNegationProducerV2.produceRaw C
        { rc with elabStmtP := elabStmtPClosedWith C rc } n d a sc (Γ,k) memo :=
  UncheckedNegationProducerV2.statementRaw_run C _ Γ d a m n k rd ra sc memo unc hd ha

/-- Every successful numeric cast returns a name, for arbitrary widths and
complete input states; this does not assert successful or public execution. -/
theorem castCapture_name (C : Contract) (f : String) (e : RawExpr) :
    ElabControlProof.Obs (castCapture C f e) (fun out => ∃ x, out.2 = .name x) := by
  unfold castCapture
  repeat' first
    | (with_reducible apply ElabControlProof.obs_pure; exact ⟨_, rfl⟩)
    | (with_reducible exact ElabControlProof.obs_throw)
    | (with_reducible apply ElabControlProof.obs_any; intro value)
    | split

private theorem assign_self_independent (C : Contract) (rc : ElabRec C)
    (f : RawStmt → ElabM (SProg C)) (l e : RawExpr) :
    elabStmt1With C {rc with elabStmtP := f} (.assign l e) =
      elabStmt1With C rc (.assign l e) := by
  cases e <;> unfold elabStmt1With <;> rfl

private theorem assignRaw_self_independent (C : Contract) (rc : ElabRec C)
    (f : RawStmt → ElabM (SProg C)) (d r : String) :
    UncheckedNegationProducerV2.assignRaw C {rc with elabStmtP := f} d r =
      UncheckedNegationProducerV2.assignRaw C rc d r := by
  simp only [UncheckedNegationProducerV2.assignRaw,
    UncheckedNegationComputationV2.assignRaw, assign_self_independent]

private theorem assignCaptured_self_independent (C : Contract) (rc : ElabRec C)
    (f : RawStmt → ElabM (SProg C)) (d : String) (e : RawExpr) :
    UncheckedNegationProducerV2.assignCapturedRaw C {rc with elabStmtP := f} d e =
      UncheckedNegationProducerV2.assignCapturedRaw C rc d e := by
  cases e <;> simp only [UncheckedNegationProducerV2.assignCapturedRaw,
    UncheckedNegationComputationV2.assignCapturedRaw, assignRaw_self_independent,
    UncheckedNegationComputationV2.assignRaw, assign_self_independent]

private theorem produceRaw_self_independent (C : Contract) (rc : ElabRec C)
    (f : RawStmt → ElabM (SProg C)) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.produceRaw C {rc with elabStmtP := f} n d a =
      UncheckedNegationProducerV2.produceRaw C rc n d a := by
  have lower (e : RawExpr) :
      UncheckedNegationComputationV2.assignCapturedRaw C {rc with elabStmtP := f} d e =
        UncheckedNegationComputationV2.assignCapturedRaw C rc d e := by
    cases e <;> simp only [UncheckedNegationComputationV2.assignCapturedRaw,
      UncheckedNegationComputationV2.assignRaw, assign_self_independent]
  simp only [UncheckedNegationProducerV2.produceRaw,
    UncheckedNegationComputationV2.produceRaw, assignCaptured_self_independent, lower]

attribute [local irreducible] elabStmtPWith

private theorem closedStatement_self_congr (C : Contract) (rc base : ElabRec C) :
    elabStmtPWith C {base with elabStmtP := closedStatement C rc} =
      elabStmtPWith C {base with elabStmtP := elabStmtPClosedWith C rc} := by
  apply elabStmtPWith_self_congr <;> intros <;> funext sc st memo
  all_goals rcases st with ⟨Γ,k⟩; rw [closedStatement_dispatch]

private theorem hook_self (C : Contract) (rc : ElabRec C)
    (f : RawStmt → ElabM (SProg C)) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.withRawHook C {rc with elabStmtP := f} n d a =
      {UncheckedNegationProducerV2.withRawHook C rc n d a with elabStmtP := f} := by
  have lowerAssign (e : RawExpr) :
      UncheckedNegationComputationV2.assignCapturedRaw C {rc with elabStmtP := f} d e =
        UncheckedNegationComputationV2.assignCapturedRaw C rc d e := by
    cases e <;> simp only [UncheckedNegationComputationV2.assignCapturedRaw,
      UncheckedNegationComputationV2.assignRaw, assign_self_independent]
  have lower :
      UncheckedNegationComputationV2.produceRaw C {rc with elabStmtP := f} n d a =
        UncheckedNegationComputationV2.produceRaw C rc n d a := by
    simp only [UncheckedNegationComputationV2.produceRaw, lowerAssign]
  simp only [UncheckedNegationProducerV2.withRawHook,
    UncheckedNegationComputationV2.withRawHook, produceRaw_self_independent, lower]

private theorem hook_self_congr (C : Contract) (rc : ElabRec C)
    (n : Nat) (d a : String) :
    elabStmtPWith C (UncheckedNegationProducerV2.withRawHook C
      {rc with elabStmtP := closedStatement C rc} n d a) =
    elabStmtPWith C (UncheckedNegationProducerV2.withRawHook C
      {rc with elabStmtP := elabStmtPClosedWith C rc} n d a) := by
  rw [hook_self C rc (closedStatement C rc) n d a,
    hook_self C rc (elabStmtPClosedWith C rc) n d a]
  exact closedStatement_self_congr C rc (UncheckedNegationProducerV2.withRawHook C rc n d a)

/-- The guarded endpoint has a closed direct-self callback, with no rank premise. -/
theorem closedStatement_eq (C : Contract) (rc : ElabRec C) :
    closedStatement C rc = UncheckedNegationProducerV2.statementRaw C
      { rc with elabStmtP := closedStatement C rc } := by
  have hp : elabStmtPWith C {rc with elabStmtP := closedStatement C rc} =
      elabStmtPClosedWith C rc :=
    (closedStatement_self_congr C rc rc).trans (fallback_eq C rc)
  funext s sc st memo
  rcases st with ⟨Γ,k⟩
  rw [closedStatement_dispatch, UncheckedNegationProducerV2.statementRaw_dispatch]
  simp only [hp, hook_self_congr]
  rfl

/-- Assemble every helper from the supplied statement callback. -/
def callbacks (C : Contract)
    (h : RawExpr → ElabM (SProg C × RawExpr))
    (s : RawStmt → ElabM (SProg C))
    (r : (f : String) → (args : List RawExpr) → (res : Option (Var × PrimTy)) →
      Nat → Bool → Bool → Bool → Bool →
      ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy))) :
    ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C (hoistWithCallbacks C h s r) s r)
    (panicProducerWithCallbacks C s r)

/-- Branches route through the supplied statement callback. -/
theorem callbacks_branch (C : Contract) (h s r) :
    (callbacks C h s r).elabBranch = elabBranchWith C s := rfl

/-- Statement lists route through the supplied statement callback. -/
theorem callbacks_stmts (C : Contract) (h s r) :
    (callbacks C h s r).elabStmtsP = elabStmtsPWith C s := rfl

/-- Scope placement routes through the supplied statement callback. -/
theorem callbacks_scope (C : Contract) (h s r) :
    (callbacks C h s r).elabScope = elabScopeWith C (elabBranchWith C s) := rfl

attribute [local irreducible] fnDispatchWith fnMemoryDispatchWith

/-- Function dispatch uses the panic producer rebuilt from the same callbacks. -/
theorem callbacks_dispatch (C : Contract) (h s r) :
    (callbacks C h s r).fnDispatch = fnDispatchWith C (panicProducerWithCallbacks C s r) := rfl

/-- Memory dispatch also uses the supplied statement callback. -/
theorem callbacks_memoryDispatch (C : Contract) (h s r) :
    (callbacks C h s r).fnMemoryDispatch =
      fnMemoryDispatchWith C (panicProducerWithCallbacks C s r) := rfl

/-- Panic statement lists preserve the supplied callback. -/
theorem panic_stmts (C : Contract) (s r) :
    (panicProducerWithCallbacks C s r).elabStmtsP = elabStmtsPWith C s := rfl

/-- Panic branch placement preserves the supplied callback. -/
theorem panic_scope (C : Contract) (s r) :
    (panicProducerWithCallbacks C s r).elabScope =
      elabScopeWith C (elabBranchWith C s) := rfl

/-- Panic call returns use the supplied recursive call entry. -/
theorem panic_call (C : Contract) (s r) :
    (panicProducerWithCallbacks C s r).elabCallRet = r := rfl

private theorem arm_unchecked (C : Contract) (rc : ElabRec C) (ss : List RawStmt) :
    elabStmt1With C rc (.unchecked ss) = (do
      let body ← ElabM.lift (uncheckStmts ss)
      withReader (fun sc => {sc with unchecked := true}) (rc.elabBranch body)) := rfl

/-- Actual unchecked-arm preprocessing, including scope exit and all errors. -/
theorem callbacks_unchecked (C : Contract) (h s r) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    elabStmt1With C (callbacks C h s r) (.unchecked ss) sc (Γ,k) memo = (do
      let body ← uncheckStmts ss
      let ((p,(_,finalCounter)),finalMemo) ←
        elabStmtsPWith C s body {sc with unchecked := true, top := false} (Γ,k) memo
      pure ((p,(Γ,finalCounter)),finalMemo)) := by
  rw [arm_unchecked, callbacks_branch]
  cases hb : uncheckStmts ss <;> rfl

#print axioms castCapture_name
#print axioms closedStatement_eq
#print axioms closedStatement_dispatch
#print axioms callbacks_unchecked

end Solidity.UncheckedNegationEntryV2
