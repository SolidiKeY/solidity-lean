import Solidity.Correctness.Elab.UncheckedNegationEntryV2

/-! Symbolic controls for the additive functional boundary; no recursive public
entry, Source simulation, or external runtime acceptance is claimed. -/
namespace Solidity.UncheckedNegationEntryV2.Controls
open Solidity.UncheckedNegationEntryV2
variable [FreshNames] (C : Contract)

-- The reviewable API includes every callback route and complete dispatch law.
#check closedStatement_eq
#check closedStatement_dispatch
#check closedStatement_cast
#check closedStatement_neg
#check callbacks_branch
#check callbacks_stmts
#check callbacks_scope
#check callbacks_dispatch
#check callbacks_memoryDispatch
#check panic_stmts
#check panic_scope
#check panic_call
#check callbacks_unchecked
#check functional_stmt
#check functional_hoist
#check functional_call
#check recursiveCallbacks_final
#check recursiveCallbacks_prepare

/-- A preprocessing error propagates through the entire closed statement. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) (err : String)
    (failed : uncheckStmts ss = .error err) :
    functional C k (.stmt (.unchecked ss)) sc (Γ,n) memo = .error err := by
  rw [functional_unchecked, failed]
  rfl

/-- A caller-written conversion preserves the complete closed computation. -/
example (rc : ElabRec C) (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo)
    (l : RawExpr) (f : String) (args : List RawExpr) :
    closedStatement C rc (.assign l (.call f args)) sc (Γ,n) memo =
      elabStmtPClosedWith C rc (.assign l (.call f args)) sc (Γ,n) memo := by
  rw [closedStatement_cast]

/-- Scope exit restores locals while retaining the returned counter and memo. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss body : List RawStmt)
    (sc : ElabScope) (Γ finalΓ : ECtx) (n finalN : Nat) (memo finalMemo : CallMemo)
    (p : SProg C) (lowered : uncheckStmts ss = .ok body)
    (ran : elabStmtsPWith C (fun t => k (.stmt t)) body
      {sc with unchecked := true, top := false} (Γ,n) memo =
        .ok ((p,(finalΓ,finalN)),finalMemo)) :
    functional C k (.stmt (.unchecked ss)) sc (Γ,n) memo =
      .ok ((p,(Γ,finalN)),finalMemo) := by
  rw [functional_unchecked, lowered]
  change (do
    let ((p,(_,finalCounter)),finalMemo) ←
      elabStmtsPWith C (fun t => k (.stmt t)) body
        {sc with unchecked := true, top := false} (Γ,n) memo
    pure ((p,(Γ,finalCounter)),finalMemo)) = _
  rw [ran]
  rfl

end Solidity.UncheckedNegationEntryV2.Controls
