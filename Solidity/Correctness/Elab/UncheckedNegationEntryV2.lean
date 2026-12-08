import Solidity.Syntax.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Elab.KnotStable.StmtConditional

/-! Full-action routes for the additive functional. These are not equations
for a recursive public fixed point, whose construction remains separate. -/
namespace Solidity.UncheckedNegationEntryV2
variable [FreshNames]

/-- The installed final field satisfies the frozen closed final-arm equation. -/
theorem recursiveCallbacks_final (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt) :
    (recursiveCallbacks C k).elabStmt1 s =
      elabStmt1With C (recursiveCallbacks C k) s :=
  ElabAgree.StmtConditional.statementFinal_eq C k s

/-- The installed preparation field uses the actual hoisting arm. -/
theorem recursiveCallbacks_prepare (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt) :
    (recursiveCallbacks C k).hoistStmt s =
      hoistStmtWith C (recursiveCallbacks C k) s :=
  ElabAgree.StmtConditional.statementPrepare_eq C k s

/-- The entire closed unchecked statement reaches actual preprocessing and
branch execution, including errors, scope restoration, final counter and memo. -/
theorem functional_unchecked (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    functional C k (.stmt (.unchecked ss)) sc (Γ,n) memo = (do
      let body ← uncheckStmts ss
      let ((p,(_,finalCounter)),finalMemo) ←
        elabStmtsPWith C (fun t => k (.stmt t)) body
          {sc with unchecked := true, top := false} (Γ,n) memo
      pure ((p,(Γ,finalCounter)),finalMemo)) := by
  change closedStatement C (recursiveCallbacks C k) (.unchecked ss) sc (Γ,n) memo = _
  rw [closedStatement_dispatch]
  change knotF C k (.stmt (.unchecked ss)) sc (Γ,n) memo = _
  rw [ElabAgree.StmtConditional.knotF_unchecked]
  cases uncheckStmts ss <;> rfl

#print axioms functional_unchecked
end Solidity.UncheckedNegationEntryV2
