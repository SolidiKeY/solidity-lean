import Solidity.Correctness.Elab.StmtCongruence

/-! Instantiated statement agreement, capture order, failure boundaries, and
the measure cut as the consumer of the argument-local congruences. -/
namespace Solidity.Examples.ElabTotal.StmtCongruence
open Solidity ElabAgree
variable (C : Contract) [FreshNames]

private def guarded (rc : ElabRec C) : ElabRec C :=
  { rc with hoist := fun e => do
      if (← read).unchecked then rc.hoist e else throw "outside unchecked scope" }

/-- The replacement hoister may differ at other scopes. The generic theorem
still transports every statement's complete run at this unchecked scope. -/
example (rc : ElabRec C) (sc : ElabScope) (hsc : sc.unchecked = true) (s : RawStmt) :
    Agree sc (hoistStmtWith C rc s) (hoistStmtWith C (guarded C rc) s) := by
  apply hoistStmtWith_agree
  · intro e st m
    change rc.hoist e sc st m =
      (if sc.unchecked = true then rc.hoist e else throw "outside unchecked scope") sc st m
    rw [if_pos hsc]
  all_goals intros; exact agree_refl _ _

private def capture (_ : RawExpr) : ElabM (SProg C × RawExpr) := do
  let x ← freshCapture "se"
  pure ([], .name (toString x))

/-- `l = b.push()` captures the receiver before the assignment target. -/
example (rc : ElabRec C) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (l b : RawExpr) :
    hoistStmtWith C {rc with hoist := capture C} (.assignPush l b) sc st m =
      .ok ((([], .assignPush (.name (toString (Var.fresh "se" (st.2 + 1))))
        (.name (toString (Var.fresh "se" st.2)))), (st.1, st.2 + 2)), m) := by
  rfl

/-- A failed receiver prevents the target from being hoisted. -/
example (rc : ElabRec C) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    hoistStmtWith C {rc with hoist := fun e => match e with
      | .name "receiver" => throw "receiver boundary"
      | _ => throw "target boundary"} (.assignPush (.name "target") (.name "receiver")) sc st m =
      .error "receiver boundary" := by
  rfl

/-! The consumer: a well-founded cut (`ElabMeasure.cut`) is its record below
its level, so each arm runs alike over both once its sites are below. -/
section Cut
open ElabMeasure
variable {α : Type} [WellFoundedRelation α] (μ : ElabMeasure α) (a : α) (r : ElabRec C)

/-- The measure of an invocation. -/
private def level (sc : ElabScope) : Site → α
  | .hoist e => μ.hoist e sc
  | .hoistStmt s => μ.hoistStmt s sc
  | .stmtP s => μ.elabStmtP s sc
  | .stmt1 s => μ.elabStmt1 s sc
  | .stmts ss => μ.elabStmtsP ss sc

omit [FreshNames] in
/-- At an invocation below its level, the cut is the record. -/
private theorem site_cut (sc : ElabScope) (x : Site)
    (h : WellFoundedRelation.rel (level μ sc x) a) : x.Agree C r (cut μ a r) sc := by
  cases x <;> exact fun st m => (congrFun (congrFun ((cutF_run ..).trans (if_pos h)) st) m).symm

/-- `hoistStmt`'s arm is stable under the cut when the hoisted expressions and
the copy of a hoisted `require` reason, at `r`'s own output, are below it. -/
example (sc : ElabScope) (s : RawStmt)
    (h : ∀ x, HoistStmtSite C r sc s x → WellFoundedRelation.rel (level μ sc x) a) :
    Agree sc (hoistStmtWith C r s) (hoistStmtWith C (cut μ a r) s) :=
  hoistStmtWith_agree_at C r (cut μ a r) sc s (fun x hx => site_cut C μ a r sc x (h x hx))
    (fun _ => agree_refl _ _) (fun _ _ => agree_refl _ _) (fun _ => agree_refl _ _)
    (fun _ _ => agree_refl _ _)

/-- `l = b.push()` needs only its two operands below the level. -/
example (sc : ElabScope) (l b : RawExpr) (hl : WellFoundedRelation.rel (μ.hoist l sc) a)
    (hb : WellFoundedRelation.rel (μ.hoist b sc) a) :
    Agree sc (hoistStmtWith C r (.assignPush l b))
      (hoistStmtWith C (cut μ a r) (.assignPush l b)) := by
  apply hoistStmtWith_agree_at
  · intro x hx
    apply site_cut
    cases hx with
    | expr he =>
      simp only [RawStmt.exprs, hoistInner, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl <;> assumption
    | reason _ e => cases e
  all_goals intros; exact agree_refl _ _

/-- The nested recursion of `elabStmtP`: the cut `elabStmt1` runs at what `r`'s
own `hoistStmt` returned, so a bound on that output is enough there. -/
example (sc : ElabScope) (s : RawStmt)
    (h : ∀ x, StmtPSite C r sc s x → WellFoundedRelation.rel (level μ sc x) a) :
    Agree sc (elabStmtPWith C r s) (elabStmtPWith C (cut μ a r) s) :=
  elabStmtPWith_agree_at C r (cut μ a r) sc s fun x hx => site_cut C μ a r sc x (h x hx)

/-- `require(c, m)` reaches the cut `elabStmt1` at `if (c) {} else revert(m)` only. -/
example (sc : ElabScope) (c m : RawExpr)
    (h1 : WellFoundedRelation.rel (μ.elabStmt1 (.ite c [] [.revertReason m]) sc) a)
    (hl : ∀ ss, Out sc (lowerLoops none [.requireReason c m]) ss →
      WellFoundedRelation.rel (μ.elabStmtsP ss sc) a) :
    Agree sc (elabStmt1With C r (.requireReason c m))
      (elabStmt1With C (cut μ a r) (.requireReason c m)) := by
  apply elabStmt1With_agree_at
  · intro x hx
    apply site_cut
    cases hx <;> first | contradiction | exact hl _ ‹_› | (cases ‹_ = _›; exact h1)
  all_goals intros; exact agree_refl _ _
end Cut

end Solidity.Examples.ElabTotal.StmtCongruence
