import Solidity.Correctness.Elab.StmtCongruence

/-! Instantiated statement agreement, capture order, failure boundaries, and
the measure cut over the argument-local congruences (`hoistStmt`'s arm and
`require` in `elabStmt1`'s; `elabStmtP`'s only as a reduction to its sites). -/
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

omit [FreshNames] in
/-- A named modular call's synthetic operand has the same height as the
input statement. A separately hoisted reason fits the generated allocation. -/
example (rc : ElabRec C) (sc : ElabScope) :
    let statement := RawStmt.call (.name "addmod") [.num 7, .num 11, .num 13]
    let modular := Site.hoist (.modular .addmod (.num 7) (.num 11) (.num 13))
    let reason := RawExpr.name "message"
    let allocation := Site.stmts [.declMemory (.named "string") "capture" (some reason)]
    modular.height ≤ ElabV2.stmtHeight statement ∧
      modular.height = ElabV2.stmtHeight statement ∧
      allocation.height ≤ ElabV2.stmtHeight (.requireReason (.bool true) reason) := by
  intro statement modular reason allocation
  let bounded : ElabRec C := {rc with hoist := fun e => pure ([], e)}
  have heightBound (e : RawExpr) (out : SProg C × RawExpr)
      (run : Out sc (bounded.hoist e) out) : ElabCallHeight.height out.2 ≤ ElabCallHeight.height e := by
    obtain ⟨st, memo, st', memo', run⟩ := run
    change Except.ok ((([], e), st), memo) = .ok ((out, st'), memo') at run
    cases run
    exact Nat.le_refl _
  have modularSite : HoistStmtSite C bounded sc statement modular :=
    .expr (List.mem_append_right _ (.tail _ (.head _)))
  have observed : Out sc (bounded.hoist reason) ([], reason) := ⟨([], 0), {}, ([], 0), {}, rfl⟩
  have allocationSite : HoistStmtSite C bounded sc (.requireReason (.bool true) reason) allocation :=
    .reason "capture" rfl observed
  exact ⟨modularSite.height_le C heightBound, rfl, allocationSite.height_le C heightBound⟩

/-! The consumer: a well-founded cut (`ElabMeasure.cut`) is its record below
its level, so each arm runs alike over both once its sites are below. -/
section Cut
open ElabMeasure
variable {α : Type} [WellFoundedRelation α] (μ : ElabMeasure α) (a : α) (r : ElabRec C)

/-- `hoistStmt`'s arm is stable under the cut when its sites are below the
level: at `require(c, m);` these are `c`, `m` and the copy
`string memory x = m';` of what `r`'s own hoister returned for `m`. -/
example (sc : ElabScope) (s : RawStmt)
    (h : ∀ x, HoistStmtSite C r sc s x → WellFoundedRelation.rel (x.level μ sc) a) :
    Agree sc (hoistStmtWith C r s) (hoistStmtWith C (cut μ a r) s) :=
  hoistStmtWith_agree_at C r (cut μ a r) sc s (fun x hx => Site.agree_cut C μ a r sc x (h x hx))
    (fun _ => agree_refl _ _) (fun _ _ => agree_refl _ _) (fun _ => agree_refl _ _)
    (fun _ _ => agree_refl _ _)

/-- `l = b.push()` needs only its two operands below the level. -/
example (sc : ElabScope) (l b : RawExpr) (hl : WellFoundedRelation.rel (μ.hoist l sc) a)
    (hb : WellFoundedRelation.rel (μ.hoist b sc) a) :
    Agree sc (hoistStmtWith C r (.assignPush l b))
      (hoistStmtWith C (cut μ a r) (.assignPush l b)) := by
  apply hoistStmtWith_agree_at
  · intro x hx
    apply Site.agree_cut
    cases hx with
    | expr he =>
      simp only [RawStmt.exprs, hoistInner, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl <;> assumption
    | reason _ e => cases e
  all_goals intros; exact agree_refl _ _

/-- `elabStmtP`'s arm reduced to its sites.  `elabStmt1` is reached only at
what `r`'s own `hoistStmt` returned (the nested recursion of `x = f(a);`), but
`StmtPSite` leaves the rewritten statements unconstrained, so no decreasing
measure meets `h` yet: this is the reduction, not the arm's decrease. -/
example (sc : ElabScope) (s : RawStmt)
    (h : ∀ x, StmtPSite C r sc s x → WellFoundedRelation.rel (x.level μ sc) a) :
    Agree sc (elabStmtPWith C r s) (elabStmtPWith C (cut μ a r) s) :=
  elabStmtPWith_agree_at C r (cut μ a r) sc s fun x hx => Site.agree_cut C μ a r sc x (h x hx)

/-- `require(c, m)` reaches the cut `elabStmt1` at `if (c) {} else revert(m)` only. -/
example (sc : ElabScope) (c m : RawExpr)
    (h1 : WellFoundedRelation.rel (μ.elabStmt1 (.ite c [] [.revertReason m]) sc) a) :
    Agree sc (elabStmt1With C r (.requireReason c m))
      (elabStmt1With C (cut μ a r) (.requireReason c m)) := by
  apply elabStmt1With_agree_at
  · intro x hx
    apply Site.agree_cut
    cases hx <;> first | contradiction | (cases ‹_ = _›; exact h1)
  all_goals intros; exact agree_refl _ _
end Cut

end Solidity.Examples.ElabTotal.StmtCongruence
