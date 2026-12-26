import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own

/-! Source loops: production lowers the preprocessed loop, then elaborates the
lowered statements at the same reader. -/

namespace Solidity.ElabAgree.StmtDecreases

open ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The loops of the source language, which production lowers first. -/
def sourceLoop : RawStmt → Bool
  | .whileLoop .. | .forLoop .. | .doWhile .. => true
  | _ => false

/-- `s'` is the loop `s` after the passes that precede its lowering. -/
def LoopPrepared (C : Contract) [FreshNames] (sc : ElabScope) (Γ : ECtx) (s s' : RawStmt) : Prop :=
  ∃ s₁ s₂, s.mapExprsM (RawExpr.orderNamed sc.funs) = .ok s₁ ∧
    s₁.mapExprsM (fnPure C Γ) = .ok s₂ ∧ bytesStmt C Γ s₂ = .ok s'

/-- `ss` is the outcome of a run of the loop lowering on `s`, from any fresh names. -/
def Lowers [FreshNames] (sc : ElabScope) (s : RawStmt) (ss : List RawStmt) : Prop :=
  ∃ st memo st' memo', lowerLoops none [s] sc st memo = .ok ((ss, st'), memo')

/-- A stage before the lowering: a known value, or a rewriting pass. -/
local macro "loop_stage" : tactic => `(tactic|
  first
  | refine Below.known rfl ?_
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     first
     | cases run
     | (obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
        obtain ⟨_, outer, eq⟩ := bind_ok fact
        repeat (obtain ⟨_, _, outer⟩ := bind_ok outer)
        cases outer; cases eq)
     | (obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
        have outer := fact
        repeat (obtain ⟨_, _, outer⟩ := bind_ok outer)
        cases outer)))

/-- A source loop: the lowered loop's statements. -/
theorem sourceLoop_below (s : RawStmt) (source : sourceLoop s = true) (sc st memo)
    (body : ∀ s' ss, LoopPrepared C sc st.1 s s' →
      Lowers sc s' ss → ∀ t ∈ ss, ∀ st memo, B ⟨.stmt t, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt s)) sc st memo := by
  cases s <;> simp only [sourceLoop, Bool.false_eq_true] at source
  all_goals
    refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
    unfold elabStmtPWith
    repeat' first
      | loop_stage
      | (refine Below.ite (fun test => ?_) (fun test => ?_) <;>
           first | (cases test; done) | exact absurd rfl test | skip)
  all_goals
    refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
    exact .bind (stmts_below _ _ _ _ (body _ _
      ⟨_, _, by assumption, by assumption, by assumption⟩ ⟨_, _, _, _, run⟩)) fun _ _ _ _ =>
        .const _ _ _ _

end Solidity.ElabAgree.StmtDecreases
