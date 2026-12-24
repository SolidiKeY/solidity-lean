import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own

/-! Lowered loops without clauses: the condition's hoist, then the body. -/

namespace Solidity.ElabAgree.StmtDecreases

open ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- One stage before the final arm; the clause-free annotation maps to itself. -/
local macro "raw_stage" : tactic => `(tactic|
  first
  | refine Below.known rfl ?_
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     first
     | cases run
     | (obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
        obtain ⟨_, outer, eq⟩ := bind_ok fact
        obtain ⟨_, spec, outer⟩ := bind_ok outer; cases spec
        obtain ⟨_, _, outer⟩ := bind_ok outer; cases outer; cases eq)
     | (obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
        obtain ⟨_, spec, outer⟩ := bind_ok fact; cases spec
        obtain ⟨_, _, outer⟩ := bind_ok outer; cases outer)
     | (have same := keeps_loop _ (fun _ _ => by
          dsimp only
          split <;> first
            | exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
            | exact keeps_bind (keeps_pure _) fun _ => keeps_pure _) _ _ _ _ _ _ _ _ run
        cases same; clear run)))

/-- `while (c) b` after lowering, without an invariant or variant. -/
theorem rawLoop_below (u : Option Nat) (brk : Bool) (c : RawExpr) (b : List RawStmt) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.loop {unwind := u, brk := brk} c b)
        (.loop {unwind := u, brk := brk} c' b) → quiet c' = true ∧
      ∀ r ∈ requests C c', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (body : ∀ s ∈ b, ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.loop {unwind := u, brk := brk} c b))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback C _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | raw_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    have facts := own _ own_recorded
    refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
      fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind ?_ fun _ _ _ _ => ?_
    · refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (hoist_below _ facts.1 sc _ _ facts.2) fun _ _ _ _ => ?_
      exact .const _ _ _ _
    · refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      exact .bind (scope_below _ b sc _ _ body) fun _ _ _ _ => .const _ _ _ _

end Solidity.ElabAgree.StmtDecreases
