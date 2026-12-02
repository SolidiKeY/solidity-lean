import Solidity.Source.AssumptionV2.Provenance

/-! Local operational edges for an actual closed-family for iteration.
This module supplies loop provenance to the aggregate Source owner. -/
namespace Solidity.Source.AssumptionV2.Traversal

/-- The selected condition and the actual snapshots at its Boolean lookup.
The absent condition performs no evaluation. -/
inductive LoopCondition {E Γ} (ops : ForCalls E) (F : Fr) (path : List Nat)
    (calls : List Decl) (locals : Locals E.layout Γ) (before : State E []) :
    ROptBool E Γ → Bool → Locals E.layout Γ → State E [] → Prop where
  | absent : LoopCondition ops F path calls locals before .none true locals before
  | present (expression : RExpr E Γ .bool) (value : RVal E.layout .bool)
      (next : Locals E.layout Γ) (middle after : State E []) (go : Bool)
      (evaluation : (AM.sub locals (ops.expression F (path ++ [0]) calls expression)).run before =
        (.ok (value, next), middle))
      (lookup : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool go), after)) :
      LoopCondition ops F path calls locals before (.some expression) go next after

/-- A body can reach post/recurrence only by normal restoration or continue.
Break and return have no constructor. -/
inductive LoopBody {E R M u Γ Δ} (ops : ForCalls E) (F : Fr) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) (before : State E []) :
    Locals E.layout Γ → State E [] → Prop where
  | normal (next : Locals E.layout Δ) (restored : Locals E.layout Γ) (middle after : State E [])
      (evaluation : (ops.statement F (path ++ [1]) calls nps ph body locals).run before =
        (.ok (.normal next), middle))
      (restoration : (AM.lift (Solidity.Source.EM.lift (next.restore Γ))).run middle =
        (.ok restored, after)) :
      LoopBody ops F nps ph path calls body locals before restored after
  | continued (next : Locals E.layout Γ) (after : State E [])
      (evaluation : (ops.statement F (path ++ [1]) calls nps ph body locals).run before =
        (.ok (.cont next), after)) :
      LoopBody ops F nps ph path calls body locals before next after

/-- Optional post evaluation retains its actual resulting locals and global state. -/
inductive LoopPost {E Γ} (ops : ForCalls E) (F : Fr) (path : List Nat)
    (calls : List Decl) (locals : Locals E.layout Γ) (before : State E []) :
    ROptExpr E Γ → Locals E.layout Γ → State E [] → Prop where
  | absent : LoopPost ops F path calls locals before .none locals before
  | present {τ} (expression : RExpr E Γ τ) (value : RVal E.layout τ)
      (next : Locals E.layout Γ) (after : State E [])
      (evaluation : (AM.sub locals (ops.expression F (path ++ [2]) calls expression)).run before =
        (.ok (value, next), after)) :
      LoopPost ops F path calls locals before (.some expression) next after

/-- Branch-specific actual loop children. All recursive calls use the predecessor
family, retain execution metadata, and are selected only after their predecessors. -/
inductive LoopEdge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | condition {R M u Γ Δ} (n F known path calls nps ph)
      (expression : RExpr E Γ .bool) (post : ROptExpr E Γ)
      (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) (before : State E []) :
      LoopEdge G program plan
        (Config.of (n+1) (.loop F known path calls nps ph (.some expression) post body locals) before)
        (Config.of n (.expression F known (path ++ [0]) calls expression) (locals, before.2))
  | body {R M u Γ Δ} (n F known path calls nps ph) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
      (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals next : Locals E.layout Γ) (before after : State E [])
      (guard : LoopCondition ((family G program plan n).forCalls known) F path calls locals before cond true next after) :
      LoopEdge G program plan
        (Config.of (n+1) (.loop F known path calls nps ph cond post body locals) before)
        (Config.of n (.statement F known (path ++ [1]) calls nps ph body next) after)
  | post {R M u Γ Δ τ} (n F known path calls nps ph) (cond : ROptBool E Γ)
      (expression : RExpr E Γ τ) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
      (locals guarded next : Locals E.layout Γ) (before middle after : State E [])
      (guard : LoopCondition ((family G program plan n).forCalls known) F path calls locals before cond true guarded middle)
      (progress : LoopBody ((family G program plan n).forCalls known) F nps ph path calls body guarded middle next after) :
      LoopEdge G program plan
        (Config.of (n+1) (.loop F known path calls nps ph cond (.some expression) body locals) before)
        (Config.of n (.expression F known (path ++ [2]) calls expression) (next, after.2))
  | recurrence {R M u Γ Δ} (n F known path calls nps ph) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
      (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals guarded next final : Locals E.layout Γ)
      (before middle after last : State E [])
      (guard : LoopCondition ((family G program plan n).forCalls known) F path calls locals before cond true guarded middle)
      (progress : LoopBody ((family G program plan n).forCalls known) F nps ph path calls body guarded middle next after)
      (posted : LoopPost ((family G program plan n).forCalls known) F path calls next after post final last) :
      LoopEdge G program plan
        (Config.of (n+1) (.loop F known path calls nps ph cond post body locals) before)
        (Config.of n (.loop F known path calls nps ph cond post body final) last)

theorem LoopEdge.fuel {E G program plan} {parent child : Config E}
    (edge : LoopEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

/-- An actual refusal in a closed-family loop comes from an evaluated child at
exactly the predecessor horizon, with the same receipt and actual starting state. -/
theorem loop_origin {E R M u Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph)
    (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.loop F known path calls nps ph cond post body locals) before).Refused G program plan receipt) :
    ∃ child, LoopEdge G program plan
      (Config.of (n+1) (.loop F known path calls nps ph cond post body locals) before) child ∧
      child.Refused G program plan receipt := by
  revert refused
  have selected : ∀ (go : Bool) (guarded : Locals E.layout Γ) (middle : State E []),
      LoopCondition ((family G program plan n).forCalls known) F path calls locals before cond go guarded middle →
      ((show AM E [] (Out E.layout Γ Γ) from do
        if !go then return .normal guarded
        let next ← match ← (family G program plan n).statement F known (path ++ [1]) calls nps ph body guarded with
          | .normal next => AM.lift (Solidity.Source.EM.lift (next.restore Γ))
          | .cont next => pure next
          | .brk next => return .normal next
          | .ret next => return .ret next
        let final ← match post with
          | .none => pure next
          | .some e => do pure (← AM.sub next ((family G program plan n).expression F known (path ++ [2]) calls e)).2
        (family G program plan n).loop F known path calls nps ph cond post body final).run middle).1 = .error (.refused receipt) →
      ∃ child, LoopEdge G program plan
        (Config.of (n+1) (.loop F known path calls nps ph cond post body locals) before) child ∧
        child.Refused G program plan receipt := by
    intro go guarded middle guard
    cases go with
    | false => intro tail; cases tail
    | true =>
      have finish : ∀ (next : Locals E.layout Γ) (after : State E []),
          LoopBody ((family G program plan n).forCalls known) F nps ph path calls body guarded middle next after →
          ((show AM E [] (Out E.layout Γ Γ) from do
            let final ← match post with
              | .none => pure next
              | .some e => do pure (← AM.sub next ((family G program plan n).expression F known (path ++ [2]) calls e)).2
            (family G program plan n).loop F known path calls nps ph cond post body final).run after).1 = .error (.refused receipt) →
          ∃ child, LoopEdge G program plan
            (Config.of (n+1) (.loop F known path calls nps ph cond post body locals) before) child ∧
            child.Refused G program plan receipt := by
        intro next after progress refusedPost
        cases post with
        | none =>
          exact ⟨_, .recurrence n F known path calls nps ph cond .none body locals guarded next next before middle after after guard progress .absent, refusedPost⟩
        | some e =>
          rcases bind_origin _ _ after receipt refusedPost with head | ⟨⟨value, final⟩, last, evaluation, child⟩
          · exact ⟨_, .post n F known path calls nps ph cond e body locals guarded next before middle after guard progress,
              sub_origin next _ after receipt head⟩
          · exact ⟨_, .recurrence n F known path calls nps ph cond (.some e) body locals guarded next final before middle after last guard progress
              (.present e value final last evaluation), child⟩
      intro tail
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at tail
      rcases bind_origin _ _ middle receipt tail with head | ⟨out, after, bodyRun, tail⟩
      · exact ⟨_, .body n F known path calls nps ph cond post body locals guarded before middle guard, head⟩
      · cases out with
        | normal next =>
          rcases bind_origin _ _ after receipt tail with impossible | ⟨restored, final, restoration, tail⟩
          · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ after receipt impossible)
          · exact finish restored final (.normal next restored after final bodyRun restoration) tail
        | cont next => exact finish next after (.continued next after bodyRun) tail
        | brk next => cases tail
        | ret next => cases tail
  intro refused
  change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls cond post body locals).run before).1 = _ at refused
  cases cond with
  | none => exact selected true locals before .absent refused
  | some e =>
    rcases bind_origin _ _ before receipt refused with head | ⟨⟨value, guarded⟩, middle, evaluation, tail⟩
    · exact ⟨_, .condition n F known path calls nps ph e post body locals before, sub_origin locals _ before receipt head⟩
    · rcases bind_origin _ _ middle receipt tail with impossible | ⟨cv, after, lookup, tail⟩
      · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ middle receipt impossible)
      · cases cv <;> first
        | exact selected _ guarded after (.present e value guarded middle after _ evaluation lookup) tail
        | contradiction

namespace LoopExamples
variable {E : Env}

/-- The condition mutates false to true before the selected body refuses.
The post would mutate back to false, but is not visited. Both parent and child
return the receipt at the true snapshot, rather than the incoming false one. -/
theorem condition_mutation_selects_body (G : Glob E) (F : Fr) (state : St E) :
    let cond : ROptBool E [.bool] := .some (.assign (.local .here) (.bool true))
    let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
    let guard : Guard E [.bool] := ⟨"selected-loop-body", .bool false⟩
    let next : Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy (.expr (.bool true))
    let body : Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .assume guard next
    let parent := Config.of 9 (.loop F true [] [] 0 none cond post body (.cons (.bool false) .nil)) (.nil, state)
    let child := Config.of 8 (.statement F true [1] [] 0 none body (.cons (.bool true) .nil)) (.nil, state)
    let snapshot : State E [.bool] := (.cons (.bool true) .nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] [] (.statement guard next), snapshot, snapshot⟩
    LoopEdge G (Program.legacy G.prog) none parent child ∧
      parent.Refused G (Program.legacy G.prog) none receipt ∧
      child.Refused G (Program.legacy G.prog) none receipt := by
  exact ⟨.body 8 F true [] [] 0 none _ _ _ _ _ _ _
    (.present _ _ _ _ _ true rfl rfl), rfl, rfl⟩

end LoopExamples
end Solidity.Source.AssumptionV2.Traversal
