import Solidity.Source.AssumptionV2.Recursive
import Solidity.Semantics.RunWk

namespace Solidity.Source.AssumptionV2

open Solidity.Roadmap Solidity.Source.EM

variable {E : Env} {R : List STy} {M lp u : Bool} {Γ Δ : RCtx}

/-- A false condition keeps its effects and skips the body. A continuing normal
body drops its inner locals. A break and a return bypass the recursive call. -/
theorem whileIterationResult (ops : StatementCalls E) (frame : Fr) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (cond : RExpr E Γ .bool) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) (state : State E []) :
    (StatementStep.whileLoop ops frame nps ph path calls (lp := lp) cond body locals).run state =
      match (AM.sub (Γ := []) locals (ops.expression frame (path ++ [0]) calls cond)).run state with
      | (.error why, after) => (.error why, after)
      | (.ok (condition, next), after) =>
        match (AM.lift (getV condition)).run after with
        | (.error why, afterCondition) => (.error why, afterCondition)
        | (.ok (.bool true), afterCondition) =>
          match (ops.statement frame (path ++ [1]) calls nps ph body next).run afterCondition with
          | (.error why, afterBody) => (.error why, afterBody)
          | (.ok (.normal inner), afterBody) =>
            match (AM.lift (EM.lift (inner.restore Γ))).run afterBody with
            | (.ok restored, afterRestore) =>
              (ops.statement frame path calls nps ph
                (.whileLoop (l := lp) cond body) restored).run afterRestore
            | (.error why, afterRestore) => (.error why, afterRestore)
          | (.ok (.cont next), afterBody) =>
            (ops.statement frame path calls nps ph
              (.whileLoop (l := lp) cond body) next).run afterBody
          | (.ok (.brk next), afterBody) => (.ok (.normal next), afterBody)
          | (.ok (.ret next), afterBody) => (.ok (.ret next), afterBody)
        | (.ok _, afterCondition) => (.ok (.normal next), afterCondition) := by
  simp only [StatementStep.whileLoop, AM.run_bind]
  generalize (AM.sub (Γ := []) locals (ops.expression frame (path ++ [0]) calls cond)).run state = result
  rcases result with ⟨error | ⟨value, next⟩, after⟩
  · rfl
  · dsimp only
    generalize (AM.lift (Γ := []) (getV value)).run after = condition
    rcases condition with ⟨error | guard, afterCondition⟩
    · rfl
    · cases guard <;> try rfl
      rename_i flag
      cases flag
      · rfl
      · simp only [AM.run_bind]
        generalize (ops.statement frame (path ++ [1]) calls nps ph body next).run afterCondition = step
        rcases step with ⟨error | outcome, afterBody⟩
        · rfl
        · cases outcome <;> try rfl
          rename_i inner
          simp only [AM.run_bind]
          rcases (AM.lift (Γ := []) (EM.lift (inner.restore Γ))).run afterBody with ⟨error | restored, afterRestore⟩ <;> rfl


/-- The do-while body runs before the condition. Only normal completion or
continue evaluates that condition, with the body's exact post-state. -/
theorem doWhileIterationResult (ops : StatementCalls E) (frame : Fr) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (locals : Locals E.layout Γ) (state : State E []) :
    let test := fun next afterBody =>
      match (AM.sub (Γ := []) next (ops.expression frame (path ++ [1]) calls cond)).run afterBody with
      | (.ok (condition, afterLocals), after) =>
        match (AM.lift (getV condition)).run after with
        | (.ok (.bool true), afterCondition) =>
          (ops.statement frame path calls nps ph
            (.doWhile (l := lp) body cond) afterLocals).run afterCondition
        | (.ok _, afterCondition) => (.ok (.normal afterLocals), afterCondition)
        | (.error why, afterCondition) => (.error why, afterCondition)
      | (.error why, after) => (.error why, after)
    (StatementStep.doWhile ops frame nps ph path calls (lp := lp) body cond locals).run state =
      match (ops.statement frame (path ++ [0]) calls nps ph body locals).run state with
      | (.ok (.normal inner), afterBody) =>
        match (AM.lift (EM.lift (inner.restore Γ))).run afterBody with
        | (.ok restored, afterRestore) => test restored afterRestore
        | (.error why, afterRestore) => (.error why, afterRestore)
      | (.ok (.cont next), afterBody) => test next afterBody
      | (.ok (.brk next), afterBody) => (.ok (.normal next), afterBody)
      | (.ok (.ret next), afterBody) => (.ok (.ret next), afterBody)
      | (.error why, afterBody) => (.error why, afterBody) := by
  simp only [StatementStep.doWhile, AM.run_bind]
  generalize (ops.statement frame (path ++ [0]) calls nps ph body locals).run state = result
  rcases result with ⟨why | outcome, afterBody⟩
  · rfl
  · cases outcome <;> try rfl
    case' normal inner =>
      simp only [AM.run_bind]
      generalize (AM.lift (Γ := []) (EM.lift (inner.restore Γ))).run afterBody = restore
      rcases restore with ⟨error | restored, afterRestore⟩ <;> try rfl
    case' cont restored =>
      revert afterBody
      intro afterRestore
      simp only [pure_bind, AM.run_bind]
    all_goals
      try dsimp only
      generalize (AM.sub (Γ := []) restored (ops.expression frame (path ++ [1]) calls cond)).run afterRestore = test
      rcases test with ⟨error | ⟨value, next⟩, after⟩
      · rfl
      · dsimp only
        generalize (AM.lift (Γ := []) (getV value)).run after = read
        rcases read with ⟨error | guard, afterCondition⟩
        · rfl
        · cases guard <;> try rfl
          rename_i flag
          cases flag <;> rfl

/-- The resolved initializer may extend the for-loop context. The loop retains
that context for all its iterations and restores it once on successful exit. -/
theorem forInitializerResult {Θ : RCtx} (ops : StatementCalls E) (frame : Fr) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (init : Stmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ) (post : ROptExpr E Δ)
    (body : Stmt E R M ⟨true, u⟩ Δ Θ) (locals : Locals E.layout Γ) (state : State E []) :
    let close := fun (outcome : Out E.layout Δ Δ) => match outcome with
      | .normal next => do
        let restored ← AM.lift (EM.lift (next.restore Γ))
        pure (.normal restored)
      | .ret next => do
        let restored ← AM.lift (EM.lift (next.restore Γ))
        pure (.ret restored)
      | _ => AM.halt (.stuck "for loop")
    (StatementStep.forLoop ops frame nps ph path calls init cond post body locals).run state =
      match (ops.statement frame (path ++ [0]) calls nps ph init locals).run state with
      | (.ok (.normal next), afterInit) =>
        match (ops.loop frame (path ++ [1]) calls nps ph cond post body next).run afterInit with
        | (.ok outcome, afterLoop) => (close outcome : AM E [] (Out E.layout Γ Γ)).run afterLoop
        | (.error why, afterLoop) => (.error why, afterLoop)
      | (.ok _, afterInit) => (.error (.source (.stuck "for initializer")), afterInit)
      | (.error why, afterInit) => (.error why, afterInit) := by
  simp only [StatementStep.forLoop, AM.run_bind]
  generalize (ops.statement frame (path ++ [0]) calls nps ph init locals).run state = result
  rcases result with ⟨why | outcome, afterInit⟩
  · rfl
  · cases outcome <;> try rfl
    rename_i next
    simp only [AM.run_bind]
    generalize (ops.loop frame (path ++ [1]) calls nps ph cond post body next).run afterInit = loop
    rcases loop with ⟨error | outcome, afterLoop⟩ <;> rfl


/-- Every for-loop iteration uses the actual condition and post-expression
callbacks. Continue reaches the post-expression and break or return skips it. -/
theorem forIterationResult (ops : ForCalls E) (frame : Fr) (nps : Nat)
    (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) (state : State E []) :
    let guard : AM E [] (Bool × Locals E.layout Γ) :=
      match cond with
      | .none => pure (true, locals)
      | .some e => do
        let (cv, l1) ← AM.sub locals (ops.expression frame (path ++ [0]) calls e)
        match ← AM.lift (getV cv) with
        | .bool b => pure (b, l1)
    let advance := fun next afterBody => match post with
      | .none => (ops.loop frame path calls nps ph cond post body next).run afterBody
      | .some e =>
        match (AM.sub (Γ := []) next (ops.expression frame (path ++ [2]) calls e)).run afterBody with
        | (.ok (_, afterLocals), afterPost) =>
          (ops.loop frame path calls nps ph cond post body afterLocals).run afterPost
        | (.error why, afterPost) => (.error why, afterPost)
    (ForStep.run ops frame nps ph path calls cond post body locals).run state =
      match guard.run state with
      | (.ok (true, afterLocals), afterCondition) =>
        match (ops.statement frame (path ++ [1]) calls nps ph body afterLocals).run afterCondition with
        | (.ok (.normal inner), afterBody) =>
          match (AM.lift (EM.lift (inner.restore Γ))).run afterBody with
          | (.ok restored, afterRestore) => advance restored afterRestore
          | (.error why, afterRestore) => (.error why, afterRestore)
        | (.ok (.cont next), afterBody) => advance next afterBody
        | (.ok (.brk next), afterBody) => (.ok (.normal next), afterBody)
        | (.ok (.ret next), afterBody) => (.ok (.ret next), afterBody)
        | (.error why, afterBody) => (.error why, afterBody)
      | (.ok (false, afterLocals), afterCondition) => (.ok (.normal afterLocals), afterCondition)
      | (.error why, afterCondition) => (.error why, afterCondition) := by
  cases cond
  case' none =>
    simp only [ForStep.run, pure_bind, AM.run_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have pureGuard : (pure (true, locals) : AM E [] _).run state = (.ok (true, locals), state) := rfl
    rw [pureGuard]
    try dsimp only
    generalize (ops.statement frame (path ++ [1]) calls nps ph body locals).run state = bodyResult
  case' some condition =>
    simp only [ForStep.run, AM.run_bind]
    generalize (AM.sub (Γ := []) locals (ops.expression frame (path ++ [0]) calls condition)).run state = result
    rcases result with ⟨why | ⟨value, afterLocals⟩, afterCondition⟩ <;> try rfl
    dsimp only
    generalize (AM.lift (Γ := []) (getV value)).run afterCondition = read
    rcases read with ⟨why | guard, after⟩ <;> try rfl
    cases guard <;> try contradiction
    rename_i flag
    cases flag <;> try rfl
    simp only [pure_bind, AM.run_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have pureGuard : (pure (true, afterLocals) : AM E [] _).run after = (.ok (true, afterLocals), after) := rfl
    rw [pureGuard]
    try dsimp only
    generalize (ops.statement frame (path ++ [1]) calls nps ph body afterLocals).run after = bodyResult
  all_goals rcases bodyResult with ⟨why | outcome, afterBody⟩ <;> try rfl
  all_goals cases outcome <;> try rfl
  all_goals
    first
    | case' normal inner =>
        simp only [AM.run_bind]
        generalize (AM.lift (Γ := []) (EM.lift (inner.restore Γ))).run afterBody = restore
        rcases restore with ⟨error | restored, afterRestore⟩ <;> try rfl
    | case' cont restored =>
        revert afterBody
        intro afterRestore
  all_goals
    try dsimp only
    cases post <;> try rfl
    rename_i update
    simp only [AM.run_bind]
    generalize (AM.sub (Γ := []) restored (ops.expression frame (path ++ [2]) calls update)).run afterRestore = result
    rcases result with ⟨error | ⟨value, next⟩, afterUpdate⟩ <;> rfl


/-- The closed evaluator spends one unit of fuel before entering the while
condition, body or recursive continuation. -/
theorem whileIterationAtFuel (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (fuel : Nat) (frame : Fr) (known : Bool)
    (nps : Nat) (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (cond : RExpr E Γ .bool) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) :
    (family G program plan (fuel + 1)).statement frame known path calls nps ph
        (.whileLoop (l := lp) cond body) locals =
      StatementStep.whileLoop ((family G program plan fuel).statementCalls known)
        frame nps ph path calls (lp := lp) cond body locals := rfl

theorem doWhileIterationAtFuel (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (fuel : Nat) (frame : Fr) (known : Bool)
    (nps : Nat) (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (locals : Locals E.layout Γ) :
    (family G program plan (fuel + 1)).statement frame known path calls nps ph
        (.doWhile (l := lp) body cond) locals =
      StatementStep.doWhile ((family G program plan fuel).statementCalls known)
        frame nps ph path calls (lp := lp) body cond locals := rfl

/-- The initializer and the first for-loop iteration select the predecessor
family, with their own paths in the statement. -/
theorem forInitializerAtFuel {Θ : RCtx} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (fuel : Nat) (frame : Fr) (known : Bool)
    (nps : Nat) (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (init : Stmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ) (post : ROptExpr E Δ)
    (body : Stmt E R M ⟨true, u⟩ Δ Θ) (locals : Locals E.layout Γ) :
    (family G program plan (fuel + 1)).statement frame known path calls nps ph
        (.forLoop (l := lp) init cond post body) locals =
      StatementStep.forLoop ((family G program plan fuel).statementCalls known)
        frame nps ph path calls init cond post body locals := rfl

/-- Each continuing for-loop iteration spends one unit of fuel. -/
theorem forIterationAtFuel (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (fuel : Nat) (frame : Fr) (known : Bool)
    (nps : Nat) (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) :
    (family G program plan (fuel + 1)).loop frame known path calls nps ph cond post body locals =
      ForStep.run ((family G program plan fuel).forCalls known)
        frame nps ph path calls cond post body locals := rfl

end Solidity.Source.AssumptionV2

namespace Solidity.Correctness.Lowering.Total

/-- Unfold the actual typed loop once. Its successful continuation retains
the extended heap and drops the body locals before testing the guard again. -/
theorem intrinsicLoopIterationResult {C : Contract} {Γ Δ : Ctx}
    (cond : Val C Γ .bool) (drop : Ext Γ Δ) (body : TStep C Γ Δ) (state : State C Γ) :
    TRun.loop cond drop body state =
      match cond.evalT state with
      | .error why => .error why
      | .ok false => .ok ⟨state, List.prefix_refl _⟩
      | .ok true =>
        match body state with
        | .error why => .error why
        | .ok next =>
          let bodyAt := fun o : Out C state.H Γ =>
            (body o.st).map fun after => ⟨after.st.drop drop, o.ext.trans after.ext⟩
          TLoop.run bodyAt (fun o => cond.evalT o.st)
            ⟨next.st.drop drop, (List.prefix_refl _).trans next.ext⟩ := by
  unfold TRun.loop
  rw [TLoop.run_unfold]
  simp only [TLoop.step]
  cases hc : cond.evalT state with
  | error why => rfl
  | ok guard =>
    cases guard
    · rfl
    · cases hb : body state <;> rfl

end Solidity.Correctness.Lowering.Total
