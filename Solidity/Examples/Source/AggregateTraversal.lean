import Solidity.Source.AssumptionV2.AggregateTraversal

namespace Solidity.Examples.Source.AggregateTraversal

open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- The actual typed callee refusal has a finite trace with the same receipt
    and a leaf at strictly positive fuel. -/
theorem callee_refusal_has_trace {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let parent := Config.of 8 (.expression F true [] []
      (.call FamilyExamples.calleeDecl (by rfl) .nil : RExpr E [] (.ret []))) (.nil, state)
    let next : Items E [] false .body [] [] := .nil
    let point : Point E [] := ⟨.items (FamilyExamples.calleeGuard E) next, [1, 0, 0],
      [FamilyExamples.calleeDecl], source, { F with checked := true }, 0, none, none, true⟩
    let receipt : Refusal E := ⟨[], point, (.nil, state), (.nil, state)⟩
    ∃ terminal count,
      Trace source program none (AggregateEdge source program none) receipt parent terminal count ∧
      terminal.fuel + count = parent.fuel ∧ 0 < terminal.fuel := by
  intro source program parent next point receipt
  have refused : parent.Refused source program none receipt :=
    congrArg Prod.fst (FamilyExamples.callee_refusal G F state)
  obtain ⟨terminal, count, trace⟩ := aggregate_trace_complete source program none parent receipt refused
  exact ⟨terminal, count, trace, trace.fuel_count, trace.terminal_positive⟩


/-- The actual loop enters with a true guard, mutates a local, and then refuses.
The least refusal horizon retains the actual creation site and returned state. -/
theorem loop_first_refusal {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false ⟨true, false⟩ [.bool] [.bool] := .nil
    let point : Point E [.bool] := ⟨.items (FamilyExamples.loopGuard E) next,
      [0, 1, 0, 1], [], G, F, 0, none, none, true⟩
    let atGuard : Solidity.Source.AssumptionV2.State E [.bool] := (.cons (.bool false) .nil, state)
    let receipt : Refusal E := ⟨[.bool], point, atGuard, atGuard⟩
    let program := Program.legacy G.prog
    let invocation : Invocation E [] (Out E.layout [.bool] [.bool]) :=
      .items F true [] [] 0 none (FamilyExamples.loopItems E) (.cons (.bool true) .nil)
    ∃ first terminal count, 0 < first ∧ first ≤ 12 ∧
      Trace G program none (AggregateEdge G program none) receipt
        (Config.of first invocation (.nil, state)) terminal count ∧
      (∀ k < first, ((invocation.run G program none k).run (.nil, state)).1 = .error (.source .timeout)) ∧
      (∀ m, first ≤ m → (invocation.run G program none m).run (.nil, state) =
        (.error (.refused receipt), (.nil, state))) := by
  intro next point atGuard receipt program invocation
  have refused : (Config.of 12 invocation (.nil, state)).Refused G program none receipt :=
    congrArg Prod.fst (FamilyExamples.loop_refusal G F state)
  obtain ⟨first, terminal, count, le, trace, earlier, later⟩ :=
    aggregate_refusal_first G program none invocation (.nil, state) 12 receipt refused
  have positive := Config.refused_positive G program none (Config.of first invocation (.nil, state))
    receipt trace.root_refused
  exact ⟨first, terminal, count, positive, le, trace, earlier, fun m more =>
    (later m more).trans (FamilyExamples.loop_refusal G F state)⟩

end Solidity.Examples.Source.AggregateTraversal
