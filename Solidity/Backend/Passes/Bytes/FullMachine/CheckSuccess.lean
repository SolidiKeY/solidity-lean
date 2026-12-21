import Solidity.Backend.Passes.Bytes.FullMachine.CheckFragmentSource

/-! True check arms reuse the original source evaluator and actual byte steps.
These local facts do not identify a compiled condition with its source value. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment

/-- The original singleton check leaves the entire source state unchanged. -/
theorem source_true (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) (σ : Solidity.State C Γ)
    (evaluated : condition.evalT σ = .ok true) :
    (source assertion condition).run σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  cases assertion with
  | false =>
      change TRun.seq (TRun.require condition) TRun.nil σ = _
      simp only [TRun.seq, TRun.require, evaluated]
      rfl
  | true =>
      change TRun.seq (TRun.assert condition) TRun.nil σ = _
      simp only [TRun.seq, TRun.assert, evaluated]
      rfl

/-- The resolved destination executes the existing JUMPDEST effect. -/
theorem destination_step (assertion : Bool) (suffix : Program) (tail : Scalar.Stack)
    (s : State) (capacity : tail.length ≤ 1024) :
    checkedStep (encode (artifact assertion suffix).code)
      (s.withControl ⟨destination assertion, tail⟩) =
      some (s.withControl ⟨destination assertion + 1, tail⟩, none) := by
  have index : (program assertion suffix)[(Failure.emit 0 (input assertion)).length + 2]? =
      some (.op .JUMPDEST) := by
    simp only [program, List.getElem?_cons_succ,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have raw := LabelExec.step_at _ _ _ index tail
  rw [destination_offset] at raw
  have actual := checkedStep_of_v1 (encode (program assertion suffix))
    (s.withControl ⟨destination assertion, tail⟩)
    ⟨destination assertion + 1, tail⟩ raw capacity capacity
  simpa only [artifact_code, State.withControl_withControl] using actual

/-- A nonzero check with empty continuation completes without changing data fields. -/
theorem true_trace (assertion : Bool) (condition : Scalar.Word) (nonzero : condition ≠ 0)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 4 (encode (artifact assertion []).code)
      (s.withControl ⟨0, condition :: tail⟩) =
      some (s.withControl ⟨destination assertion + 1, tail⟩,
        some (.completed (.success []))) := by
  have first := entry assertion [] condition tail s capacity
  simp only [beq_iff_eq, nonzero, ↓reduceIte] at first
  have bound : tail.length ≤ 1024 := by omega
  have last : (encode (artifact assertion []).code).length = destination assertion + 1 := by
    simp only [artifact_code, length_encode, program, size, List.map_cons,
      List.map_append, List.sum_cons, List.sum_append_nat, List.map_nil, List.sum_nil,
      Instr.size, width, destination]
    omega
  change checkedAdvance (2 + 2) _ _ = _
  rw [checkedAdvance_add, first]
  simp only [Option.bind_some, resume]
  change (checkedStep _ _).bind (resume (runFor (checkedStep _) 1)) = _
  rw [destination_step assertion [] tail s bound]
  simp only [Option.bind_some, resume, runFor_one]
  exact checkedStep_end _ _ (by simp only [State.withControl, last, Nat.le_refl]) bound

/-- All byte observations are exactly this full-state successful completion. -/
theorem true_observes_iff (assertion : Bool) (condition : Scalar.Word)
    (nonzero : condition ≠ 0) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (encode (artifact assertion []).code)
      (s.withControl ⟨0, condition :: tail⟩) observation ↔
      observation = .finite (s.withControl ⟨destination assertion + 1, tail⟩)
        (.completed (.success [])) := by
  have actual : ObservesBytes _ _ (.finite _ _) :=
    ⟨4, true_trace assertion condition nonzero tail s capacity⟩
  exact ⟨fun h => observesBytes_unique _ _ _ _ h actual, fun h => h ▸ actual⟩

#print axioms source_true
#print axioms destination_step
#print axioms true_observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment
