import Solidity.Backend.Passes.Bytes.FullMachine.SymbolicCheckTrace
import Solidity.Backend.Passes.Bytes.FullMachine.CheckSuccess

/-! Execute the selected Boolean literal before the relocated check packet.
The source condition is actual literal syntax, not an assumed target word. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicCheck

theorem literal_entry (condition assertion : Bool) (suffix : Program)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 1 (encode (artifact condition assertion suffix).code)
      (s.withControl ⟨0, tail⟩) =
      some (s.withControl ⟨33, Scalar.encodeValue .bool condition :: tail⟩, none) := by
  let rest := [.push (width condition assertion suffix) (immediate condition assertion suffix),
    .op .JUMPI] ++ Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix
  have bytes : encode (artifact condition assertion suffix).code =
      encode (conditionCode condition) ++ encode rest := by
    rw [code]
    simp only [rest, encode_append, List.append_assoc]
  have bound : Scalar.stackBound (conditionCode condition) (tail.length : Int) = true := by
    simp only [conditionCode, Scalar.literal, Scalar.pushWord, Scalar.stackBound,
      Scalar.heightTrace, Scalar.stackDelta, List.all_cons, List.all_nil,
      Scalar.safeHeight, Bool.and_eq_true, decide_eq_true_eq, and_true]
    omega
  have safe := Selection.ExecutionTrace.scalar_bytes (conditionCode condition) [] (encode rest)
    tail (Scalar.encodeValue .bool condition :: tail)
    (Scalar.literal_correct .bool condition tail) bound
  have lifted := checkedAdvance_of_safe (encode (artifact condition assertion suffix).code) 1
    (s.withControl ⟨0, tail⟩) ⟨33, Scalar.encodeValue .bool condition :: tail⟩ (by
      simpa only [bytes, State.control_withControl, List.nil_append, List.length_nil,
        Nat.zero_add, condition_size, conditionCode, Scalar.literal, List.length_cons]
        using safe)
  simpa only [State.withControl_withControl] using lifted

/-- The selected source literal and emitted PUSH agree before either check arm. -/
theorem literal_observes_iff (condition assertion : Bool) (suffix : Program)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 1 ≤ 1024)
    (observation : ByteObservation) :
    ObservesBytes (encode (artifact condition assertion suffix).code)
      (s.withControl ⟨0, tail⟩) observation ↔
    ObservesBytes (encode (artifact condition assertion suffix).code)
      (s.withControl ⟨33, Scalar.encodeValue .bool condition :: tail⟩) observation :=
  observesBytes_prefix_iff _ _ _ 1 (literal_entry condition assertion suffix tail s capacity)
    observation

/-- Original source failure and exact assembled-byte observations, from PC zero.
This closes literal condition transport; general source expressions remain separate. -/
theorem source_false_agrees (assertion : Bool) {C : Contract} {Γ : Ctx}
    (σ : Solidity.State C Γ) (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (suffix : Program) (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) :
    ∃ final, Failure.ResultObserves encodeReturn
        ((CheckFragment.source assertion (.simple (.bool false))).run σ)
        (CheckFragment.input assertion).observation ∧
      ∀ observation, ObservesBytes (encode (artifact false assertion suffix).code)
        (s.withControl ⟨0, tail⟩) observation ↔
        observation = .finite final (.completed (CheckFragment.input assertion).observation) := by
  obtain ⟨_, _, observed⟩ := false_observes_iff false assertion suffix tail s capacity
  exact ⟨_, CheckFragment.source_false_observed assertion (.simple (.bool false)) σ rfl
    encodeReturn, fun observation =>
      (literal_observes_iff false assertion suffix tail s (by omega) observation).trans
        (observed observation)⟩

theorem destination_step (condition assertion : Bool) (suffix : Program)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length ≤ 1024) :
    checkedStep (encode (artifact condition assertion suffix).code)
      (s.withControl ⟨target condition assertion suffix, tail⟩) =
      some (s.withControl ⟨target condition assertion suffix + 1, tail⟩, none) := by
  obtain ⟨j, instruction, address⟩ := (validJumpdest_encode_iff _ _).mp
    (valid_target condition assertion suffix)
  have raw := LabelExec.step_at _ j (.op .JUMPDEST) instruction tail
  rw [address] at raw
  have checked := checkedStep_of_v1 _
    (s.withControl ⟨target condition assertion suffix, tail⟩)
    ⟨target condition assertion suffix + 1, tail⟩ raw capacity capacity
  simpa only [State.withControl_withControl] using checked

/-- A true source literal completes in five checked execution steps, with data unchanged. -/
theorem true_trace (assertion : Bool) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 5 (encode (artifact true assertion []).code)
      (s.withControl ⟨0, tail⟩) =
      some (s.withControl ⟨target true assertion [] + 1, tail⟩,
        some (.completed (.success []))) := by
  have bound : tail.length ≤ 1024 := by omega
  have last : (encode (artifact true assertion []).code).length = target true assertion [] + 1 := by
    rw [target, immediate_value, length_encode, code]
    simp only [Selection.ExecutionTrace.size_append, condition_size, size,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Instr.size,
      List.map_append, List.sum_append_nat]
    have small := condition_size true
    unfold size at small
    omega
  have finish : checkedAdvance 2 (encode (artifact true assertion []).code)
      (s.withControl ⟨target true assertion [], tail⟩) =
      some (s.withControl ⟨target true assertion [] + 1, tail⟩,
        some (.completed (.success []))) := by
    change (checkedStep _ _).bind (resume (runFor (checkedStep _) 1)) = _
    rw [destination_step true assertion [] tail s bound]
    simp only [Option.bind_some, resume, runFor_one]
    exact checkedStep_end _ _ (by simp only [State.withControl, last, Nat.le_refl]) bound
  have branch := entry true assertion [] (Scalar.encodeValue .bool true) tail s capacity
  have nonzero : Scalar.encodeValue .bool true ≠ 0 := by decide
  simp only [beq_iff_eq, nonzero, ↓reduceIte] at branch
  change checkedAdvance (1 + (2 + 2)) _ _ = _
  rw [checkedAdvance_add, literal_entry true assertion [] tail s (by omega)]
  simp only [Option.bind_some, resume]
  rw [checkedAdvance_add, branch]
  exact finish

/-- Every observation of the true literal check is exactly its full-state success. -/
theorem true_observes_iff (assertion : Bool) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (encode (artifact true assertion []).code)
      (s.withControl ⟨0, tail⟩) observation ↔
    observation = .finite (s.withControl ⟨target true assertion [] + 1, tail⟩)
      (.completed (.success [])) := by
  have actual : ObservesBytes _ _ (.finite _ _) := ⟨5, true_trace assertion tail s capacity⟩
  exact ⟨fun observed => observesBytes_unique _ _ _ _ observed actual, fun same => same ▸ actual⟩

/-- The original true source check and the complete actual byte success.
The independent initial states are explicit; this is not a global representation theorem. -/
theorem source_true_agrees (assertion : Bool) {C : Contract} {Γ : Ctx}
    (σ : Solidity.State C Γ) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) :
    ((CheckFragment.source assertion (.simple (.bool true))).run σ =
      .ok ⟨σ, List.prefix_refl _⟩) ∧
    ∀ observation, ObservesBytes (encode (artifact true assertion []).code)
      (s.withControl ⟨0, tail⟩) observation ↔
      observation = .finite (s.withControl ⟨target true assertion [] + 1, tail⟩)
        (.completed (.success [])) :=
  ⟨CheckFragment.source_true assertion (.simple (.bool true)) σ rfl,
    true_observes_iff assertion tail s capacity⟩

#print axioms literal_entry
#print axioms literal_observes_iff
#print axioms source_false_agrees
#print axioms source_true_agrees
#print axioms true_trace
#print axioms true_observes_iff
end Solidity.Backend.Passes.Bytes.FullMachine.V2.SymbolicCheck
