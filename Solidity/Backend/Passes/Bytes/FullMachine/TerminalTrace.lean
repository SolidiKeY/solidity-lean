import Solidity.Backend.Passes.Bytes.FullMachine.TerminalOverlap

/-! Lift the existing checked terminal slice through actual byte fetch.
The cursor counts only the executed prefix, so an arbitrary unsupported suffix
after RETURN/REVERT is not executed or assumed supported. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

theorem checked_bytes_of_terminal_run (p : Program) (before after : List UInt8)
    (s : State) (t : Failure.Slice.Machine) (outcome : Option Roadmap.Outcome)
    (pc : s.pc = before.length)
    (actual : Failure.Slice.run p s.data.toFailure = some (t, outcome))
    (safe : Failure.Slice.stackSafe p s.data.toFailure = true) :
    ∃ used, used ≤ p.length ∧
      checkedAdvance p.length (before ++ (encode p ++ after)) s =
        some (s.withData (size (p.take used)) (NumericSlice.ofFailure t),
          outcome.map Exit.completed) ∧
      (outcome = none → used = p.length) := by
  induction p generalizing before s t outcome with
  | nil =>
    simp only [Failure.Slice.run, Option.some.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl⟩ := actual
    refine ⟨0, Nat.le_refl _, ?_, fun _ => rfl⟩
    simp only [List.length_nil, checkedAdvance, runFor, List.take_nil, size,
      List.map_nil, List.sum_nil, NumericSlice.of_toFailure, State.withData,
      Nat.add_zero, Option.map_none]
  | cons i p ih =>
    cases first : Failure.Slice.step i s.data.toFailure with
    | none => simp [Failure.Slice.run, first] at actual
    | some result =>
      obtain ⟨u, observed⟩ := result
      have fetched : Creation.fetch ((before ++ (encode (i :: p) ++ after)).drop s.pc) =
          some (i, encode p ++ after) := by
        rw [pc]
        simpa only [encode_cons, List.append_assoc] using LabelExec.fetch_prefix before i (encode p ++ after)
      have pre : s.data.stack.length ≤ 1024 := by
        have h := safe
        simp only [Failure.Slice.stackSafe, Bool.and_eq_true, decide_eq_true_eq] at h
        simpa only [NumericSlice.toFailure, List.length_map, decide_eq_true_eq] using h.1
      cases observed with
      | none =>
        have tailSafe : Failure.Slice.stackSafe p u = true := by
          have h := safe
          simp only [Failure.Slice.stackSafe, first, Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2
        have post : u.stack.length ≤ 1024 := by
          cases p with
          | nil => simpa only [Failure.Slice.stackSafe, decide_eq_true_eq] using tailSafe
          | cons j q =>
            simp only [Failure.Slice.stackSafe, Bool.and_eq_true, decide_eq_true_eq] at tailSafe
            exact tailSafe.1
        have tailRun : Failure.Slice.run p u = some (t, outcome) := by
          simpa [Failure.Slice.run, first] using actual
        have firstChecked := checkedStep_of_terminal _ i _ s (NumericSlice.ofFailure u) none fetched
          (by simpa only [NumericSlice.to_ofFailure] using first) pre
          (by simpa only [NumericSlice.ofFailure, List.length_map] using post)
        have nextPC : (s.withData i.size (NumericSlice.ofFailure u)).pc =
            (before ++ i.encode).length := by
          simp only [State.withData, pc, List.length_append, Instr.length_encode]
        obtain ⟨used, bound, tailChecked, continued⟩ :=
          ih (before ++ i.encode) (s.withData i.size (NumericSlice.ofFailure u)) t outcome nextPC
            (by simpa only [State.withData, NumericSlice.to_ofFailure] using tailRun)
            (by simpa only [State.withData, NumericSlice.to_ofFailure] using tailSafe)
        refine ⟨used + 1, by simpa only [List.length_cons] using Nat.succ_le_succ bound, ?_, ?_⟩
        · simp only [List.length_cons, checkedAdvance, runFor, firstChecked,
            Option.map_none, Option.bind_some, resume]
          simpa only [checkedAdvance, encode_cons, List.append_assoc, List.take_succ_cons,
            size, List.map_cons, List.sum_cons, State.withData, Nat.add_assoc] using tailChecked
        · intro empty
          simpa only [List.length_cons] using congrArg (· + 1) (continued empty)
      | some seen =>
        have post : u.stack.length ≤ 1024 := by
          have h := safe
          simp only [Failure.Slice.stackSafe, first, Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2
        have result : (u, some seen) = (t, outcome) := by
          simpa [Failure.Slice.run, first] using actual
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
        have firstChecked := checkedStep_of_terminal _ i _ s (NumericSlice.ofFailure u) (some seen) fetched
          (by simpa only [NumericSlice.to_ofFailure] using first) pre
          (by simpa only [NumericSlice.ofFailure, List.length_map] using post)
        refine ⟨1, by simp only [List.length_cons]; omega, ?_, by intro h; cases h⟩
        simp only [List.length_cons, checkedAdvance, runFor, firstChecked,
          Option.map_some, Option.bind_some, resume, List.take_succ_cons, List.take_zero,
          size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- The original checked evaluator supplies both execution and every reached bound. -/
theorem checked_bytes_of_terminal_checkedRun (p : Program) (before after : List UInt8)
    (s : State) (t : Failure.Slice.Machine) (outcome : Option Roadmap.Outcome)
    (pc : s.pc = before.length)
    (actual : Failure.Slice.checkedRun p s.data.toFailure = some (t, outcome)) :
    ∃ used, used ≤ p.length ∧
      checkedAdvance p.length (before ++ (encode p ++ after)) s =
        some (s.withData (size (p.take used)) (NumericSlice.ofFailure t),
          outcome.map Exit.completed) ∧
      (outcome = none → used = p.length) := by
  unfold Failure.Slice.checkedRun at actual
  split at actual
  · rename_i safe
    exact checked_bytes_of_terminal_run p before after s t outcome pc actual safe
  · cases actual

#print axioms checked_bytes_of_terminal_run
#print axioms checked_bytes_of_terminal_checkedRun

end Solidity.Backend.Passes.Bytes.FullMachine.V2
