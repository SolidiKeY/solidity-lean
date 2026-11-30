import Solidity.Backend.Passes.Bytes.FullMachine.TerminalTrace
import Solidity.Backend.Passes.Bytes.FullMachine.Accepted
import Solidity.Backend.Failure.Correct

/-! Executed terminal emitters, composed into the independent fetched machine.
Fits and two spare stack slots are the ORIGINAL local emitter obligations;
they are not asserted for, or added to, the compiler's accepted domain.
Reached memory is retained, not confused with transaction rollback state. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Every byte of the original emitter observation survives actual decoding,
including arbitrary instructions after its terminal instruction. -/
theorem emitted_checked_trace (a : Nat) (input : Failure.Input) (suffix : Program)
    (before after : List UInt8) (s : State) (pc : s.pc = before.length)
    (fits : Failure.Fits a input.bytes) (capacity : s.data.stack.length + 2 ≤ 1024) :
    ∃ used, used ≤ (Failure.emit a input ++ suffix).length ∧
      checkedAdvance (Failure.emit a input ++ suffix).length
        (before ++ (encode (Failure.emit a input ++ suffix) ++ after)) s =
        some (s.withData (size ((Failure.emit a input ++ suffix).take used))
          { s.data with memory := Failure.Slice.putBytes s.data.memory a input.bytes },
          some (.completed input.observation)) := by
  have actual := Failure.checkedRun_emit_suffix a input suffix s.data.toFailure fits
    (by simpa only [NumericSlice.toFailure, List.length_map] using capacity)
  obtain ⟨used, bound, traced, _⟩ := checked_bytes_of_terminal_checkedRun
    (Failure.emit a input ++ suffix) before after s _ (some input.observation) pc actual
  refine ⟨used, bound, ?_⟩
  simpa only [NumericSlice.toFailure, NumericSlice.ofFailure, List.map_map,
    Function.comp_def, BitVec.ofFin_toFin, List.map_id', Option.map_some] using traced

/-- Bidirectional complete finite-exit agreement, including the reached cursor,
data, storage, frame and full payload. The executed prefix is obtained from the
actual slice run; no condition is placed on an unreachable suffix. -/
theorem emitted_checked_iff (a : Nat) (input : Failure.Input) (suffix : Program)
    (before after : List UInt8) (s : State) (pc : s.pc = before.length)
    (fits : Failure.Fits a input.bytes) (capacity : s.data.stack.length + 2 ≤ 1024) :
    ∃ used, used ≤ (Failure.emit a input ++ suffix).length ∧
      ∀ (t : State) (outcome : Exit),
        (∃ n, checkedAdvance n
          (before ++ (encode (Failure.emit a input ++ suffix) ++ after)) s =
            some (t, some outcome)) ↔
        t = s.withData (size ((Failure.emit a input ++ suffix).take used))
          { s.data with memory := Failure.Slice.putBytes s.data.memory a input.bytes } ∧
        outcome = .completed input.observation := by
  obtain ⟨used, bound, actual⟩ := emitted_checked_trace a input suffix before after s pc fits capacity
  refine ⟨used, bound, fun t outcome => ⟨?_, ?_⟩⟩
  · rintro ⟨n, observed⟩
    have unique := checkedExit_unique _ s _ t _ n (.completed input.observation) outcome actual observed
    obtain ⟨state, result⟩ := Prod.mk.inj unique
    exact ⟨state.symm, (Option.some.inj result).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, actual⟩

/-- A reached emitted terminal is a finite exit, never budget exhaustion or divergence. -/
theorem emitted_not_diverges (a : Nat) (input : Failure.Input) (suffix : Program)
    (before after : List UInt8) (s : State) (pc : s.pc = before.length)
    (fits : Failure.Fits a input.bytes) (capacity : s.data.stack.length + 2 ≤ 1024) :
    ¬ Diverges (before ++ (encode (Failure.emit a input ++ suffix) ++ after)) s := by
  obtain ⟨_, _, actual⟩ := emitted_checked_trace a input suffix before after s pc fits capacity
  exact not_diverges_of_exit _ s _ _ _ actual

#print axioms emitted_checked_trace
#print axioms emitted_checked_iff
#print axioms emitted_not_diverges

end Solidity.Backend.Passes.Bytes.FullMachine.V2
