import Solidity.Backend.Passes.Bytes.FullMachine.V1Trace
import Solidity.Backend.Passes.Bytes.FullMachine.Trace
import Solidity.Backend.Passes.Bytes.Stage

/-! Compatibility with unchanged v1 Accepted. Its original input-height and
intrinsic-stack premises suffice; arbitrary v2 memory/storage/frame are retained.
This is the scalar accepted-stage bridge, not full compiler-domain agreement. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2
open Selection

/-- Deterministic finite exits agree even when observed with different budgets. -/
theorem checkedExit_unique (code : List UInt8) (s t u : State)
    (n m : Nat) (left right : Exit)
    (first : checkedAdvance n code s = some (t, some left))
    (second : checkedAdvance m code s = some (u, some right)) :
    (t, some left) = (u, some right) := by
  have a := checkedAdvance_exit_stable code s t n m left first
  have b := checkedAdvance_exit_stable code s u m n right second
  rw [Nat.add_comm m n] at b
  exact Option.some.inj (a.symm.trans b)

/-- The v1 trace takes one additional step to observe empty end-PC success. -/
theorem accepted_checked_forward {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s : State) (input output : Scalar.Stack)
    (height : input.length = n) (m : Evm.Machine) (stack : m.stack = irStack input)
    (actual : Evm.run ir m = .ok { m with stack := irStack output } 0) :
    ∃ count, checkedAdvance (count + 1) accepted.bytes (s.withControl ⟨0, input⟩) =
      some (s.withControl ⟨accepted.finish, output⟩, some (.completed (.success []))) := by
  obtain ⟨count, safe⟩ := (accepted.success_iff input output height m stack).mp actual
  have traced :=  checkedAdvance_of_safe accepted.bytes count (s.withControl ⟨0, input⟩)
    ⟨accepted.finish, output⟩ (by simpa only [State.control_withControl] using safe)
  simp only [State.withControl_withControl] at traced
  have bound : output.length ≤ 1024 := by
    obtain ⟨u, run, bound⟩ := safe.2 count (Nat.le_refl _)
    rw [safe.1] at run
    cases run
    exact bound
  have endPC : accepted.bytes.length ≤ accepted.finish := by
    simp only [Bytes.Accepted.bytes, Bytes.Accepted.finish, length_encode, Nat.le_refl]
  refine ⟨count, ?_⟩
  rw [checkedAdvance_add, traced]
  simp only [Option.bind_some, resume, checkedAdvance, runFor_one]
  exact checkedStep_end accepted.bytes (s.withControl ⟨accepted.finish, output⟩) endPC bound

/-- Both directions, with the exact original v1 entry premises and full v2 state. -/
theorem accepted_checked_iff {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s : State) (input output : Scalar.Stack)
    (height : input.length = n) (m : Evm.Machine) (stack : m.stack = irStack input) :
    Evm.run ir m = .ok { m with stack := irStack output } 0 ↔
      ∃ count, checkedAdvance count accepted.bytes (s.withControl ⟨0, input⟩) =
        some (s.withControl ⟨accepted.finish, output⟩, some (.completed (.success []))) := by
  constructor
  · intro actual
    obtain ⟨count, run⟩ := accepted_checked_forward accepted s input output height m stack actual
    exact ⟨count + 1, run⟩
  · rintro ⟨count, run⟩
    obtain ⟨canonical, actual⟩ := accepted.never_faults input height m stack
    obtain ⟨steps, canonicalRun⟩ :=
      accepted_checked_forward accepted s input canonical height m stack actual
    have unique := checkedExit_unique accepted.bytes (s.withControl ⟨0, input⟩)
      (s.withControl ⟨accepted.finish, output⟩) (s.withControl ⟨accepted.finish, canonical⟩)
      count (steps + 1) _ _ run canonicalRun
    have same : output = canonical :=
      congrArg (fun result : State × Option Exit => result.1.data.stack) unique
    rw [same]
    exact actual

#print axioms checkedExit_unique
#print axioms accepted_checked_forward
#print axioms accepted_checked_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
