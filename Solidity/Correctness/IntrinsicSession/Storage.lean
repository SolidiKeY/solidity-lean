import Solidity.Goals.IntrinsicStorage
import Solidity.Correctness.IntrinsicSession.Storage.Complete
import Solidity.Correctness.IntrinsicSession.Storage.Frames
import Solidity.Correctness.IntrinsicSession.Storage.Session

/-! Exact storage and completed-frame preimage accounting for the intrinsic session. -/
namespace Solidity.Semantics.IntrinsicSession

open Solidity.Roadmap
open Solidity.Goals.IntrinsicSession (Ends)
open Solidity.Lowering.V08.EnvironmentProjection (liftAddress requestContext)

private theorem ends_ne_diverge {α : Type} {a : TRes α} (ends : Ends a) :
    a ≠ .error .diverge := by
  intro eq
  rw [eq] at ends
  cases ends

/-- The unchanged session laws together with concrete storage and actual
completed-frame input accounting, including inputs retained before rollback. -/
theorem storage_accounting_correct : Solidity.Goals.intrinsicStorageAccounting := by
  intro F
  refine ⟨spec F, view F, storage_session_laws F, ?_⟩
  refine { stored := view_stored F, call_inputs := ?_, create_inputs := ?_ }
  · intro x en h n code cw q k st entry _ boundary next funded installed resolved _ _
    obtain ⟨w, eq, -⟩ := id boundary
    cases eq
    intro p w0 ref run _ ends r out good pre
    have done := (StorageFuel.call_converges w0 ref entry (requestContext q [])).completes
      (ends_ne_diverge ends)
    obtain ⟨fuel, result, inputs⟩ := Frame.inputs_call done
    have ran := call_frame_mem boundary next funded installed resolved good pre
    refine ⟨fuel, result, ?_, ?_⟩
    · intro b mem
      apply frame_slotHashed ran
      rw [inputs]
      exact mem
    · intro b mem
      apply frame_hashed ran
      rw [inputs]
      exact mem
  · intro code en k body _ main resolved _
    intro e p this _ _ w ctx run _ ends r out address _ _
    have done := (StorageFuel.create_converges w k (liftAddress this) body ctx).completes
      (ends_ne_diverge ends)
    obtain ⟨fuel, result, inputs⟩ := Frame.inputs_create done
    have ran := create_frame_mem (F := F) code en r k body main resolved
    refine ⟨fuel, result, ?_, ?_⟩
    · intro b mem
      apply frame_slotHashed ran
      change b ∈ (⟨w, .create k (liftAddress this) body, ctx⟩ : Frame code.catalog).inputs.slots
      rw [inputs]
      exact mem
    · intro b mem
      apply frame_hashed ran
      change b ∈ (⟨w, .create k (liftAddress this) body, ctx⟩ : Frame code.catalog).inputs.hashed
      rw [inputs]
      exact mem

/--
info: 'Solidity.Semantics.IntrinsicSession.storage_accounting_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms storage_accounting_correct

end Solidity.Semantics.IntrinsicSession
