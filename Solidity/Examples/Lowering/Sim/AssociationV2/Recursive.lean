import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive

/-! Kernel-checked refusal controls for the public recursive trace bridge.
An empty function-value call fails before the opaque calldata checker or frame callback.
These controls establish no recursive Coverage or runtime/cache refinement.
-/
namespace Solidity.Examples.Lowering.Sim.AssociationV2.Recursive

open Solidity.ElabCallTrace
open Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive

local instance : FreshNames := Solidity.Goals.Shrink.Lowering.productionNames
private def C : Solidity.Contract := { vars := [], funs := [] }

/-- The actual public route refuses an empty function-value call under the exact hk. -/
private theorem empty_value_refusal (hk : Solidity.Goals.elabKernelTotal) :
    elabCallRet C callValueName [] none 256 true false false false { funs := [] } ([], 0) {} =
      .error "internal: a call through a value with no callee" := by
  rw [public_call_eq hk]
  rfl

/-- Whole-computation erasure retains the refusal, not only successful states. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    (Prod.fst <$> elabCallRetWithTraceV2 C (elabRec C ())
      callValueName [] none 256 true false false false) { funs := [] } ([], 0) {} =
        .error "internal: a call through a value with no callee" := by
  rw [public_trace_erase hk]
  exact empty_value_refusal hk

/-- No result, optional event or final state can turn the refusal into success. -/
example (hk : Solidity.Goals.elabKernelTotal) (out : CallResult C)
    (observed : Option (FirstFrameEvent C)) (final : ECtx × Nat) (memo : CallMemo) :
    elabCallRetWithTraceV2 C (elabRec C ()) callValueName [] none
      256 true false false false { funs := [] } ([], 0) {} ≠
        .ok (((out, observed), final), memo) := by
  intro h
  have success := (public_success_iff_trace hk C callValueName [] none
    256 true false false false { funs := [] } ([], 0) final {} memo out).mpr ⟨observed, h⟩
  rw [empty_value_refusal hk] at success
  cases success

/-- Actual ordinary binding supplies empty locals through its selected frame,
not through a separately assumed body-context equation. -/
example : ∃ s : Solidity.Correctness.Lowering.Sim.AssociationV2.BindingOutput,
    Solidity.Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions
      Solidity.Correctness.Lowering.Total.Decode.tablesS []
      { pipeline := .legacy } "C" .nil
      [("f", Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration)] 0 = some s ∧
      s.body.locals = [] := by
  obtain ⟨s, hs⟩ := Solidity.Correctness.Lowering.Sim.AssociationV2.emptyBinding_exists
  have hi : [("f", Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration)][0]? =
      some ("f", Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration) := rfl
  obtain ⟨_, _, _, _, _, hb⟩ :=
    Solidity.Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions_bound hs hi
  obtain ⟨_, _, _, _, _, _, _, hn, hrn, _, _, _, _⟩ :=
    Solidity.Correctness.Lowering.Total.Version.CalleeBinding.fromFunctions_frame hs hi
  refine ⟨s, hs, ?_⟩
  rw [(binding_frame hb).2.2.2, Source.Frame.locals, hn, hrn]
  rfl

end Solidity.Examples.Lowering.Sim.AssociationV2.Recursive
