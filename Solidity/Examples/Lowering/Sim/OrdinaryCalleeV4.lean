import Solidity.Correctness.Lowering.Sim.Match.OrdinaryCalleeV4
import Solidity.Correctness.Lowering.Sim.CoverageV3.Callee

/-! Kernel controls of explicit ordinary reconstruction, additive association and
existing slot relations. Universal accepted-input coverage is a separate obligation. -/
namespace Solidity.Examples.Lowering.Sim.OrdinaryCalleeV4
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.OrdinaryCalleeV4
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
open Solidity.Correctness.Lowering.Total.Version

private def bindingSite : Solidity.Correctness.Lowering.Sim.OrdinaryCalleeV4.Site := ⟨Total.Decode.tablesS, [], {pipeline := .legacy}, "C"⟩

/-- The actual empty-function-table ordinary fixture has a genuine Source binding. -/
theorem empty_binding : ∃ s,
    produce bindingSite CoverageV3.Callee.constructorEmitted.C
      AssociationV2.emptyDeclaration = some s := by
  change ∃ s, CalleeBinding.fromFunctions Total.Decode.tablesS []
    {pipeline := .legacy} "C" .nil [("", AssociationV2.emptyDeclaration)] 0 = some s
  exact AssociationV2.emptyBinding_exists

/-- This is the unchanged ordinary production and unchanged accepted output. -/
theorem ordinary_receipt (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames CoverageV3.Callee.ordinaryBody
      CoverageV3.Callee.constructorEmitted ∧ Accepted CoverageV3.Callee.constructorEmitted :=
  ⟨CoverageV3.Callee.ordinary_production hk, CoverageV3.Callee.constructor_accepted⟩

/-- The exact accepted ordinary input admits the existing binding ingredients.
Only its resolved Source body changes; the new association is not assumed. -/
theorem empty_sameInput (hk : Solidity.Goals.elabKernelTotal) :
    ∃ b : Body, b.SameInput CoverageV3.Callee.ordinaryBody ∧
      ∃ (s : CalleeBinding.Output) (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ),
        produce bindingSite CoverageV3.Callee.constructorEmitted.C
          AssociationV2.emptyDeclaration = some s ∧
        Reads b (AssociationV2.program s) ∧ ConstructorV4.CaptureAligned m ∧
        ConstructorV4.RenamedSlots m
          ⟨AssociationV2.emptyDeclaration, [], false, false, [], [], 0⟩ s.frame ∧
        StorageTyped b.E CoverageV3.Callee.constructorEmitted.C ∧
        @ProductionV2 productionNames b CoverageV3.Callee.constructorEmitted ∧
        Accepted CoverageV3.Callee.constructorEmitted := by
  obtain ⟨s, hs⟩ := empty_binding
  obtain ⟨_, _, _, _, _, _, _, hn, hr, _⟩ := produce_function hs
  have hl : s.body.locals = [] := by
    have h := (produce_body_frame hs).2.2.2
    rw [Source.Frame.locals, hn, hr] at h
    exact h
  rcases s with ⟨source, declaration, f, rb⟩
  rcases rb with ⟨ps, rs, inModifier, locals, after, items, mods⟩
  dsimp only at hl
  subst locals
  let b : Body :=
    { E := source.res.env, returns := rs, modifier := inModifier, control := .body,
      ctx := [], input := ⟨CoverageV3.Callee.ordinaryBody.input.raw, .block items,
        CoverageV3.Callee.ordinaryBody.input.returnSlots,
        CoverageV3.Callee.ordinaryBody.input.scope, CoverageV3.Callee.ordinaryBody.input.before⟩,
      site := CoverageV3.Callee.ordinaryBody.site }
  refine ⟨b, ⟨rfl, rfl, rfl, rfl, rfl⟩, _, ContextMap.empty, hs,
    ⟨after, items, rfl, rfl⟩, ConstructorV4.captureAligned_of_aligned Aligned.nil,
    ?_, ?_, ?_, CoverageV3.Callee.constructor_accepted⟩
  · intro τ i; cases i
  · intro x T mem; cases mem
  · exact CoverageV3.Callee.ordinary_production hk

/-- The accepted empty-table ordinary production has the additive association
on exactly its original input, including its ordinary flag and complete states. -/
theorem empty_associated (hk : Solidity.Goals.elabKernelTotal) :
    ∃ b : Body, b.SameInput CoverageV3.Callee.ordinaryBody ∧
      ∃ m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ,
        AssocV4 b CoverageV3.Callee.constructorEmitted m := by
  obtain ⟨b, same, s, m, produced, reads, aligned, slots, typed, receipt, _⟩ :=
    empty_sameInput hk
  refine ⟨b, same, m, Or.inr ⟨{
    site := bindingSite, callee := ⟨AssociationV2.emptyDeclaration, [], false, false, [], [], 0⟩,
    binding := s, selected := ?_, ordinary := rfl, produced := produced,
    receipt := receipt, reads := reads, aligned := aligned, slots := slots, typed := typed }⟩⟩
  rw [same.1]
  rfl

/-- Missing metadata causes the actual new producer to refuse. -/
theorem missing_metadata_refused :
    produce bindingSite CoverageV3.Callee.constructorEmitted.C
      { AssociationV2.emptyDeclaration with sourceDecl := none } = none :=
  produce_missing_metadata rfl

private def slotDeclaration : FunDecl :=
  { sourceDecl := some {name := "f", callable := .local .internalFn},
    params := [("seed", .prim .bool)], rets := [("result", .prim .bool)], body := [] }
private def slotFrame : Source.Frame :=
  ⟨[some "seed"], [.bool], [some "result"], [.bool], .nil, true, false⟩
/-- The nontrivial slot fixture is the actual frame of the decoded declaration. -/
theorem decoded_slot_frame (E : Source.Env) :
    (Total.Decode.Callee.fromMetadata Total.Decode.tablesS [] "C" slotDeclaration).bind
      (fun d => d.frame? E) = some slotFrame := rfl

private def slotCallee : Total.CalleeRequest :=
  ⟨slotDeclaration, [("seed", "actual"), ("result", "output")], false, false,
    [("capture", .val .bool), ("output", .val .bool), ("actual", .val .bool)], [], 0⟩
private def baseMap := (ContextMap.empty.cons .bool (.val .bool)).cons .bool (.val .bool)
private def actualMap := baseMap.wk (Thin.drop (t := .val .bool) Thin.refl)

/-- Both parameter and return slots remain aligned after a typed capture and renaming. -/
theorem parameter_return_capture : ConstructorV4.CaptureAligned actualMap ∧
    ConstructorV4.RenamedSlots actualMap slotCallee slotFrame := by
  refine ⟨⟨_, baseMap, _, .cons _ _ (.cons _ _ .nil (liftable_prim .bool))
    (liftable_prim .bool), rfl⟩, ?_⟩
  intro τ i
  cases i with
  | here => exact ⟨"result", rfl, rfl⟩
  | there i =>
      cases i with
      | here => exact ⟨"seed", rfl, rfl⟩
      | there i => cases i

/-- The frozen old-diagram counterexample remains available verbatim. -/
example (b : Body) (same : b.SameInput CoverageV3.Callee.ordinaryBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV3.Assoc b CoverageV3.Callee.constructorEmitted m :=
  CoverageV3.Callee.ordinary_no_sameInput b same m

#print axioms empty_binding
#print axioms empty_associated
#print axioms Witness.lowered
#print axioms Witness.checked
#print axioms Witness.placement
#print axioms loop_iff
#print axioms initial_matching
#print axioms frame_matching
#print axioms empty_sameInput
#print axioms missing_metadata_refused
#print axioms parameter_return_capture
#print axioms produce_refuses_parts
#print axioms produce_bound
#print axioms produce_function
#print axioms produce_header
#print axioms produce_body_frame
#print axioms decoded_slot_frame
#print axioms initial_matching_of_alignment
#print axioms frame_matching_of_alignment
end Solidity.Examples.Lowering.Sim.OrdinaryCalleeV4
