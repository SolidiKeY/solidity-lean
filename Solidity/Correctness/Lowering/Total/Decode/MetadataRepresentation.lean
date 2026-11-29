import Solidity.Correctness.Lowering.Total.Decode.SuccessfulContext

/-!
Complete retained metadata with exact outcomes of the fixed stage-1 decoder.
Publication is total; successful Source decoding is a separate, unproved
coverage obligation. Refusals never remove requests or declaration entries.
Generated settings are a declared model-relative convention, not recovered
history or a proof of execution agreement. The existing P2
`CalleeBinding.Publishes` and actual-body binding, and W2/W3/E2B composition,
remain open. A successful unit outcome does not certify complete metadata
translation; the complete metadata remains in `retained`.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.MetadataRepresentation

/-- Select the generated pipeline by the retained binary-expression schedule.
Links are empty in this generated interpretation, not recovered from history.
The other schedule flags remain in the retained request; their agreement is
reported separately rather than assumed. These settings affect only the
auxiliary `resolution`, not the fixed `Decode.decode` outcome. -/
def derivedSettings (r : Request) : Source.Settings :=
  { pipeline := if r.contract.evalOrder.binaryLeftToRight then .viaIR else .legacy }

/-- Whether all three retained schedule choices match the selected pipeline.
Even `true` is not an effect-order preservation theorem. -/
def scheduleAligned (r : Request) : Bool :=
  (r.contract.evalOrder.modularLeftToRight == r.contract.evalOrder.binaryLeftToRight) &&
  (r.contract.evalOrder.modifierFrames == r.contract.evalOrder.binaryLeftToRight)

/-- The complete request is retained, including every ordered contract table,
optional source identity, caller state, callee context, scope and return slot.
`unitOutcome` and `sourceOutcome` include refusals of the fixed decoders. -/
structure Publication where
  retained : Request
  settings : Source.Settings
  unitOutcome : Option (Source.Syn .unit)
  sourceOutcome : Option SourceProgram

/-- One fixed publication function, not an existentially chosen decoder. -/
def publish (r : Request) : Publication :=
  ⟨r, derivedSettings r, Decode.unit r.contract, Decode.decode r⟩

/-- Derived resolution uses exactly the published generated settings and unit.
`none` stays `none`; no empty unit or program is substituted for a refusal. -/
def Publication.resolution (p : Publication) : Option Source.Resolution :=
  p.unitOutcome.map (Source.resolveUnit p.settings)

/-- Exact outcome fidelity, not successful-Source-program coverage. Equality
of the complete request retains every field, including unsupported metadata. -/
def Faithful (r : Request) (p : Publication) : Prop :=
  p.retained = r ∧ p.settings = derivedSettings r ∧
  p.unitOutcome = Decode.unit r.contract ∧ p.sourceOutcome = Decode.decode r

theorem publish_faithful (r : Request) : Faithful r (publish r) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- No representability or pipeline premise: every request is published. -/
theorem total (r : Request) : ∃ p, p = publish r ∧ Faithful r p :=
  ⟨publish r, rfl, publish_faithful r⟩

theorem successful_domain (r : Request) (o : ProductionOutput) (_ : r.success o) :
    ∃ p, p = publish r ∧ Faithful r p := total r

theorem recover (r : Request) : (publish r).retained = r := rfl

theorem source_some_iff (r : Request) (s : SourceProgram) :
    (publish r).sourceOutcome = some s ↔ Decode.decode r = some s := Iff.rfl

theorem source_none_iff (r : Request) :
    (publish r).sourceOutcome = none ↔ Decode.decode r = none := Iff.rfl

theorem resolution_exact (r : Request) :
    (publish r).resolution =
      (Decode.unit r.contract).map (Source.resolveUnit (derivedSettings r)) := rfl

/-- A visible gap, not a new admission condition. -/
def CoverageGap (r : Request) : Prop := (publish r).sourceOutcome = none

/-- The unchanged successful-production domain includes requests refused by
stage 1 even with an empty body: non-`none` return slots fail its plain guard. -/
theorem successful_refusal (input : ProductionInput) :
    ∃ r : Request, ∃ o : ProductionOutput, r.success o ∧ CoverageGap r := by
  refine ⟨⟨{ vars := [] }, { input with raw := [], returnSlots := some [] }, none⟩,
    ⟨[], input.before⟩, SuccessfulContext.empty_run { input with returnSlots := some [] }, ?_⟩
  simp only [CoverageGap, publish, Decode.decode, Decode.plain,
    Option.isNone_some, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

end Solidity.Correctness.Lowering.Total.Decode.MetadataRepresentation
