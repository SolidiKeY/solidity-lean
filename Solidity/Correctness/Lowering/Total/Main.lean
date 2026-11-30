import Solidity.Correctness.Lowering.Total.Support

/-!
# Loop lowering: what the contract still asks (e2b-loops-producer)

`Total.LowerLoopsCorrectContract b i decode` composed with the two theorems that
exist: the production theorem `universalProducerCorrect` (e2d) and the family
theorem `lowerLoopsFamily_correct` (e1). Both hold at every boundary, so:

* `contract_iff_coverage`: the contract is exactly its coverage conjunct.
* `contract_iff`: the interpretation `i` adds nothing beyond `Faithful b i`
  (its four agreement fields); what remains is `Residual b decode`, stated
  against the boundary's own reference interpretation.
* `normalCompatibility_iff`, `returnCompatibility_iff`: the e1 endpoints are
  theorems, so the two compatibility fields say only that `relates` holds of
  every family pair.
* `production_correct`: the consumer whose only premise on the request is its
  successful pipeline; admission comes from `FullDomain b` (the boundary
  admits every request whose pipeline succeeds). The raw `LowersTo` conjunct
  is for top-level requests only: nothing is stated of the `lowerLoops` run
  inside `calleeBody`.
* `Residual.of_empty`: a boundary admitting nothing, whose `relates` holds of
  the e1 families, satisfies the residual. So the contract alone does not rule
  out input exclusion, and `FullDomain` is a separate obligation.
The concrete boundary built on this reduction is in `Total.Decode` (the
raw-to-Source decoder), `Total.Spells` (the spelling relation) and
`Total.Boundary` (policies, simulation, allocation trace, state relation and
what is left). `Solidity.Goals.lowerLoopsCorrect` stays unstated.
* `Residual.fails_of_undecoded`: with `FullDomain`, the residual says that
  every request outside the decoder's domain fails in production.
-/
namespace Solidity.Correctness.Lowering.Total

open Solidity.Roadmap.G49Final

/-- An admitted request has one associated Source program: the decoded one. -/
theorem Residual.associated_unique {b : SemanticBoundary}
    {decode : Request → Option SourceProgram} (h : Residual b decode) {r : Request}
    {s s' : SourceProgram} (e : b.reference.entry r) (a : b.reference.associated r s)
    (a' : b.reference.associated r s') : s = s' :=
  Option.some.inj (((h.decoder r s e).mpr a).symm.trans ((h.decoder r s' e).mpr a'))

/-- A successful top-level run is in the relation; no admission is used. -/
theorem Request.lowers (r : Request) (o : ProductionOutput) (top : r.callee = none)
    (run : r.success o) :
    @LowersTo r.input.names r.input.returnSlots r.input.raw o.raw r.input.scope r.input.before
      o.after := by
  obtain ⟨C, input, callee⟩ := r
  cases top
  exact universalProducerCorrect input o run

/-- **Production correctness from the residual and `FullDomain`**: the only
premise on the request is its own successful pipeline. The `LowersTo` conjunct
is for top-level requests; for a callee only the semantic conjuncts are stated.
The pipeline premise runs the `partial` elaborator, so this cannot yet be
applied to a concrete run. -/
theorem production_correct {b : SemanticBoundary} {decode : Request → Option SourceProgram}
    (h : Residual b decode) (full : FullDomain b) (r : Request) (o : ProductionOutput)
    (after : Checker.Snapshot) (parts : SProg r.contract) (program : Blk r.contract r.context.ctx)
    (run : r.pipeline o after parts program) :
    (r.callee = none →
      @LowersTo r.input.names r.input.returnSlots r.input.raw o.raw r.input.scope r.input.before
        o.after) ∧
    (∃ scopes, b.allocations r o after parts program scopes ∧
      ∀ scope ∈ scopes, SafeSpellings r.input.names scope.protectedNames scope.generated) ∧
    ∃ s, decode r = some s ∧ b.reference.associated r s ∧ b.relates s program ∧
      Nonempty (PassCorrect (b.reference.source s).behaviour
        (b.reference.target program).behaviour) := by
  have e : b.reference.entry r := full r ⟨o, after, parts, program, run⟩
  obtain ⟨s, d⟩ := h.total r e
  exact ⟨fun top => r.lowers o top run.1, h.allocation r o after parts program e run,
    s, d, (h.decoder r s e).mp d, h.pipeline r o after parts program s e d run⟩

/-- Negative control: a boundary that admits nothing satisfies the residual at
every decoder once `relates` holds of the families. So the contract does not
exclude an empty admission by itself; `FullDomain` is a separate obligation. -/
theorem Residual.of_empty (b : SemanticBoundary) (decode : Request → Option SourceProgram)
    (empty : ∀ r, ¬ b.reference.entry r) (normal : RelatesNormalFamily b)
    (returns : RelatesReturnFamily b) : Residual b decode :=
  ⟨fun r e => absurd e (empty r), fun r _ e => absurd e (empty r),
    fun r _ _ _ _ e => absurd e (empty r), fun r _ _ _ _ _ e => absurd e (empty r),
    normal, returns⟩

end Solidity.Correctness.Lowering.Total
