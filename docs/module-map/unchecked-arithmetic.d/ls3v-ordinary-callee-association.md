# Ordinary explicit-callee association contract

| Module | Interface |
| --- | --- |
| `Correctness/Lowering/Sim/Match/OrdinaryCalleeV4.lean` | Explicit ordinary reconstruction, actual resolution/frame/body certificates, additive association and initial/frame matching through existing binding APIs. |
| `Examples/Lowering/Sim/OrdinaryCalleeV4.lean` | Exact same-input empty-function-table association, missing-metadata refusal and typed parameter/return capture-renaming controls. |


Advances `Solidity.Goals.loweringBySimulationV3` as the separately scoped H8152
prerequisite. H8211 approves implementation of this contract, subject to substantive review
by both named owners before adoption. It is not a frozen interface or a claim
that the registered goal is proved. Implementation
belongs only in the two assigned new OrdinaryCalleeV4 modules. DiagramV4
composition and universal accepted same-input coverage remain with their owners.

## Producer and declaration identity

Namespace: `Solidity.Correctness.Lowering.Sim.OrdinaryCalleeV4`.
Reuse `ConstructorV4.Site` (tables, registry, settings, scope). No second
resolution, frame binding, capture alignment or renamed-slot implementation.

The exact producer is:

```lean
abbrev Site := ConstructorV4.Site

def produce (site : Site) (C : Solidity.Contract) (d : FunDecl) :
    Option Total.Version.CalleeBinding.Output := do
  let parts ← Total.Decode.Constructor.declarationParts site.tables site.registry C
  Total.Version.CalleeBinding.fromFunctions site.tables site.registry
    site.settings site.scope parts (("", d) :: C.funs) 0
```

The empty model alias is inert: `functionParts` uses the pair's declaration,
while `fromMetadata` uses `d.sourceDecl.name`, callable and mutability. It does
not replace the retained Source identity. Selection is at the absolute index
`1 + (parts.collect (some site.scope)).length` in the actual resolved unit.
The original `C`, `C.funs`, declaration, and lowering request are never changed.
Only the Source reconstruction input has the explicit entry prepended; all
ambient entries retain their order. No original-table membership premise is
introduced. The existing constructor/state prefix retains `C.ctor`, state and
initializers; this is not the constructor producer's replacement of `C.ctor`.

`produce_bound` exports, for each successful output `s`, witnesses
`parts` and `unit` with all of these equations:

- `Constructor.declarationParts site.tables site.registry C = some parts`;
- `Callee.withFunctions site.tables site.registry site.scope parts
  (("", d) :: C.funs) = some unit`;
- `s.source.res = Source.resolveUnit site.settings unit`;
- `Callee.fromMetadata site.tables site.registry site.scope d = some s.declaration`;
- `s.declaration ∈ s.source.res.env.decls`;
- `CalleeBinding.fromResolution (Source.resolveUnit site.settings unit)
  s.declaration = some s`;
- `s.declaration.frame? s.source.res.env = some s.frame`;
- `s.source.prog.body s.declaration = some s.body`;
- `(Source.elabBody s.source.res.env s.declaration).map Subtype.val = some s.body`.

`produce_function` reuses `CalleeBinding.fromFunctions_frame` for
frame correspondence; `produce_header` exposes `fromMetadata_header` /
`functionDecl_faithful` certificates for node/modifier identity: retain the original source metadata and exact function
node, signature, ordered modifier spelling and original body spelling;
`s.frame.names = d.params.map (fun p => some p.1)` and the corresponding return
names; `Callee.Slots d.widths d.params s.frame.ps` and
`Callee.Slots d.widths d.rets s.frame.rs`; actual frame body, `msgValue` and
`inModifier`. Parameters and returns are arbitrary, with precisely the existing
signature decoder's refusal behavior. No empty-body or zero-slot restriction.

## Association inputs and exports

`Witness (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ)` fields:

```lean
site : Site
callee : Total.CalleeRequest
binding : Total.Version.CalleeBinding.Output
selected : siteCallee b.site = some callee
ordinary : callee.constructor = false
produced : produce site u.C callee.declaration = some binding
receipt : @Solidity.Goals.Shrink.Lowering.ProductionV2 productionNames b u
reads : Reads b (AssociationV2.program binding)
aligned : ConstructorV4.CaptureAligned m
slots : ConstructorV4.RenamedSlots m callee binding.frame
typed : StorageTyped b.E u.C
```

`AssocV4 b u m := ConstructorV4.AssocV4 b u m ∨ Nonempty (Witness b u m)`.
This preserves the published constructor and older association branches
verbatim. No shared DiagramV4 definition is edited or automatically retargeted.
Exports: `of_constructor`, exact `loop_iff`, `Witness.lowered`,
`Witness.checked`, `Witness.placement`, alignment/storage projections,
`initial_matching` and `frame_matching`. The ordinary lowering export retains
`b.input.raw = callee.declaration.body` and the existing
`Total.SuccessfulCalleeBodyRun` with constructor **false**, actual names,
selfFrame, locals, input scope, complete before state and exact output raw/after
state. The full receipt remains available: return slots, callee scope, counter,
both memo states, elaboration output, program and caller names are not erased.
The original `calleeBody` producer is not changed, so its full `Except`
behavior is unchanged. The new Source reconstruction has the complete `Option`
result above, including every component refusal; no equivalence between
`calleeBody` refusals and reconstruction refusals is asserted.

`CaptureAligned` allows target captures through its existing thinning; it is
not replaced by equal context lengths. `RenamedSlots` selects the actual first
typed target index after production renaming. These are explicit input relations,
not conclusions of mere producer success. Frame matching quantifies over every
Source state and transactional frame with the existing static/checked premises.

The association export signatures below fix declaration identities for review
(implicit `b`, `u`, `m` have the types in `Witness`):

```lean
theorem of_constructor (h : ConstructorV4.AssocV4 b u m) : AssocV4 b u m

theorem loop_iff (hl : b.site = .loop) :
  AssocV4 b u m ↔ UncheckedV2.AssocV3 b u m

theorem AssocV4.captureAligned (h : AssocV4 b u m) :
  ConstructorV4.CaptureAligned m

theorem AssocV4.storageTyped (h : AssocV4 b u m) : StorageTyped b.E u.C

theorem Witness.lowered (w : Witness b u m) :
  b.input.raw = w.callee.declaration.body ∧
  Total.SuccessfulCalleeBodyRun productionNames u.C w.callee.declaration
    w.callee.names false w.callee.selfFrame w.callee.locals
    b.input.scope b.input.before ⟨u.output.raw, u.output.afterLower⟩

theorem Witness.checked (w : Witness b u m) :
  u.output.elabScope.unchecked = false

theorem Witness.placement (w : Witness b u m) :
  u.Γ = (@ECtx.toNCtx productionNames w.callee.locals).ctx ∧
  u.output.names = (@ECtx.toNCtx productionNames w.callee.locals).names

theorem initial_matching (h : AssocV4 b u m) (src : Source.EMState b.E b.ctx) :
  ∃ tgt : State u.C u.Γ,
    m.Related (fun τ v => valRel τ v) src.1 tgt.env ∧ globRel src.2 tgt

theorem frame_matching (h : AssocV4 b u m) (G : Source.Glob b.E) (F : Source.Fr)
    (static : F.static = false) (checked : F.checked = true)
    (src : Source.EMState b.E b.ctx) :
  ∃ tgt : State u.C u.Γ,
    m.Related (fun τ v => valRel τ v) src.1 tgt.env ∧
    globRel src.2 tgt ∧ frameRel G F tgt
```

## Exact remaining obligations and controls

Producer success does not prove `Reads`, storage typing, capture alignment or
renamed slots for an arbitrary accepted lowering input. In particular, `Reads`
observes resolved items, not modifier execution. Source calls resolve in the
newly assembled unit; indexed selection does not prove ambient lookup equivalence
or alias agreement. Duplicate retained identities can affect resolution; this
producer does not filter or deduplicate them. Modifier definitions, inherited
entries and unsupported retained metadata remain the existing reconstruction
gaps. None becomes an exclusion from the consumer's universal coverage theorem.
No universal producer success, coverage or simulation premise is added.

Required controls use the exact `CoverageV3.Callee.ordinaryBody` and
`constructorEmitted`, its existing `ordinary_production` receipt (with its
unchanged `elabKernelTotal` premise) and `constructor_accepted`. The Source body
may change only via proved `SameInput`; the ordinary site flag stays false and
the emitted function table stays empty. This must yield the new association,
while the frozen `ordinary_no_sameInput` counterexample remains intact for V3.
The control conclusion is `∃ b' m, b'.SameInput ordinaryBody ∧
AssocV4 b' constructorEmitted m`, under the unchanged kernel-totality premise.
Additional kernel controls cover nonempty parameter/return slots with a typed
capture and renaming, and an actual `produce = none` refusal (absent retained
source metadata). They do not prove universal coverage or EVM execution.

Before interface adoption, obtain substantive review of this exact contract
from `ls3v-additive-diagram-association-rest` and `ls3b-coverage-v3-callee`.
The helper implements these exports and controls within 500 net Lean lines;
run H6446 generators, per-file lean-verify, serial checkpoint/touched/full gates,
standard axiom audit and independent read-only finder/skeptic review. Under R12/H6446,
generated roots and combined maps are regenerated and committed when needed;
never hand-edit them. The semantic implementation remains in the assigned files.
