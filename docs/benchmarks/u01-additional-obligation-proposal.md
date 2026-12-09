# U01 additional ERC20 initialization obligation proposal

This is the bounded proposal requested by H4965. The formula, expected-verdict
policy, acceptance mapping and producer interface below require user approval
before implementation. No formula has been compiled or proved. This proposal
covers only the selected ERC20 constructor; every other approved U01 member and
all original production obligations remain in scope and unfinished.

## Frozen identity and ordinary behavior

The selected input is
`tests/migration/solkey/keyext.solidity.examples/real-world/ERC20.sol`, SHA256
`4c4ec559d94bbe6bc02900964a074496f37e2c0b8f5bb49a4f632140658cba0c`,
contract `ERC20`, signature `constructor(string,string,uint8)`.
The original bytes and `@custom:key skip` annotation remain unchanged. The
ordinary row remains skipped, with its original tag, source declaration identity
and oracle. No generic skip override or replacement source is proposed.

Bind the additional request to the frozen source-unit identity, original source
hash, contract, compiler and complete compilation identity, fixture hash, source
AST declaration ID and exact signature. A source ID or function name alone is
insufficient. `ImportedNormalizationCaptureV1` binds fixture bytes and an actual
reader result through `context.read = .ok result`; it does not certify
source-to-fixture compilation. The producer must preserve that separate binding.

## Proposed exact target

Use the unchanged imported constructor call program and existing
`Problem.deployUpd`. After deployment, require one combined postcondition:

- Storage `name` and `symbol` have the exact pre-execution byte contents of the
  corresponding input strings: equal lengths and equal elements at every valid
  index. Pointer equality and hash equality do not suffice.
- Storage `decimals` equals the pre-execution `_decimals` value.
- Storage `totalSupply` is zero.
- Every modeled `balanceOf[a]` and `allowance[a][b]` is zero, with both keys
  ranging over the entire `PrimTy.uint.Denote`, without a 160-bit key guard.

The conjunction is under one diamond execution. Separately quantified diamonds
must not select different executions. Existing diamond halt/out-of-gas treatment
is unchanged. This is an intrinsic-model target, not an external EVM claim.

Preserve `Fml.refInputs` and the captured constructor's exact `Problem.callPre`,
including its existing uint8 and byte-element decoder ranges and 160-bit self
address condition. For this nonpayable constructor, existing construction uses
`noValue = false`, `boundValue = false`, and `boundSelfAddress = true`. In
particular, do not add `msg.value = 0`, a fixed self address, a length or gas cap,
distinct input references, storage well-formedness or initialized storage as a
premise. Aliased input strings remain included.

## Typed construction for review

The following is uncompiled design notation, not a checked Lean declaration.
Let `R := RefTy.array (.prim .uint)`,
`Γ := [LTy.val .uint, LTy.mem R, LTy.mem R]`, and
`G := LTy.val .uint :: LTy.old :: Γ`. Contexts are innermost first: decimals is
`.here`, symbol is `.there .here`, and name is `.there (.there .here)`.
Check the captured parameter names, order and types before using these indices.

Check actual `C.rootType` equalities for the two byte-array roots, decimals and
totalSupply uint roots, balanceOf mapping and allowance nested mapping. Retain
binding to the complete captured source layout, including original width and
string metadata erased by some intrinsic root types. Do not guess root offsets or trust
caller-supplied layout strings.

Construct a ghost storage value with existing `Op2.copyMem` and `Op3.save`:

```text
nameCopy   := app2 copyMem (app0 memory) (pvI nameIndex)
symbolCopy := app2 copyMem (app0 memory) (pvI symbolIndex)
snap := app3 save (app3 save (app0 mtSt) nameRoot nameCopy)
                 symbolRoot symbolCopy
Ughost := Upd.decl
            (Upd.decl Upd.nil ghostStorage (Rhs.store snap))
            ghostDecimals (Rhs.val (Tm.pvV decimalsIndex))
```

`Ughost : Upd C Γ G`. Its parallel right-hand sides read the original `Γ`.
It does not assign real storage or memory. Preserve immutable byte contents,
not references into mutable input memory.

For `P : Prog C Γ Γout`, use the actual result of weakening:

```text
h : Thin Γ G := .drop (.drop .refl)
⟨Δ, hOut, Pg⟩ := P.wk h
keepInput := Thin.ofExt Pg.ext : Thin G Δ
ghostDecimalsIndex := Idx.wk keepInput .here
ghostStorageIndex := Idx.wk keepInput (.there .here)
```

Do not assume `Δ = G`. Retain `hOut` for the execution-agreement proof via
`Prog.run_wk`. Do not use `Fml.wkD`, whose failed weakening can default to `tt`.

Build `Post : Fml C Δ` using `Op2.len`, `Op2.find`, `Op2.at` and primitive-value
`Fml.eq`. Use `IndexTy.arr ArrTy.dyn` for byte arrays and `IndexTy.map` for
mapping keys. Weaken typed terms/indices under each `Fml.all` binder using the
existing checked thinning operations. Read the snapshots through `Tm.pvS`.

The complete proposed formula has this shape:

```text
bind diamond _name (mem R)
  (bind diamond _symbol (mem R)
    (all _decimals uint
      (refInputs Γ → existingCallPre Γ →
        upd diamond Ughost
          (upd diamond (Problem.deployUpd C)
            (modal diamond Pg Frames.nil Post)))))
```

Snapshot totality and content preservation are proof obligations, never new
premises. `copyMem` uses partial `HRef.ofId?`; `save` uses partial `Storage.write`
and its reference-overlay behavior. Prove these succeed and preserve the exact
contents from the unchanged domain. If they do not, report the counterexample
or design failure instead of weakening the domain or postcondition.

## Fixed declaration API

Proposed new module:
Solidity/Frontend/AdditionalConstructorInitializationV1.lean.
Proposed fixed command implementation signature:

```lean
declareAdditionalConstructorInitializationV1
  (N : Lean.Name) (sourceId : Int) (declaration : Lean.Name) :
  CommandElabM Unit
```

Request the existing normalization capture before ordinary import. Validate its
exact frozen identity, constructor and layout against the actual imported
contract. The ordinary skipped constructor is not exported as `N.constructor`;
elaborate the unchanged constructor call through the existing parameter-context
and constructor-elaboration route into fresh program/formula declaration names
using the unchanged imported contract constant `N`. Reject
missing capture, constructor members, mismatched layout/context or declaration
identity. Never overwrite the ordinary report, problem table or skip branch.
The API accepts neither an arbitrary replacement formula nor a new input domain.

The proposed public reconstruction route is explicit:

1. Retrieve `importedNormalizationCaptureV1? N` and its `capture.result.1.ctor`.
2. Validate the original constructor identity/signature/tag/parameters and that
   the actual ordinary report row remains skipped with tag skip.
3. Evaluate the already imported contract constant `N` as `C : Contract` using
   the existing `evalExpr Contract` route; do not rebuild a contract from text.
4. Require `C.ctor = some d`, then call public `FunDecl.paramCtx d`.
5. Form `raw := [RawStmt.call (.name "constructor")
   (f.params.map (fun (x, _) => RawExpr.name x))]` and call public
   `elabProgAtS.go C 0 raw (parameterContext, RawStmt.maxIdxs raw + 1)
   (source := true)`.
6. Check the resulting input context is the reviewed `Γ`; preserve its actual
   output context. Public `Prog.define` declares the fresh program using the
   same contract constant. Public `Fml.quote` and existing kernel-checked
   declaration machinery declare the formula.

This route uses existing public APIs and needs no `Solidity/Frontend/Import.lean` or `Solidity/Syntax/Quote.lean`
edit. Missing/failed constructor import must reject, without the importer's
`getD` fallback. It uses `Problem.deployUpd` and the constructor-call program,
not the separately guarded `Contract.deployT` endpoint.

## Versioned producer and report proposal

Preserve all existing ordinary APIs and default dispatch. Proposed additive
JavaScript discovery API:

```text
discoverAdditionalSnapshot(snapshot, source, options)
```

Return additional requests separately from `discoverSnapshot` and its ordinary
skipped row. The proposed request record is:

```json
{
  "requestVersion": 2,
  "sourceId": 123,
  "function": "constructor",
  "signature": "constructor(string,string,uint8)",
  "obligationKind": "erc20-constructor-initialization",
  "obligationVersion": 1,
  "reading": "solc"
}
```

`123` is illustrative; use the actual frozen source declaration ID. The
surrounding request identity must contain all source/compiler/fixture bindings
specified above. Reject mismatched or missing fields before verification.

Add a dedicated Lean export command taking the exact formula declaration made
by the fixed API. Export that `Fml C []` constant without rerunning `testFormula`,
changing tags or inferring a clean-tail premise. Add separate versioned dispatch
keyed by `(sourceId, obligationKind, obligationVersion)`, with exact signature
and reading validation. Existing dispatch selects only by sourceId and cannot
represent both rows safely; retain it unchanged for ordinary requests.

Both modes consume the same declared formula. Certified output requires an
exact-goal theorem and the existing transitive axiom audit. Native output stays
`verification: "native"` and establishes no theorem. Include the additional
selector/version in native artifact keys, request hashes and strict response
validation. Pretty-printed obligation text is not a sufficient formula identity.

Additional result fields are `requestVersion`, `obligationKind`,
`obligationVersion`, `sourceId`, `function`, `signature`,
`ordinaryStatus: "skipped"`, `ordinaryTag: "skip"`, `reading`,
`formulaDeclaration`, `formulaArtifactIdentity`, `verification` and `status`.
The formula artifact identity binds the generated formula artifact and its
implementation/import identities. Proposed deterministic encoding is SHA256 of
UTF-8 canonical JSON with sorted object keys: schema/recipe version, fully
qualified formula declaration, generated formula-file hash, exact frozen input
identity, and a sorted complete implementation/import dependency digest map.
Both modes must validate that same record; a matching field name or pretty
printer output does not establish exact-goal agreement. Certified theorem
statement equality and its axiom audit remain independently required. Native
output must not contain certified-only
theorem/audit claims. Keep errors, unsupported results, crashes, timeouts,
pending proofs and missing telemetry distinguishable and incomplete.

This proposal uses the ordinary compiled native checker for the additional
fast result. It does not silently send additional requests through the existing
sourceId-only extended-native `#fast_meta` route. If that checker cannot handle
the exact formula, return unsupported and retain the completeness blocker.
Extending the meta route would require its own reviewed explicit design.

## Acceptance mapping proposed for approval

Proposed additional expected verdicts are native/proved and certified/proved;
neither has been obtained. Retain the ordinary skipped row as a distinct
reported fact. Only explicit approval of this mapping would allow the separate
additional target to satisfy this selected constructor's verification requirement.
Until then, the constructor remains incomplete.

Keep one approved declaration/mode measurement unit and the approved repetitions
and denominator. That unit must include the complete ordinary import/report and
additional declaration/verification work, every required kernel submission, and
simultaneous process-tree RSS. Auxiliary report rows do not create extra budget
units or permit dropping costs. No number, allowance, baseline or approved
phase accounting changes. Missing producer/telemetry support blocks acceptance.

## Exact implementation paths requiring approval

The new target and purpose-specific producer work require explicit approval;
existing telemetry leases alone do not authorize this API expansion:

- Solidity/Frontend/AdditionalConstructorInitializationV1.lean (new fixed recipe).
- Solidity/Examples/Frontend/AdditionalConstructorInitializationV1.lean (new controls).
- `docs/module-map/frontend.d/u01-additional-constructor.md` (new area row).
- `Solidity/Frontend/Testing.lean` and `scripts/test-solidity.mjs` (separate certified report route).
- `Solidity/Tools/FastMode/Engine.lean` (additive export and versioned dispatch).
- `scripts/verify-source.mjs` and `scripts/verify-native.mjs` (additional discovery, identity, cache and response checks).
- Tests and fixtures only under the existing `scripts/bench/` lease.

Normal registration generates roots. No edits to `Solidity/Syntax/Quote.lean`,
ordinary v1 statements, skip tags or frozen sources are proposed. All current
proof/resource limits and ordinary gates remain. Required validation includes
identity rejection, ordinary off/on equivalence, exact formula agreement,
snapshot totality/content proofs, actual two-mode outcomes, full telemetry and
all original complete-suite acceptance checks. A successful ERC20 case alone
cannot complete U01.

## Source basis

The design uses `Scope.lean` contexts/thinnings, `Syntax/Scoped.lean` `Prog.wk`
and `Prog.ext`, `Semantics/RunWk.lean`, `Calculus/Fml.lean`, `Signature.lean`,
`Semantics/Heap.lean`, `Semantics/Storage/Ops.lean`, `Calculus/Problem.lean`,
`Frontend/Problems.lean`, `Frontend/Import.lean` normalization capture and
constructor route, and the actual native Engine/source/native producer APIs.
The typed notation above has not been elaborated and does not establish truth,
kernel acceptance, budget feasibility or producer support.
