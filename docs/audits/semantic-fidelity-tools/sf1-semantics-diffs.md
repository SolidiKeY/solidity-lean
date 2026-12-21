# Semantic fidelity of historical semantics changes

Structural history review covers 1,161 nonmerge changes and 241 merge candidates
through 2026-10-11 inclusive. It is not exhaustive external conformance or proof
verification: unresolved semantic comparisons are UNVERIFIABLE, not clean.

## Decision standard

Compare each changed executable definition, inductive transition and calculus
premise with external Solidity meaning. Proof-only changes can be clean with
respect to *changing semantics* without establishing that their unchanged model
matches Solidity. A compiler proof or backend agreement is never an external
oracle. Prioritize commits also changing Backend, Lowering or Correctness, but
co-change alone does not establish that a proof failed or that an author changed
semantics to accommodate it. Trace that claim separately in commit history.

Assumed: inspect master history through the fetched tip as well as the assigned
base, because the task explicitly asks for master history newest first. The lane
starts at `203da071f130006167665108435788785007c44e`; the inspected master tip is
`cd057e2363377976d39ea886042f0f40cbce0863`. Nonmerge changes and merge-resolution
changes both require review; skipping merges cannot establish complete coverage.

Reuse `../direction.md` for statement-audit boundaries and
`../../solc-alignment.md` for documented deviations. A listed deviation is not a
new finding unless its listing hides a compiler bug. The requested
`docs/audits/semantic-fidelity.md` is absent at both the assigned base and the
inspected master tip; its method cannot be reconstructed by guessing. Existing
Counterexamples and rt-/df work were used for targeted deduplication below.

## Findings

Two typing mismatches are confirmed below. No evidence yet establishes
that a compiler proof was closed by changing semantics, and no new
`vacuous-theorem` claim is made. Historical errors already repaired are labeled
as such; they are not current-head defects.

| Commit | File:declaration | What changed | Outside source and required behavior | Severity and status | Separating Solidity |
|---|---|---|---|---|---|
| `bde48551e62f1240d6092051499ae47126e78d1f` | `Solidity/Source/Typing.lean:STy.common`, reached by `Typed.inferN` and frontend `inlineOne` | Introduces fallback from the raw first element to the next element's mobile type. Rational `1` thereby converts to `int8`, and `[1,-1]` is admitted as `int8[2]`. | [solc v0.8.30 reference types, inline arrays](https://github.com/ethereum/solidity/blob/v0.8.30/docs/types/reference-types.rst#array-literals): explicitly rejects `[1,-1]` because its mobile types are `uint8` and `int8`, which cannot implicitly convert to each other. | **wrong-semantics**, historical type admission; fixed by `bcecaa13e6b8fef881c20c247a49a01b8dca79fb`, which tests `a.mobile.implicit B b.mobile`. Compiler-accommodation motive **UNVERIFIABLE**. | `contract C { function f() external pure returns (int8) { return [1,-1][0]; } }` |
| `022f21af03d40d82e3dff14caad673a8e538f9bc` | `Solidity/Source/Typing.lean:Ctx.decodeTys`, later `Source/ExpressionTyping.lean:Ctx.decodeTys` | Adds a non-tuple fallback `e.typeExprs Γ`. This accepts a bare elementary type in the second argument of `abi.decode`; parser and inference retain that distinction. | [solc v0.8.30 TypeChecker](https://github.com/ethereum/solidity/blob/v0.8.30/libsolidity/analysis/TypeChecker.cpp), `typeCheckABIDecodeAndRetrieveReturnType`: requires a tuple of types (error 6444). A singleton needs `(uint256)`. | **wrong-semantics**, source typing; fallback remains at the inspected head. Complete production endpoint admission and compiler-accommodation motive **UNVERIFIABLE**. | `contract C { function f(bytes memory b) public pure returns(uint) { return abi.decode(b,uint256); } }` |
| `e5ef8cee4f90b2d55b36259c65b453e90b15bd96`, retained by `acb3e6fb73edb28786ea8a696c98419b4f16ad25` | `Solidity/Source/Eval.lean:callAddr` | Depth rejection precedes static-context/nonzero-value rejection. At depth 1024 a static value CALL can return failure to its caller rather than exceptionally halting the executing frame. | [execution-specs Cancun CALL](https://github.com/ethereum/execution-specs/blob/master/src/ethereum/forks/cancun/vm/instructions/system.py): static nonzero value raises `WriteInStaticContext` before generic call depth handling. | **suspicious** model-state ordering; reachable transaction witness under gas limits and compiler-accommodation motive **UNVERIFIABLE**. | In a static frame already at depth 1024, `payable(address(0x1234)).send(1); return 7;` ignores model depth failure and continues, whereas EVM static violation aborts that frame. This is a conditional frame sketch, not an executed or demonstrated reachable Solidity program. |

The introducing checkpoint already contains a `Source/InlineExamples.lean`
`#guard` expecting rejection, contradicting its definition, and says checks are
in progress. The correction follows nine minutes later. This audit does not
claim that the erroneous checkpoint built, that an endpoint correctness theorem
was proved over it. Neither implicated
commit touches Backend, Lowering or Correctness. Historical alignment notes list
other inline-array restrictions, not this acceptance; the source-soundness note
incorrectly asserts rejection. Existing rt-source/rt-typing and Counterexamples
searches did not duplicate this finding. Finder and independent skeptic both
traced the raw-type path and retained only this narrow historical conclusion.

The decode finder traced `Frontend/Checked/Parser` (bare `.elemType` versus
parenthesized `.tuple`), `Source/Infer.inferDecode`, `Frontend/Static/Infer.abiDecodeRes`
and `Typed.abiDecode`; an independent skeptic confirmed that path. This is a
source typing discrepancy, not a demonstrated compiled-bytecode counterexample.
No duplicate was found in the prior alignment, rt-source or Counterexamples work.

External compiler checks used official solc 0.8.30+commit.73712a01, both legacy
and viaIR settings: `[1,-1]` fails with 6378; `[int8(1),-1]` compiles. Bare
`abi.decode(b,uint256)` fails with 6444 and 5132; `abi.decode(b,(uint256))`
compiles. These are compiler acceptance checks, not EVM execution or Lean proofs.
Reproduce them with `python3 docs/audits/semantic-fidelity-tools/sf1*/check-external-typing.py /path/to/solc-0.8.30`; the checker requires the pinned compiler version and writes no receipts into the repository.

## Checked changes and limits

| Commit | Declaration | Change and external comparison | Disposition |
|---|---|---|---|
| `d83bc4d7c98e733e4cf9c58041baeed327e5b0ad` | `Solidity/Semantics/FrameExecution/Assignment.lean:assign` | Adds a separate static-mode assignment operation. After successful RHS/location evaluation, refuses a reached storage write, even if unchanged. Ordinary-call mode delegates to the existing assignment. Solidity 0.8.30 documentation classifies writing state variables as state modifying and describes STATICCALL enforcement. The execution-specs Cancun `sstore` checks `is_static` and raises `WriteInStaticContext` before `set_storage`, without an exemption for unchanged values. | Clean for the narrow refusal-of-reached-write behavior. UNVERIFIABLE for exact gas/error equivalence and operand schedule; this is not a complete framed interpreter or Source/compiler theorem. |

External sources:

- [solc v0.8.30, View Functions](https://github.com/ethereum/solidity/blob/v0.8.30/docs/contracts/functions.rst#view-functions).
- [execution-specs, Cancun storage instructions](https://github.com/ethereum/execution-specs/blob/master/src/ethereum/forks/cancun/vm/instructions/storage.py), `sstore`. This link is moving, so its observed text supports only the specific rule quoted above, not a pinned execution experiment.

A small external probe for the narrow static-write rule (not executed here):

```solidity
pragma solidity ^0.8.30;
contract StaticWrite {
    uint x;
    function write() external { x = 1; }
    function probe() external view returns (bool ok) {
        (ok,) = address(this).staticcall(abi.encodeWithSignature("write()"));
    }
}
```

`probe()` must return false when the call reaches SSTORE. This probe does not
establish exact revert data, gas consumption, or the model operand order.

## Additional checked changes

The following are clean only with respect to introducing a changed executable
Solidity meaning. They do not prove external conformance of the inherited model.

| Commits | Inspected change | Conclusion |
|---|---|---|
| `2ebc24b08c920b81ea7fd413c6d9c24a7efd168f`, `9abbcc9a6226b34d1cc90b7c474abfd37b17dc4a`, `973760c79eb01f4c1ebf13400c1f2d9c6de74a6c`, `89a1f07070fda3f9765b900f33fc5923d7657ea5`, `2ebb5824bdc7641e75182d526c38213e9d166170`, `f94dc3c0e863684ae227c9df59ee099b517e9441` | Event-prefix predicates, selector adapters and proofs. | No evaluator change in these patches. |
| `14c7867aebb94cf408b88f3ceeee709675b4e122`, `0809808b4bd1a1337de083e4be55b77488eb64ec`, `3d58a121a758816ad25d604769694890564d7ef1`, `7eb14b91bb06336b838256e4bf5275dc8e17e473`, `9dac3b52c12709b6f019fe3cd9577903c0cc9593` | Proof-body repairs and an additive helper lemma. | No changed evaluator or theorem premise identified. |
| `d2d861d4fd4e90223cfc0f6f66a034dcbdd9c7b2`, `65ff7fc9ad3baf84f30e77ab5da96698210f26a0` | Additive legacy-preservation proofs. The latter keeps original placeholders, plans and calldata-knowledge flags, with full result/state equality. | No external Solidity fidelity follows from this internal equality. |
| `6aa3bcbd3a556015e5722952c09e96212b2a31fe`, `e0c5255179249ae9808bd932ffafb262a6325ad3` | Reachability comments and example controls. | No evaluator change. |
| `68a3ff07c64591f380d959ec380529484edaa117` | `Source/CalldataNestedCopyControls.lean:dynamic_elements_stuck` records an existing refusal. | Added control exposes a copy gap; it does not change copying to fit a compiler. The underlying complete external equivalence is UNVERIFIABLE. |
| `32bc4776f42a7822166d4a4b1cd0cb35ff79ae42` | Source/CalldataStaticCopyControls.lean (deleted; no longer checked) comment clarifies typed reachability. Same commit removes a stale backend gap theorem. | In-scope change is documentation only; the copy implementation change has external-equivalence limits recorded in the historical cohorts below. Co-change is not proof of accommodation. |

AssumptionV2 additions examined: `d9ebb80e231d479460c5194398275d478499c291`,
`bcfd89a33384af900e2f9b6d2c99be4b2e66bb84`,
`826df25c623abe91621e041aeb04232aa34122e2`,
`e22506fcceb13a87044b3c292ea18b041c9881bf`,
`e94ef42e8ec414e14afe36b6ea5456c279419953`, and
`13601de39efe5fedbff518fedebcfaf1699bd249`. These introduce an annotation language,
replace its pure guard with an effectful typed boolean expression and distinguish
annotation refusal from ordinary source failure. `Stmt.erase` explicitly denies
preservation for annotated executions. Solidity has no corresponding `assume`
construct. Treating annotation erasure alone as a Solidity counterexample would
be unsupported. Any claim that these annotations model unchanged Solidity is
UNVERIFIABLE without an external binding argument; none is inferred here.

The static assignment maps refusal to model `.revert`; EVM
`WriteInStaticContext` is an exceptional halt, not the REVERT opcode. The narrow
clean classification above does not equate these outcomes or their gas effects.

## Merge-resolution checks

The history query includes merges, not just lane commits. For the inspected
master tip, `git log --since=2026-10-11T00:00:00Z --merges --format=%H --
Solidity/Semantics Solidity/Source Solidity/Typing Solidity/Calculus` selects
241 merge candidates. `git show --remerge-diff` has an in-scope patch for 24;
the other 217 have no in-scope difference from Git's reconstructed merge.
That is a merge-resolution check, not external validation of their inherited
parents. Parent changes remain subject to the chronological audit.

| Merge commits | Resolution reviewed | Conclusion |
|---|---|---|
| `9e30f0b65ff0` | Deletes `EventSuccessor.family_step` corollary; successor/evaluators unchanged. | No executable semantics change. |
| `8c5cc79c2357` | Keeps generalized `source_cons_normal_run` instead of same-context private lemma; adapts callers. | Proof interface choice, not evaluator change. |
| `febf70a6ba99` | `CallbackDerive.movesAt` combines live-formula callback inspection with weak-head normalization. | Proof search changes; no rule premise or transition equation changed. |
| `67576ad839b5` | Explicit proof types and dependent equality binders in written-hash certificates. | Proof elaboration repair; no hashing or observation equation change. |
| `6ef20e1223f9`, `127c2ee59de1`, `b6e05eb63cd4` | Combine decision-procedure fallbacks/imports and their proof adapters. | No Solidity transition or calculus rule meaning change; inherited decision claims not externally recertified. |
| `2ee846384576`, `738fdc7791bc`, `c6491d36e319`, `02b1ab418025`, `209854fcef18`, `622e132b0b31`, `38ea2a4ede9d`, `fa25431f9b96`, `fa316863c03f` | Whitespace, feature numbering, documentation and merged imports. | No semantic equation change in the resolution. |
| `23d23377414c` | Resolve decision imports to `MemHoist` plus `KIntBinder`; feature-number comments. | No rule/transition change. |
| `de68527b0fce` | Array-reduction proof search uses computed `readBudget` and adjusts completeness coverage predicate. | Changes solver coverage, not Solidity behavior or rule semantics; no external runtime claim inferred. |
| `94bdea9f7c11` | Combines fresh-index tracking with conditional branch hypotheses and negative-modal proof search in `ProvesDerive`. | Proof-search adapter; no new Solidity transition or changed rule constructor. |
| `7b7c3bb1c0e8` | Removes obsolete untyped equivalence/havoc helper lemmas. | No evaluator change. |
| `cebf18808c5c` | Unifies duplicate specification/notation formula resolvers, passes the same empty type hint at specification call sites. | No Solidity rule semantics change. |

The three larger resolutions were also inspected:

| Merge | Resolution | Conclusion |
|---|---|---|
| `b4e3bf01d1c0da23973878a365bcc05591a37136` | `Eval.indexLoc` retains `cdIndexLoc` with the same cases/stride/fallback as the inline parent branch; horizon definitions move, copy proofs adapt. | No novel execution meaning in this resolution. |
| `adb43441bdf6099e8c6880fad6b039f30aa90ea0` | `MemInst`, `MemNegPrep`, `MemObserve` replace dependent matches by recursor views with reconstruction certificates. | Read/arithmetic equations and accepted rule shapes retained. |
| `8ff7f2d1d42ebba49bae98b1c04c7fcb00f4d6c1` | Typed proof implementations replace erased alternatives. `Lands` state/local/update helpers compared to both parents. | Inspected operational helpers each match a parent; remaining changes repair proofs. |

All 24 nonempty merge-resolution patches are now classified. Short commit names
in this section resolve uniquely in the inspected repository. Reconstructed
merge equality does not prove Solidity fidelity of the parents.

## Completed recent-history classification

At the pinned master tip, the exact UTC date windows December 1–6 (72 nonmerge
commits) and November 15–30 (99) have been classified. This is inspection of
semantic changes, not independent checking of every proof body. The complete
sets can be regenerated with `git log --no-merges --since=STARTT00:00:00Z
--until=ENDT23:59:59Z cd057e2363377976d39ea886042f0f40cbce0863 --
Solidity/Semantics Solidity/Source Solidity/Typing Solidity/Calculus`.

December's remaining additions close the 18 annotated recursive callbacks
(`ca3f6c996f56`), implement decorated control (`988119f2fa47`), items/loops
(`b7eba4f289cd`), modifiers/placeholders (`9ee063b2a0c5`), frame/dispatch
(`56031346c532`), builtin/payment/environment callbacks (`65699fd77d64`),
expressions (`6311a80b7446`), and operand/location evaluation (`700759193eb5`).
Original Source evaluators are unchanged. Other changes add/remove proof helpers,
controls, event-prefix predicates and refusal traversal. Annotation refusal is
not silently identified with Solidity revert.

[solc control structures](https://github.com/ethereum/solidity/blob/v0.8.30/docs/control-structures.rst)
supports lazy Boolean evaluation, statement sequencing, internal-call memory
retention, rollback of caught external failures, and escaping catch for argument
or return-decoding errors. The new annotated control code preserves those narrow
boundaries. It does not establish a Solidity meaning for `assume` itself.
[IR differences](https://github.com/ethereum/solidity/blob/v0.8.30/docs/ir-breaking-changes.rst)
support the legacy/viaIR modifier-placeholder slot split. Exact expression-child
order is not generally guaranteed by Solidity documentation, so generic schedule
fidelity remains **UNVERIFIABLE**. Copied ABI/storage/builtin/environment semantics
were screened in their historical-origin cohorts below; internal preservation is not an external conformance theorem.

November 15–30 comprises 40 comment-only changes, 48 proof/example/import changes
and 11 additive observer/layout changes or relocations. The lossless wrappers
in `e64f61e2a1a0` preserve original results and do not equate exhaustion with
divergence. `7bd2d1a74147` relates explicit obligations; it is not an inhabitant
of the simulation. These are the only two commits in this interval also touching
Backend/Lowering/Correctness. A failed compiler proof at the time is
**UNVERIFIABLE** from co-change alone.

Important non-evaluator statement change: `d437eb2505de` changed
`callLibrary_grow_step_known` from horizon `n+1` to `n`; `20a88f8bf673` restored
`n+1`. Do not describe that pair as proof-body-only. `7975cf457233` removes
observers and `5bd6582e6502` restores them; the restored Ops file equals the
`3e67bd26e012` version. `8146762a2728`/`43ceaebf3381` relocate control observers.
`6fc72799279d` hoists full-word intrinsic layout; `b701fbe63670`/`dfdf73d2026f`
add structural location/preimage accounting. Their documentation explicitly says
full-word locations. General solc storage correspondence is **UNVERIFIABLE**:
[solc storage layout](https://github.com/ethereum/solidity/blob/v0.8.30/docs/internals/layout_in_storage.rst)
requires packing eligible subword values. No universal packed-layout claim is
inferred from those internal definitions.

## Reused findings and rejected duplicates

- `e5ef8cee4f90` introduces Source signatures that call structs `tuple` rather
  than canonical `(T1,T2,...)`. The admitted-program mismatch is already recorded
  in `Solidity/Examples/RedTeam/Source/StructSignature.lean` (`8b21948938b8`),
  and the historical source-s05 document explicitly lists struct signatures as
  unresolved. Reuse that witness; it is not a newly discovered hidden bug.
- The inherited four-byte event-selector/log buffer is already covered by
  `RedTeam/Source/AnonymousEvent.lean` and `IndexedEventOrder.lean`. Original
  `Source/Machine.lean` explicitly excludes logs from observations. The ABI event
  requirements still differ, but a new observable-log theorem was not established.
- `7a6120d34222:ContractWorld.World.callFrame` and its later observer copy
  `ef6dfef9818c` refuse nonempty static bodies. Actual Solidity permits computed
  view/pure bodies. The introducing module and contract-world feature document
  explicitly call this a conservative empty-body-only interface. No claim of
  unrestricted Source/world coverage or hidden compiler bug was found.
- The ABI enum representation candidate was rejected: the original adapter
  explicitly refused enum metadata before admission. `6816ca494fd8` adds
  `enumBelow` before admitting those shapes. A representation comment alone is
  not evidence of accepting invalid enum calldata.

## Historical coverage, October 15–November 14

The additional intervals were screened newest first: October 15–20 (126
nonmerge commits), October 21–25 (184), October 26–31 (204), November 1–3 (127),
and November 4–14 (159). Screening covers changed files/declarations and rule
premises, with operational patches inspected in detail; proof bodies were not
re-proved. Initial whole-model additions remain UNVERIFIABLE as complete external
implementations. This distinction prevents structural coverage from becoming a
claim of Solidity conformance.

| Changes checked | Result and outside boundary |
|---|---|
| `544850b60443` signed casts, `3f921c9eb497` signed bitwise, `561874152f63` full callback gas; `b7d9be1cf824` funded payment/debit/send failure | Narrow direction agrees with solc value types and control structures; complete gas correspondence UNVERIFIABLE. |
| `b4d074b36a22` Tight.DeepOk relocation; `ac6029bc37da` storage split | Invariant moved to contract hypotheses rather than removed; normalized storage definitions preserved. No new executable meaning found. |
| `831a363dec6f` FNV replacement, `7d57d9c0d051` opaque crypto, `688ff11a097c` RIPEMD representation | Moves toward EVM builtin interfaces; opaque cryptographic realization remains UNVERIFIABLE, never inferred from internal proofs. |
| `5aa7a93d41ce` exact-length panic decoder, repaired `aca22c9396011005a528bb39b29a57ecc5520770` | Historical mismatch already in solc-alignment and TryConditions controls. Solc `YulUtilFunctions::tryDecodePanicData` accepts at least 36 bytes, not exactly 36. Reused, not a new finding. |
| `781938cf63a9`, `960fb18df2bf`, `339b425a2917`, `3a49fd79b13e` calldata stride/offset repairs; `7256a1ad9722`, `5f1a4e588b65`, `2efd664e5261` mapping-free boundary | Narrow ABI static-head versus dynamic-offset distinction supported by solc ABI specification. Whole decoder correspondence UNVERIFIABLE. |
| `eb8094852ef4` delegated library execution; `2f06225103a5`, `16e7c5ed5b5b` power V2 | Library preserves caller storage/address with separate memory; unchecked arithmetic is modular. Supported by solc library and arithmetic documentation; complete reentry/gas behavior UNVERIFIABLE. |
| `26060ae530ae` Word-to-Nat monetary model; `0d318e9433d8` request funding | Range guards and word views retained for transfer/credit/deploy; affordability required. Arbitrary-Nat states and complete transaction fee/nonce behavior UNVERIFIABLE. |
| `01d3a397f83d`, `82fde2cd3af7`, `b52b535135e5` Nondeterminism; `4fc5984802df`, `e0971eb64215`, `f7f1be439878`, `2dd8a484e048` Assumptions/TargetProfile | Add explicit model parameters, admissibility and presets, not replacements of original source evaluation. Unused labels do not establish fork correspondence. Fork/gas realization UNVERIFIABLE. |
| `081f14c982da`, `9dbdc6912a53`, `c4ca2b689a5b` CallerModel; `3972362aa32c`, `21e02c203ce9`, `616e2222b614` CtxEquiv | Restricted attacker relations and guarded observations are additive. No unrestricted Solidity reentry or source equivalence claim inferred. Whole external correspondence UNVERIFIABLE. |
| `5cebf6c8140c` calldata RefOK, `a78e1226a727` named memory returns, `4fad2723597a` lazy admission | New invariants/initialization and forced inline execution inspected; full offset, aliasing and binding adequacy UNVERIFIABLE. |
| `665e66d3a6cc` ifElseJoinSequence; `1b9bf3a9bc34` transfer diamond guard; `b1199ccbf269` quantified invariant; `f124765f6884`, `7a88e507abbd`, `234f4a1d7252`, `16d52c75f1d9` calculus changes | Guards, snapshots and explicit restrictions inspected; no independently established hidden compiler accommodation. Exact equivalence of all changed rule schemas with SolKey taclets UNVERIFIABLE. |

Additional outside references: [solc ABI specification](https://github.com/ethereum/solidity/blob/v0.8.30/docs/abi-spec.rst),
[value types](https://github.com/ethereum/solidity/blob/v0.8.30/docs/types/value-types.rst),
[libraries](https://github.com/ethereum/solidity/blob/v0.8.30/docs/contracts/libraries.rst),
and [solc transient storage](https://github.com/ethereum/solidity/blob/v0.8.30/docs/contracts/transient-storage.rst) for transaction-boundary
transient reset (`692a60cc9d2f`, `d6bed189d99c`). Short commit identifiers identify the inspected
frozen history, not claims about uninspected later revisions.

Historical dangling-reference reset `1f02521bc4be2275f3cc659e3a17ad047dad48bf`
reaches `Storage.pushSlot` from both ordinary push and reference-producing push;
`e2319c5714bed55222d20b9f211ed12a45eb00d5` restores the recycled slot. Finder and
skeptic confirmed reachability, but contemporaneous solc-alignment already
explicitly documents this choice. Solc's dangling-storage example retains the
slot yet explicitly calls the behavior undefined/version-specific. Deduplicated;
no normative mismatch or concealed compiler bug established.

The initial Source struct selectors, base-argument ordering and event encoding
reuse `RedTeam/Source/StructSignature`, `BaseArgOrder`, `AnonymousEvent` and
`IndexedEventOrder`. Historical unconditional precompile code checks (`6269063f9429`)
fall within the documented incomplete S05 adapter. Constructor initializer/order
comparison has conflicting solc documentation and legacy implementation evidence:
UNVERIFIABLE beyond existing BaseArgOrder witnesses. The large initial Source,
ContractWorld, RecursiveStorage, inheritance and elaborator implementations are
not externally certified by this audit.

Prior differential work `docs/feature-work/h62-3-g52-differential.md` reports 320
primitive matches and 732 unsupported reference-only cases, with 19,093 pending;
its gas-free/empty-log fragment does not settle the above gaps. Counterexamples
StaticRuntimeSort, PreFixSortAnnotations, DiamondTry and DeleteFamilyGenericOverlap
were reused for their existing boundaries, not reclassified as new findings.

## October 11–14 and final review boundaries

All 190 nonmerge changes in this interval were traversed newest first, including
a second pass over changed `Taclet`, `TermTaclet`, `UpdRuleS` and `Proves`
constructors. No Source commits occur in this interval. `630365bf3010`,
`ec3d116ab709`, `4a04359829ab` migrate holds/typed Lands;
`662606ac0185` and `81d992568b0e` change observational equality. Complete external
equivalence of these denotations is **UNVERIFIABLE**; no outside separator was
established. Solver/reifier/printer migrations are structurally reviewed, not
externally certified or re-proved.

[SolKey updateRules.key](https://github.com/SolidiKeY/solkey/blob/719ba93ad767208438a8c373f2e75cc2e36ee9c0/keyext.solidity.core/src/main/resources/org/key_project/solidity/proof/rules/updateRules.key)
provides the sequential-to-parallel update shape and guarded effectless-update
simplification compared with `f4bd70a5c829`; the generalized route remains separately
named `mergeHidden`. Primitive deletion/default and mapping exceptions were
compared with [solc operators](https://github.com/ethereum/solidity/blob/v0.8.30/docs/types/operators.rst).
Neither comparison certifies every changed calculus schema.

Reproduce the candidate history with `git log
cd057e2363377976d39ea886042f0f40cbce0863 --since=2026-10-11T00:00:00Z
--no-merges --format=%H -- Solidity/Semantics Solidity/Source Solidity/Typing
Solidity/Calculus`; inspect patches with `git show` and origin searches with
`git log -S`. The exact UTC boundary matters. The eight nonmerge date cohorts
contain 72 + 99 + 159 + 127 + 204 + 184 + 126 + 190 = 1,161 changes.
Merge-resolution review separately contains 24 nonempty remerge diffs and 217
without a reconstructed resolution delta. Co-changing Backend/Lowering/Correctness
patches were prioritized. Co-change and theorem repair alone do not prove a
compiler proof was failing or semantics were intentionally accommodated; that
causal claim remains UNVERIFIABLE where historical evidence is insufficient.

Independent read-only finders reviewed date cohorts; skeptics checked the raw
array fallback, bare decode path, dangling push reachability/deduplication and
final scope/claim boundaries. The dangling push candidate was removed from new
findings after skeptical comparison with contemporaneous alignment documentation.
No Lean file, goal, premise or plan was changed. The target
`Solidity.Goals.soundnessRedTeam` remains Unstated: the explicit read-only audit
instruction forbids stating or proving it here. The generated document catalog
is the only change outside this audit, authorized by the coordinator.

Outstanding substantive limits are the UNVERIFIABLE comparisons above, especially
whole-model additions, calculus equivalence, production decoder admission and
static-depth reachability. They are reported audit uncertainty, not claimed
proofs. Repository gate outcomes, compiler receipts and reviewer handoffs are
external evidence rather than committed run results. No RUNTIME_GATE_PASS or
universal Solidity fidelity claim is made.
