# Semantic fidelity of historical semantics changes

This audit is incomplete. Absence of a confirmed finding below is not a clean
bill of health. The required history extends through 2026-10-11 inclusive;
unreviewed changes remain UNVERIFIABLE, not clean.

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
Counterexamples and rt-/df work still require targeted deduplication.

## Findings

One historical typing mismatch is confirmed below. No evidence yet establishes
that a compiler proof was closed by changing semantics, and no new
`vacuous-theorem` claim is made. Historical errors already repaired are labeled
as such; they are not current-head defects.

| Commit | File:declaration | What changed | Outside source and required behavior | Severity and status | Separating Solidity |
|---|---|---|---|---|---|
| `bde48551e62f1240d6092051499ae47126e78d1f` | `Solidity/Source/Typing.lean:STy.common`, reached by `Typed.inferN` and frontend `inlineOne` | Introduces fallback from the raw first element to the next element's mobile type. Rational `1` thereby converts to `int8`, and `[1,-1]` is admitted as `int8[2]`. | [solc v0.8.30 reference types, inline arrays](https://github.com/ethereum/solidity/blob/v0.8.30/docs/types/reference-types.rst#array-literals): explicitly rejects `[1,-1]` because its mobile types are `uint8` and `int8`, which cannot implicitly convert to each other. | **wrong-semantics**, historical type admission; fixed by `bcecaa13e6b8fef881c20c247a49a01b8dca79fb`, which tests `a.mobile.implicit B b.mobile`. Compiler-accommodation motive **UNVERIFIABLE**. | `contract C { function f() external pure returns (int8) { return [1,-1][0]; } }` |

The introducing checkpoint already contains a `Source/InlineExamples.lean`
`#guard` expecting rejection, contradicting its definition, and says checks are
in progress. The correction follows nine minutes later. This audit does not
claim that the erroneous checkpoint built, that an endpoint correctness theorem
was proved over it, or that solc was executed on the separator. Neither implicated
commit touches Backend, Lowering or Correctness. Historical alignment notes list
other inline-array restrictions, not this acceptance; the source-soundness note
incorrectly asserts rejection. Existing rt-source/rt-typing and Counterexamples
searches did not duplicate this finding. Finder and independent skeptic both
traced the raw-type path and retained only this narrow historical conclusion.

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
| `68a3ff07c64591f380d959ec380529484edaa117` | `Source/CalldataNestedCopyControls.lean:dynamic_elements_stuck` records an existing refusal. | Added control exposes a copy gap; it does not change copying to fit a compiler. The underlying introduction still needs review. |
| `32bc4776f42a7822166d4a4b1cd0cb35ff79ae42` | `Source/CalldataStaticCopyControls.lean` comment clarifies typed reachability. Same commit removes a stale backend gap theorem. | In-scope change is documentation only; the copy implementation change must be reviewed separately. Co-change is not proof of accommodation. |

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
need their historical-origin review, not an internal preservation theorem.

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

## Remaining obligations

Review every in-scope diff newest first back through 2026-10-11, including
AssumptionV2 and calculus rule premises; examine merge resolutions; trace
compiler/lowering co-changes and failure evidence; deduplicate existing rt-/df
and Counterexamples findings; validate external requirements and separating
programs; perform independent finder then skeptic review; and finish required
repository validation and handoff. No Lean file, goal, premise, plan or registry
is changed by this audit. No runtime gate or exhaustive fidelity claim is made.
