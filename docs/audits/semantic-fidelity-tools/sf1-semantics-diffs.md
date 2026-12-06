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

No confirmed new finding yet. The required finding schema is commit,
`file:declaration`, semantic change, external requirement/source, severity
(`vacuous-theorem`, `wrong-semantics`, or `suspicious`), and a separating Solidity
program where available. Unresolved candidates must explicitly say UNVERIFIABLE.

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

The three larger resolutions `b4e3bf01d1c0`, `adb43441bdf6`, and `8ff7f2d1d42e`
are being checked separately; they are not included in the clean conclusions
above until that review is complete. Short commit names in this section resolve
uniquely in the inspected repository.

## Remaining obligations

Review every in-scope diff newest first back through 2026-10-11, including
AssumptionV2 and calculus rule premises; examine merge resolutions; trace
compiler/lowering co-changes and failure evidence; deduplicate existing rt-/df
and Counterexamples findings; validate external requirements and separating
programs; perform independent finder then skeptic review; and finish required
repository validation and handoff. No Lean file, goal, premise, plan or registry
is changed by this audit. No runtime gate or exhaustive fidelity claim is made.
