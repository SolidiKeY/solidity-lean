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

## Remaining obligations

Review every in-scope diff newest first back through 2026-10-11, including
AssumptionV2 and calculus rule premises; examine merge resolutions; trace
compiler/lowering co-changes and failure evidence; deduplicate existing rt-/df
and Counterexamples findings; validate external requirements and separating
programs; perform independent finder then skeptic review; and finish required
repository validation and handoff. No Lean file, goal, premise, plan or registry
is changed by this audit. No runtime gate or exhaustive fidelity claim is made.
