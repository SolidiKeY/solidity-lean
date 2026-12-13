---
name: solidity-verify-agent
description: Check Solidity specs in a loop with the warm verify server (scripts/verify-server.mjs). Use when an agent edits requires/ensures/invariant clauses and wants verify verdicts per edit, wants to try several spec or invariant variants in one call, or needs the symbolic state at a line or the trace to a stuck proof.
---

# Verifying specs from an agent loop

`scripts/verify-server.mjs` is a cache in front of one-shot
`verify --mode certified --json`: every status is a row that verify printed on
the same text, never a verdict of its own (goal `agentServerAgrees`,
transcript in `scripts/verify-server/fixtures/transcript.json`).

## Start

```sh
node scripts/verify-server.mjs [--jobs N] [-- --solkey DIR ...]
```

Flags after `--` go to every verify run (`--solkey`, `--soljson`,
`--self-address`, `--require`, `--deny`, `--timeout`) and are part of every
cache key. The first line is `{"ready":true,"buildMs":…}` once the Lean build
is up to date. Then send one JSON request per line; each gets one reply line
`{"id","ok","result"|"error","elapsedMs"}`, in order.

## Spec syntax

Clauses are NatSpec lines (`docs/function-specs.md`):

```solidity
/// @custom:key invariant total <= 1000          // above the contract
/// @custom:key requires total < 100              // above a function
/// @custom:key ensures total == \old(total) + 1
/// @custom:key assignable total
/// @custom:key invariant i <= 3                  // above a loop
/// @custom:key decreases 3 - i
```

Expressions are Solidity plus `\old(e)`, `\result`, `->`, `<->`,
`\forall T x; e`, `\exists T x; e`. Tags: `box` (verify the body's asserts),
`skip`.

## Calls

`source` is a path; `contract` may be left out when the file has one.
`edits` apply in order to the file's current text (the file is not changed):

| Edit | Replaces |
|---|---|
| `{"function":"f","clauses":["requires …","ensures …"]}` | `requires`/`ensures`/`assignable` above `f` (plus any keyword a new clause uses, and `"remove":["box"]`); `"overload":k` picks an overload |
| `{"function":"f","loop":0,"clauses":["invariant …"]}` | `invariant`/`decreases` above `f`'s first loop |
| `{"contract":true,"clauses":["invariant …"]}` | the contract invariant |
| `{"line":n,"text":…}` / `{"line":n,"insert":…}` / `{"line":n,"delete":true}` | one source line (1-based) |

```json
{"id":1,"method":"verify","params":{"source":"A.sol","contract":"A","edits":[{"function":"set","clauses":["ensures value == x"]}]}}
{"id":2,"method":"batch","params":{"source":"A.sol","candidates":[{"label":"le2","edits":[…]},{"label":"le3","edits":[…]}]}}
{"id":3,"method":"zoom","params":{"row":"3fc947379bea:A.countUp()"}}
{"id":4,"method":"zoom","params":{"row":"3fc947379bea:A.countUp()","line":30}}
{"id":5,"method":"stats"}
{"id":6,"method":"shutdown"}
```

## Reading replies

A verify result (each batch candidate is one, with its `label`, or an
`error`) has `rows`: `row` (the id zoom takes), `function`, `signature`,
`status` (`proved`, `pending`, `refuted`, `unsupported`, `error`, …),
`cached` (true: answered from an earlier run of the same function text and
context), `line`, and for a row that is not proved a short `reason` and the
failure `report`: `class` (`needs-invariant`, `nonlinear`, `search-budget`,
`callback`, `unsupported-feature`, `likely-false`), the stop `line`, the
named `state` and `pathCondition` (`docs/cli.md`, "Failure reports"). Also
`summary`, `errors` (non-empty means verify itself failed somewhere: trust no
missing row), `rechecked` and `runs`.

- `refuted` / `likely-false`: the spec is wrong for the code (or the code is).
- `pending` / `needs-invariant`: strengthen the loop invariant at `line`.
- `cached:true` rows cost nothing; a warm call that changes one function's
  spec re-runs only that function and its callers (about 3 s here, against
  about 7 s for the whole contract and about 50 ms when nothing changed).

Zoom only when the report is not enough: `{"row"}` gives the rules from the
root to the first open goal and its sequent (`"open":j` another open goal,
`"step":k` the sequent k steps from the root); `{"row","line":n}` gives the
symbolic state when execution reaches line n (matched by statement text, so
`matched:false` can happen). Zoom reads the `inspect --show tree` diagnostic
tree; it never changes a status.
