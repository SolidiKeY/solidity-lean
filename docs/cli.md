# Command line interface

Build the native entry point and the source APIs from the repository root:

```sh
lake build solidity-lean Solidity.Frontend.Cli
.lake/build/bin/solidity-lean --help
```

`lake build` also builds the executable as a default target. Add
`.lake/build/bin` to `PATH` to use `solidity-lean` directly. Commands resolve
source paths against the caller's working directory, including outside the
checkout. Directories are recursive, sorted and deduplicated.

The executable locates runtime scripts beside its checkout. If copying the
binary elsewhere, set `SOLIDITY_LEAN_ROOT` to the original checkout. This is a
native launcher for the existing source pipeline, not a self-contained
distribution: the checkout, Node, the pinned Lean/Lake toolchain, and the
SHA-checked Solidity compiler are runtime requirements. Select the solkey
checkout with `--solkey DIR` or `SOLKEY_ROOT`, and optionally the compiler
directory with `--soljson DIR`. Nothing downloads automatically. The core
still has no package dependencies.

## Verify and discover

```sh
solidity-lean verify Counter.sol
solidity-lean verify contracts/ --json > results.json
solidity-lean verify Token.sol --contract Token --function 'transfer(address,uint256)'
solidity-lean list Token.sol
```

`verify` uses the existing source testing API: actual NatSpec specifications,
constructor obligations, callback interpretation and clean-tail premises.
Every `proved` row has a kernel-checked theorem and passes the standard-axiom
gate. `list` imports the source and generates obligations, but performs no
proof search. A function name selects all its overloads; a source signature
selects one. Source signatures are available from `list --json`, preserving
the frontend's source type names. Selectors accept both `uint`/`uint256` and
`int`/`int256`; punctuation and other type names remain significant.

The statuses retain the [source testing API](solidity-testing.md) meanings:
`proved`, `pending`, `ready`, `unsupported`, `excluded`, `skipped`, `internal`,
`notRun`, and `error`; `verify` adds `refuted` (below) and, under `--require`/`--deny` adds `refused`
(see [Assumption policy](#assumption-policy)). `verify` (certified mode, the
default) runs the specification counterexample finder: an obligation the finder
violates is `refuted` with its `counterexample`; otherwise a false obligation
stays `pending`. An uncertified witness or an open goal never means a certified
refutation.
Import omissions and compiler failures prevent verification success.

### Failure reports

Every `verify` row that is not `proved` carries `report` (with `--compare`,
the rows of both modes do), one compact
source-level account of where verification stopped
(`scripts/verify-report.mjs`); text mode prints it under the row in place of
the internal sequents, which stay in `--json` as `openBranches`:

| Field | Meaning |
|---|---|
| `class` | `needs-invariant` (open loop or recursion), `nonlinear`, `search-budget` (timeout or the search ended), `callback`, `unsupported-feature`, or `likely-false` (a concrete candidate violates it) |
| `line`, `lineKind`, `lineFrom` | the 1-based Solidity line where the first open branch stopped, inside `function` (`startLine`..`endLine`): `statement`, `loop`, `call`, `assert`, `exit` or `declaration`; `walk` or `source` (below) |
| `pathCondition` | the branch's premises, type bounds and trivial facts dropped |
| `state` | parameters and locals by source name with their type, storage writes as `name = value`, storage read at entry as `old(name)` |
| `residual` | the remaining obligation in dl{} notation |
| `unnamed` | internal names (`pos(k)`, `x✝`) the report could not name back to source |
| `openBranches`, `truncated` | how many branches remain, and whether the report was cut |

Reports are presentation only and never change a status. Strings, lists and
the whole report are bounded; a cut ends in `…[truncated]`. Fast-mode branches
carry diagnostic `names` (the walk's binder-name table, `Fml.keyNames`: `key`
is the `k` of `pos(k)`; `sol_prove` goals list their locals with an `internal`
flag) and, from the compiled walk, `stop` (`{kind: "program", statement}`, the
first statement it had not run, from the program and then its frames;
`{kind: "program"}` when none prints; or `{kind: "exit"}` past every program). The report names `pos(k)`
from that table when the name is unique and declared in the source, and
otherwise only when the leading binders line up with the parameters by position
and type. The line is the source line matching the walk's stop statement
(`lineFrom: "walk"`); without one it is found in the function's source text
from the class and the residual program (`lineFrom: "source"`). Statements
carry no source positions, so even a walk line is a textual match. A row
without a readable source or range has `line: null`. The class comes from the row's status, reason and counterexample,
the open branch and the function's source text: it is a heuristic hint, not a
verdict. The goal `failureReportsReadable` checks a committed snapshot of the
fixture reports, which `scripts/verify.test.mjs` compares with the builder's
output (no gate runs that test by default) (line inside the function, names declared in the fixture source or
`old(...)`, a listed class); it does not cover other sources.

`--timeout 30s` bounds **each subprocess**: the initial build, compiler, and
each Lean contract/batch invocation. The default is `5m`; integer milliseconds
(`500` or `500ms`), seconds (`30s`) and minutes (`5m`) are accepted. This is
not a total suite deadline. Timed-out jobs retain completed checkpoints and
report an error with `tool.timedOut: true`. Terminal interruption and timeouts
kill the tool's process group, including descendant Lean workers on POSIX.
`--no-build` requires up-to-date
modules. Lean's existing heartbeat budgets also apply.

`--self-address A` (decimal or hexadecimal) adds the deployment-address
premise ([source-inputs.md](source-inputs.md)).

### Assumption policy

```sh
solidity-lean verify Token.sol --deny tails=clean
solidity-lean verify Token.sol --require callback=withCallback,order=legacy
```

Every `verify` row that stated an obligation (`proved`, `pending`,
`refuted`) carries `assumptions`, the readings it is stated under
([options.md](options.md), O10); `list` and `inspect` rows carry none:

| Key | Values | Runner rows |
|---|---|---|
| `callback` | `noCallback`, `withCallback` | `noCallback` (a `try` and a value call may call back, keeping the contract's declared `invariant`, or anything without one) |
| `overflow` | `default`, `checked`, `ignoring` | `default` |
| `tails` | `solc`, `clean` | the row's `reading` |
| `order` | `legacy`, `viaIR` | `legacy` |
| `hash` | `opaque` | `opaque` |
| `zeroAddress` | `noCode` | `noCode` |

`--require KEY=VALUE` and `--deny KEY=VALUE` (repeatable, or
comma-separated) form a policy. A `proved` row stays `proved` only when its
record, or one it entails, is allowed: a `tails=solc` proof also holds under
`tails=clean`, so `--deny tails=solc` keeps it. Otherwise the row becomes
`refused`, never `proved`, with the refused readings in its reason and in
`policy.refused`; an admitted row has `policy.under`, the accepted record.
Rows that are not proved keep their status. Two requirements on one key, or
a reading both required and denied, are invalid invocations (exit 2).
`hash` and `zeroAddress` have one reading each, so denying either refuses
every proved row. The CLI derives the six baseline readings from the row's
`reading` and from what the runner always does. Their policy is checked
against Lean's `Policy.verdict` on the exhaustive table
(`tests/cli/assumption-policies.txt`).

### Protocol premise report format

The policy consumer also accepts a `protocolAssumptions` array of keys
from the Lean verifier row. The producer must get the keys from a checked
`Solidity.ProtocolProof` type using `Solidity.ProtocolPremise.reportKeys`.
The supported keys are `standardERC20`, `noFeeOnTransfer`,
`noCallbackDuringCall`, and `balanceAccounting`, each with the reading
`assumed`. A row without that array has no protocol readings.

```sh
solidity-lean verify Vault.sol --deny noFeeOnTransfer=assumed
solidity-lean verify Vault.sol --require standardERC20=assumed
```

Each key is a premise of a call pattern (`Solidity/Calculus/CallPatterns/`,
goal `Solidity.Goals.externalCallPatterns`):

| Key | Pattern | What the premise says |
|---|---|---|
| `standardERC20` | SafeERC20 `transfer`, `transferFrom`, `approve` | the token does not succeed with empty return data, so the modelled `try … returns (bool ok) { require(ok); }` runs as SafeERC20 |
| `noCallbackDuringCall` | SafeERC20 calls under the callback reading | every state the callee may leave in which the invariant holds is the call's state |
| `balanceAccounting` | a token move (`TokenMove`, a ghost ledger); the value call | a resumed value call keeps its booking; for a token, the token debits the sender, credits the receiver and changes nobody else |
| `noFeeOnTransfer` | a token move into the caller (`TokenMove`) | the receiver is credited the whole amount |

`balanceOf` and a value call without callbacks need no key. The keys of a
proof are `ProtocolPremise.reportKeys` of its type:
`Examples/Benchmark/Defi/ERC4626.lean`'s `deposit_tokens` reports
`standardERC20`, `balanceAccounting` and `noFeeOnTransfer`, and Lean shows
that denying any of them refuses it (`deposit_tokens_denied`,
`ProtocolAssumption.allows`); `scripts/solidity-lean.test.mjs` replays that
row through the CLI policy. The source verifier does not yet emit
`protocolAssumptions` for `.sol` inputs: its rows carry the baseline record
only.

For a row with protocol readings, every tail weakening keeps those
readings. A denied protocol reading refuses a proved row that depends on
it. A required protocol reading must appear in the proof's record
and is reported as missing when it is absent. A policy never upgrades a
pending or refuted row.

## Inspect

```sh
solidity-lean inspect Counter.sol --function inc --show obligation
solidity-lean inspect Counter.sol --function inc --show goals
solidity-lean inspect Counter.sol --function inc --show tree --json
```

`obligation` is the default. It retains the source input premises and the
clean-tail premise where verification uses it. Specified functions print
their actual specification formula. The report includes the `reading`
(`clean` or `solc`); callback interpretation remains the one documented by
the source testing API.

`goals` runs the same verification attempt and shows its remaining goals;
successful proofs say `No open goals.` Resource failures remain errors.
Recursive proof attempts may give their existing explanatory note instead
of individual goals. Inspecting ordinary open goals succeeds with exit 0.

`tree` uses the ordinary proof-tree API on the same formula and tails premise.
JSON results include its structured `tree` object, including sequents, open
goals and statistics. This is a diagnostic strategy tree, not a new
verification verdict: its row is `inspected`. Recursive and callback
obligations report `unsupported` here; their obligations and verification
goals remain available through the other views. The ordinary tree's closer
can leave goals that another verification tactic closes.

## Run a concrete call

```sh
solidity-lean run Counter.sol --contract Counter --function inc --arg 1 --state initial.json
solidity-lean run Token.sol --function 'approve(address,uint256)' --arg 0x7 --arg 100
```

`run` executes one selected function in the typed model, as `#run` does.
Repeat `--arg` for primitive integer or boolean parameters in declaration
order. Overloads must resolve to exactly one row. Without `--state`, the
model starts with default storage, zero balance and default transaction.
An example `initial.json` is:

```json
{
  "storage": {"count": "41", "paused": false},
  "sender": "0x7",
  "value": "0",
  "timestamp": "1700000000",
  "balance": "1000",
  "selfAddress": "0x8"
}
```

Unknown state keys, unsafe numeric JSON literals, and out-of-range words are
rejected. Use strings for large integers so JSON cannot round them. Storage
supports primitive roots; arrays, mappings, structs, arbitrary serialized
heaps and constructor execution require the Lean APIs. The selected
function's return shape must be supported by `#run`. The model's primitive
type bounds apply; this command does not add an ABI decoder to `#run`.
Source initializers and constructors are not automatically executed.

Run results are `ok`, `revert`, `panic` or `diverge`, with returned values and
storage in `text`. A subprocess timeout is an error, not a diagnosis of
divergence. Concrete execution is not a proof about all inputs.

## Rules and output

```sh
solidity-lean rules check --key solidityProgramRules.key
solidity-lean rules check --json
```

`rules check` invokes the existing sort-annotation conformance checker.
`--key FILE` overrides `SOLKEY_RULES`, then the sibling solkey checkout's
default rule path. A missing file is a setup failure; the CLI never reports
a skipped audit as success.

Text output shows one status per function, details for inspection/execution,
and a summary. `--json` produces exactly one JSON document on stdout;
progress and diagnostics use stderr. The schema is:

```json
{
  "schemaVersion": 1,
  "version": "0.1.0",
  "command": "verify",
  "results": [],
  "errors": [],
  "summary": {}
}
```

Source results retain absolute `source`, `contract`, `function`, `signature`,
`tag`, `status`, `reason`, `reading`, and `elapsedMs`, and add
`profile` (`{solc, pipeline, evmFork}`: the compiler version solkey's
build pins or `null`, `legacy`, `osaka`; O13) and, on `verify` rows that
stated an obligation, `assumptions`. Under a
policy, `verify` rows add `policy` and the document adds
`policy: {require, deny}`; `summary` may count `refused`. Inspection and runs
also include `text`; tree inspection adds `tree`; non-proved `verify` rows
add `report` ([Failure reports](#failure-reports)). Rule audit rows include
`source`, `status` (`matched` or `mismatch`) and `text`. `summary` counts rows
by status. Consumers should accept additional fields within schema version 1.
All JSON encoding is structured; user inputs are data rather than injected
Lean terms or shell commands.

Exit codes:

| Code | Meaning |
|---|---|
| 0 | At least one checked/listed/inspected/executed obligation or matched audit, with no gaps or errors; explicitly skipped/internal rows are permitted. |
| 1 | Pending verification, `refused` rows, import gaps, errors while processing sources, a reverting/panicking run, or a rule mismatch. Inspection may successfully report pending goals. |
| 2 | Invalid invocation, missing input/selection, discovery failure, missing executable, or initial build failure. Compiler configuration failures found while processing a source are code 1. |

An empty suite or one containing only skipped/helpers cannot pass. Existing
source limitations, including imports/remappings, remain explicit frontend
limitations; see [solidity-testing.md](solidity-testing.md).

## Tests

`node --test scripts/solidity-lean.test.mjs` exercises the compiled entry
point (statuses, source premises, assumption records and policies, open goals, proof trees, concrete runs,
large words, overloads, paths with spaces, JSON, exit codes, interruption and
the frozen rule audit). Build the executable, `Solidity.Frontend.Cli` and
`solkeycheck` first. The display/execution `evalExpr` sites of
Frontend/Cli.lean (deleted; no longer checked) construct no proofs and are in the trust inventory.
