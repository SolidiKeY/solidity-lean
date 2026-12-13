# Compiler scope: profile pins, exclusions and feature ledger

This document records, for the [full compiler roadmap](../coverage-plan.md#wave-0--scope-interfaces-and-measured-baseline-g00g07),
the pinned identities, the exclusions and their evidence, a mechanical
reconciliation of the [feature manifest](../solidity-features.json) and the
[upstream ledger](../solidity-upstream-inventory.json), and the stages that
carry an obligation for every in-profile row. It decides no scope: the
decisions are the user's, recorded in
[User decisions (2026-10-29)](../solidity-scope.md#user-decisions-2026-10-29);
this document and the manifest cite them. An exclusion without such a
decision would stay **unresolved**.

## Current result

- **Manifest.** Every manifest row a decision covers carries a
  `decision` object (`date`, `question`, `outcome`, `record`, optional
  `note`): the 30 `exclude` rows cite the scope decision's Q1
  (`approvedExclusion`), the 23 `abstract` rows cite its Q2 (see
  [Abstraction outcomes](#abstraction-outcomes)), `fixedPoint` cites Q6
  (`fullSupport`), and `evaluationOrder` and `pragmaAbicoder` cite the revised
  Q4 (`twoPipelines`, [second round](../solidity-scope.md#second-round-2026-10-29)).
  `solidity-feature-audit.py` checks that the cited section holds the
  "**User decision (date):**" marker and the question's table row, that every
  `exclude` row cites Q1 and every `abstract` row Q2, and prints the decision
  in the readable inventory. The Lean catalog does not carry decisions (they
  are provenance, not classification; no Lean consumer reads them).
- **`fixedPoint`.** In profile (`model`, category `types`) with `current`
  `missing`, which the manifest requires of an in-profile row and which
  claims no implementation. The fixed-point reference semantics is separate
  work; this row names no file of it. The generated
  `Solidity.Language.Feature.info` row has scope `.model` and current
  `.missing`, so `rejectedByUpstream` excludes it and
  `targetFeatures`/`missingFeatures` include it.
- **Fixed-point admission.** The scope scan (`ScopeScan.certify`,
  `Solidity/Frontend/Source.lean`) does not refuse `fixed`/`ufixed` with the
  `upstream` diagnostic. The importer alone would not refuse every such
  input (an unused `fixed` state variable or `type T is fixed;` is dropped
  silently; `event E(fixed x); … emit E(1);` compiles). So the admission
  validator (`validateNode`, `Solidity/Frontend/SolcJson/Admission.lean`)
  refuses every node the scan tags `fixedPoint` — an elementary type name or
  a common type starting with `fixed`/`ufixed` — with the
  `missingImplementation` diagnostic `solidity.fixedPoint`. It runs on the
  same walked nodes as a scope refusal would. The admission check in
  `Solidity/Examples/Tactics/SourceAdmissionImport.lean` scans an
  `ElementaryTypeName` `fixed128x18` and requires that diagnostic; it is a
  hand-built node, not a solc fixture. The refusal stays until fixed point is
  implemented.
- **Result:** 212 manifest rows = 175 in-profile + 7 upstream-rejected + 30
  excluded (all tier A, approved by the user's Q1); 783 ledger symbols = 483
  in-profile + 70 combinations with an excluded part + 28 combinations with
  an upstream-rejected part + 148 excluded + 1 mixed non-profile + 53
  upstream-rejected. No implementation status is promoted.
- **Not frozen yet:** the profile is decided; the pins still owe the work in
  [Pin decisions](#pin-decisions-2026-10-29).

## Method and reproduction

```sh
# Regenerate the ledger tables below (between the generated markers).
python3 -I scripts/roadmap-g00-scope.py --write
# Consistency: every in-profile row has source and syntax obligations, every
# excluded row has an evidence entry, every cited decision is in its record,
# every abstract row has a Q2 outcome, combination IDs have the stated scope,
# and the generated block is current.
python3 -I scripts/roadmap-g00-scope.py --check
# The manifest's own check: generated files, classification, decision fields.
python3 scripts/solidity-feature-audit.py --check
# After a manifest edit: regenerate the Lean catalog and readable inventory.
python3 scripts/solidity-feature-audit.py
```

The script uses only the standard library and never writes the manifests;
`--write` rewrites only this document's generated block. It classifies a
manifest row by its recorded `scope`: `model` and `abstract` are
**in-profile**; `upstream` is **upstream-rejected** — evidence from the pinned
compiler, not a user exclusion, which still owes a match of solc's exact
acceptance boundary; `exclude` is **excluded** when the row's `decision`
cites a user decision whose record section carries the
"**User decision (date):**" marker and the question's table row (tier A),
and **unresolved** otherwise. A ledger symbol takes the status shared by all
its target rows; a symbol mapping to in-profile and other rows is
`combination-excluded` (`combination-unresolved` if a part were undecided)
or `combination-upstream`; one mapping to excluded and upstream rows only
(`functionKinds.SetGas`) is `nonprofile-mixed`. Both scripts require each
`exclude` row to cite Q1 and each `abstract` row Q2 with a permitted outcome;
the scope script also requires Q1 to be cited by exactly the 30 rows of the
excluded set (the decision says "All 30"), so a later exclusion cannot
inherit it, and ties Q6 to `fixedPoint`. A missing or malformed `record` is
reported as a `--check` error. One supplement does not edit the ledger file:
the 20 Yul symbols that the in-profile canonical rethrow
`assembly { revert(add(d, 32), mload(d)) }` needs are mapped to
`inlineAssembly` only in the ledger, so the script adds `canonicalRethrow` to
them (marked "supplement" in the table). The per-row stage table is data in
the script.

The upstream rows' classification is taken from the manifest; only
`fixedPoint` was checked against the pinned corpus.

## Pins

| Identity | Pinned value | Where |
|---|---|---|
| Language/catalog | Solidity **0.8.38**, `argotorg/solidity` tag `v0.8.38`, commit `1835d247de183f23e7b0e2bc4a50732af525b77c`; 19 hashed upstream source files including the ANTLR grammar `docs/grammar/SolidityParser.g4`/`SolidityLexer.g4` at that commit (the pinned grammar; upstream paths, not files of this repository); audited 2026-10-25 | `docs/solidity-features.json` (`upstream`), `docs/solidity-scope.md`, `docs/solidity-upstream-inventory.json` (`commit`) |
| Catalog compiler binary | `soljson-v0.8.38+commit.1835d247.js`, SHA-256 `6c74ffba…4312d390`, version `0.8.38+commit.1835d247.Emscripten.clang` | `Solidity.Frontend.Source.Compiler.version`/`.file`/`.sha256`, `Solidity/Frontend/Source.lean:23`, `:27`, `:31`; `scripts/solc-ast.mjs:141` |
| Legacy SolKey compiler binary | `soljson-v0.8.34+commit.80d5c536.js`, SHA-256 `c8649f8d…a6cfd11d8`; the only binary CI downloads (`.github/workflows/lean.yml:73-75`) | same declarations; `scripts/solc-ast.mjs:138`, `scripts/solc-unit.mjs:15` |
| Upstream test snapshot | `tests/upstream/solidity-0.8.38.tar.gz` (the complete upstream test tree at `1835d247`), schema submodule `937e3484cb4cf408a4e808d62f34285a71fece80`, 11,622 files in `tests/upstream/snapshot.json`; runner loop fuel 1,000 (`scripts/solidity-upstream.mjs:533`); fixtures whose EVM constraint excludes Osaka or with unadapted settings are blocked (`:337-345`) | `docs/solidity-upstream-tests.md` |
| SolKey | commit `473da8944ca7329e6b76819863591407db26e7ec`, manifest SHA-256 `c8d6166c…a1b37` | `tests/migration/solkey.pin.json`, `docs/solkey-migration.md` |
| Lean | `leanprover/lean4:v4.24.0` | `lean-toolchain`; `Bridge/lakefile.toml` pins Mathlib `v4.24.0`, CSLib `e1fea78…`, lean-auto (`:31`) |
| Bridge EVM | EVMYulLean commit `047f63070309f436b66c61e276ab3b6d1169265a`, `TargetSchedule := "Cancun"` | `Bridge/vendor/EvmYul/VENDOR.md`, `Bridge/vendor/EvmYul/Wheels.lean:148` |
| Reference EVM (external, not a proof) | `scripts/evm-reference/package.json`: `@ethereumjs/evm` 10.1.3, `common`/`util` 10.1.2; hand-written vector scripts load `@ethereumjs/vm` and `ethers` from an externally supplied `node_modules` with no lockfile (docs state 10.1.3 / 6.17.0); CI Node `'22'` (major only, `.github/workflows/lean.yml:23`) | `scripts/evm-reference/replay.mjs:187`, `docs/solidity-upstream-tests.md` |
| Accepted provenance settings | keys `viaIR`, `evmVersion` (one of 14 targets `homestead`…`osaka`), `optimizer {enabled, runs}`, `libraries` (must be empty), `remappings` (compilation units only), `outputSelection` = AST only; pipeline `legacy`/`viaIR`; ABI coder v1/v2 (via-IR forces v2) | `validateSettings`, `Solidity/Frontend/Source.lean:169`; `Solidity.Frontend.Source.Pipeline`, `:41`; `Solidity.Frontend.Source.Provenance.effectiveCoder`, `:148` |
| EVM target used by tooling | `osaka`: upstream runner (`scripts/solidity-upstream.mjs:356`, `:533`), generated differential (`scripts/evm-reference/generated.mjs:50`), reference replay (`scripts/evm-reference/replay.mjs:51`), AST helper default (`scripts/solc-ast.mjs:155`); 3,673 fixture `evmVersion: osaka` records | as listed |
| Source evaluation order | `EvalOrder` has three independent flags (`binaryLeftToRight`, `modularLeftToRight`, `modifierFrames`); default all false (legacy), `EvalOrder.viaIR` sets all three | `Solidity/Syntax/Raw.lean:392-400`, `Contract.evalOrder` `:441`; `docs/options.md` (O9) |

### Pin disagreements

1. **Two solc versions.** The profile, catalog and upstream corpus are 0.8.38;
   the frozen SolKey boundary, `scripts/solc-ast.mjs`'s default, CI's
   download and 36 fixture JSON files (29 under `tests/solc`, 7 under
   `tests/upstream`) use 0.8.34; 189 fixture JSON files use 0.8.38.
   `parseCompiler` (`Solidity/Frontend/Source.lean:154`) accepts exactly
   these two. The source pragmas in `tests/solc/*.sol` range from `^0.8.0` to
   `^0.8.38`.
2. **Two EVM forks.** Osaka for the upstream runner, generated differential
   and replay; **Cancun** for every hand-written vector script
   (`scripts/check-abi-vectors.mjs:39`, `check-call-exception-vectors.mjs:37`,
   `check-modifier-frames.mjs:27`, `check-recursive-types.mjs:21`,
   `check-slice-copies.mjs:28`, and the other `check-*.mjs` EVM runners), 152
   fixture records (`tests/solc`, `tests/upstream/revert-power`,
   `tests/upstream/step08-transient-world`) and the vendored bridge EVM
   (`TargetSchedule := "Cancun"`). The core `Solidity/Evm` machine records no
   fork at all.
3. **Amsterdam.** `blockSlotnum` is described as Amsterdam-gated, but no
   accepted `evmVersion` (the list ends at `osaka`) can express it.
4. **Optimizer settings vary by tool** (upstream runner: on for syntax tests,
   `runs: 200`; replay/AST helper: off; hand vectors: mostly on, off in
   `check-slice-copies.mjs:28` and `check-source-admission.mjs:30`; generated
   differential: both). These configure the external solc oracle only; this
   repository's compiler has no solc-optimizer setting.
5. **Reference EVM versions.** The `evm-reference` package pins
   `common`/`util` 10.1.2 while the documentation says 10.1.3; the
   hand-written vector runners have no lockfile, so their EthereumJS/ethers
   versions are whatever the supplied `node_modules` holds.
6. **Link settings are not recorded.** `validateSettings` rejects any
   `libraries` entry ("library linking is not in this source boundary").
   Provenance is AST-only, so this does not narrow accepted source, but no
   provenance records the link settings that in-profile
   `externalLibraryCalls` will need.
7. **Evaluation-order settings.** The `evaluationOrder` row requires
   legacy/via-IR scheduling without "a single source-order guarantee", and
   `EvalOrder` admits eight flag combinations, of which two are named
   (legacy, via-IR).

Facts in rows 1, 2 and 6 sit in code under active change
(`Solidity/Frontend/`, `Solidity/Evm/`, ABI/call paths); re-check them
before relying on them. Row 2 describes the bridge and core machine; the
hand-written vector scripts are now on Osaka (see below).

### Pin decisions (2026-10-29)

What the [user decisions](../solidity-scope.md#user-decisions-2026-10-29)
and their [second round](../solidity-scope.md#second-round-2026-10-29) (which
revised Q4) settle for each disagreement above. "Decided" fixes the target;
code and scripts that still pin the old values are named under "State".

| # | Disagreement | Decision | State |
|---|---|---|---|
| 1 | Two solc versions | Q4: the frozen profile is solc **0.8.38**; 0.8.34 fixtures are SolKey compatibility checks only | Decided. `parseCompiler` still accepts both and CI still downloads only 0.8.34; provenance does not yet mark 0.8.34 fixtures as compatibility-only |
| 2 | Two EVM forks | Q3: **Osaka** for the pinned semantics and the compiled bytecode, modulo the recorded EIP-170/EIP-3860 idealization | Decided. The hand-written vector scripts are pinned to Osaka ([roadmap-g06-osaka.md](roadmap-g06-osaka.md)); the bridge still has `TargetSchedule := "Cancun"` and the core `Solidity/Evm` machine records no fork |
| 3 | Amsterdam | Q1: `blockSlotnum` stays excluded, so no Amsterdam target is needed | Resolved |
| 4 | Optimizer settings vary by tool | None: they configure the external solc oracle, not this compiler | Open (tooling only, no profile effect) |
| 5 | Reference EVM versions | None | Open |
| 6 | Link settings not recorded | Second round: only an empty link map is admitted; the session deploys and links every library itself, a pre-assigned map is refused | Decided. `validateSettings` already rejects a non-empty `libraries` map; session-side deployment and linking are open |
| 7 | Evaluation-order settings | Q4 revised (second round): solc's two pipelines only — the legacy order with the pragma's coder (v1 or v2), and the via-IR order with coder v2; the other six `EvalOrder` combinations are not in the profile | Decided. The `evaluationOrder` and `pragmaAbicoder` rows cite it (`twoPipelines`); `EvalOrder` still expresses all eight, so the theorem's settings must restrict to the two |

So the fork, the solc version and the two pipelines are fixed; their
encoding in the theorem settings is open. Link-settings provenance is
decided (empty map only). The fork is pinned for the vector scripts but not
for the bridge, and the reference-EVM versions (disagreement 5) are open.

## Exclusion evidence

All 30 `scope: exclude` rows are approved by the user's Q1 in
[User decisions (2026-10-29)](../solidity-scope.md#user-decisions-2026-10-29)
(tier **A**: the repository's "**User decision (date):**" marker, or the
user's own words in a PR or issue, naming the exclusion). Commit authorship
cannot serve instead of such a marker. Admission refuses these rows with
their structured diagnostics. The Lean catalog proves the diagnostics match
the recorded rows — `Solidity.Language.Unmodelled.excluded`
(`Solidity/Language/FeatureInfo.lean:1094`) and
`Solidity.Language.Feature.exclusion_complete` (`:1120`), over
`Solidity.Language.Unmodelled` (`:1771`) and `BlockField` (`:1748`); both are
premise-free over the catalog. Those theorems are about the recorded
classification, not approval.

**Exclusion phrases in `docs/solidity-scope.md` ("What is deliberately outside
this profile") map to IDs** as follows: general assembly/Yul and memory-safe
flags → `inlineAssembly` (rethrow excepted: `canonicalRethrow`); `gasleft`,
gas options, exact forwarding/stipends/refunds, real resource limits →
`gasleft`, `gasOption`, `machineResources`; raw `msg.data`/`msg.sig`,
byte-oriented fallback input/output, arbitrary low-level call/return bytes →
`rawCalldata`, `rawReturndata`, `lowLevelCall`; `delegatecall`, low-level
`staticcall` → `delegatecall`, `lowLevelStaticcall`; `selfdestruct` →
`selfdestruct`; `create2` salt/address rules → `create2Salt`; address
code/codehash → `addressCode`, `addressCodehash`; arbitrary creation/runtime
bytecode execution → `addressCode` plus the deployed-code limit of
`creationCode`/`runtimeCode` (in-profile rows); physical storage/transient
slots, packing, custom `layout at` → `storageLayout`, `transientLayout`
(literal bases: in-profile `logicalStorageBase`); raw memory addresses/layout
→ `memoryLayout`; logs, topics, event ordering, log gas → `eventLog`; the
listed block fields, block/blob hashes, `tx.origin`, `tx.gasprice` → the
eleven `block*`/`tx*` rows plus `blockhashBuiltin`, `blobhashBuiltin`.
`machineResources` corresponds to the model property "no gas, no stack
limit" (`docs/solc-alignment.md`: "Gas is not modelled").

**Not exclusions.** These recorded boundaries look like exclusions but are
in-profile work, under the roadmap's rule that refusals and limits are not
exclusions:
- `docs/solc-alignment.md`, "Remaining deltas (documented, intentionally out
  of scope)": collapsed panic classes (`panicCodes`); gas as `exhausted`
  with the narrower `Evm.inFrag` fragment; via-IR modifier parameter
  re-initialisation and via-IR `delete` zeroing padding
  (`modifiers`/`evaluationOrder`; padding is visible only to an excluded
  low-level read); `push` over a recycled slot and the missing `2^64` length
  bound with Panic 0x41 (`arrayPush`/`defaultInitialization`).
- The importer's `Gap.excluded` for representation limits such as recursive
  structs (`recursiveTypes`), as `solidity-scope.md` already says.
- Limits written into in-profile manifest requirements: `publicGetters`
  ("unsupported aggregate shapes remain refused"), `danglingReferences` ("or
  reject affected programs explicitly": a design choice, not an exclusion),
  `creationCode`/`runtimeCode` ("unresolved linking and oversized
  materialization are not supported"), `logicalStorageBase` ("literal storage
  bases only"; non-literal `layout at` is the excluded `storageLayout`),
  `panicCodes` (Panic 0x22 tied to excluded low-level storage corruption: it
  follows `storageLayout`/`inlineAssembly`).
- The `libraries`-must-be-empty provenance setting (disagreement 6).

## Abstraction outcomes

The decision's outcome for each of the 23 `abstract` rows (the user's Q2),
recorded in the manifest's `decision.outcome` (with a `note`) and checked by
both scripts.

| Outcome | Rows | Meaning |
|---|---|---|
| `approved` (9) | `keccakBuiltin`, `sha256Builtin`, `ripemd160Builtin`, `ecrecoverBuiltin`, `msgSender`, `msgValue`, `thisAddress`, `addressBalance`, `blockTimestamp` | Opaque hashes and `ecrecover` as fixed functions (keccak a fixed parameter, not an environment input); `msg`/`block`/`this`/balance values as universally quantified inputs (`this` from deployment, the own balance from the ledger, `msg.value` bounded by the sender's balance) |
| `replace` (3) | `worldAssumptions`; `sendTransfer`, `emptyDataValueCall` (the payment-acceptance boolean, `Machine.accepts`, R33) | Not approved: "must be replaced or proposed again". The notes name candidates (the compiler-interface environment; a history-dependent acceptance) without claiming the decision chose them |
| `provedSpecialCase` (1) | `callbackSemantics` (the no-callback reading) | Not a premise: it "must become a proved special case" of the compiler-interface environment; not yet proved |
| `followsG01` (10) | `externalFunctionTypes`, `tryStatement`, `canonicalRethrow`, `externalTypedCalls`, `newContract`, `creationTry`, `externalLibraryCalls`, `abiEntryValidation`, `constructorLifetime`, `staticCallRestriction` | No separate approval: these rows follow the compiler-interface decisions on the environment and on linking. `canonicalRethrow`'s abstraction is syntactic (the recognized idiom), not an environment premise, so for it the outcome only records that no separate approval was given |

## Open scope questions

All six scope questions are answered in
[User decisions](../solidity-scope.md#user-decisions-2026-10-29): the 30
exclusions are confirmed (Q1), the abstraction outcomes are above (Q2), the
fork is Osaka (Q3), the settings are solc 0.8.38 with its two pipelines
(Q4), and `fixedPoint` is in profile (Q6). Facts behind them that still
constrain the work:

- **Settings (Q4).** The in-profile `evaluationOrder` and `pragmaAbicoder`
  rows require both legacy and via-IR scheduling and a v1 coder that is not
  silently treated as v2; dropping either would be a new exclusion needing
  explicit approval.
- **Static code constants (Q5).** `creationCode`/`runtimeCode` are in-profile
  only "with matching compiler/source/settings artifact inputs", i.e. solc
  artifacts. For this repository's compiler the value is its own output, and
  an independent source semantics (which must not be defined by running the
  compiler) needs an agreed interpretation (the `Artifact` table in the
  theorem contracts).
- **Fixed point (Q6).** Pinned solc accepts some fixed-point uses: the
  upstream syntax test
  `test/libsolidity/syntaxTests/userDefinedValueType/all_value_types.sol`
  (inside `tests/upstream/solidity-0.8.38.tar.gz`) declares
  `type MyFixed is fixed;` with no expected error; most other uses give
  "UnimplementedFeatureError". Rejecting all fixed-point source would refuse
  input the pinned compiler accepts. Fixed-point shifts stay rejected.

## Obligations

**Every row** also carries the cross-cutting obligations: the source ledger,
the constructor → theorem ledger and combinations, admission classification,
the unified compiler entry and typed pass certificates, instruction
selection, stack, labels, assembly and byte encoding, frontend coverage, the
runtime theorem with coverage and non-vacuity, deployment and transactions,
calculus soundness and specification transfer, differential tests,
SolKey/corpus coverage, and the final audit; the EVM side of every backend
stage is part of the pinned EVM semantics.

**Rejections.** Excluded rows need precise refusal of syntax outside the
profile and exact classification, with the observation boundary fixed by
the compiler interfaces and the pinned EVM semantics. Upstream rows must
match the pinned compiler's acceptance boundary.

**Obligations no feature row names:**
1. **Compiler-settings surface** — how settings (evaluation-order flags, ABI
   coder, EVM target, fixture solc version) enter the public theorem. The
   values are decided (Pin decisions); their encoding is open.
2. **Link-settings provenance** — no provenance records library link
   settings (disagreement 6); only an empty link map is admitted, and the
   session links every library itself.
3. **Static code constants** (Q5): the source semantics cannot define them
   without the interface's `Artifact` interpretation; the artifacts come
   from the backend.
4. **External reference tooling** — the bridge's Cancun schedule and the
   unlocked reference-EVM versions (disagreements 2, 5).
5. **Canonical-rethrow syntax** — the ledger maps the Yul symbols the rethrow
   needs to `inlineAssembly` only; the script supplements them (20 symbols).
   Their parsing is needed for the in-profile rethrow.
6. **Combinations through shared punctuation** (the `combination-*` symbols
   below) have no feature-level home; they are handled through extraction,
   and the scope document already notes the ledger cannot serve as the
   extractor.

Each of the 175 in-profile rows has source and syntax obligations and a
lowering and backend entry (`--check` enforces this). An obligation of
"source, syntax" only marks no row-specific obligation in lowering and
backend: `comments`, `pragmaVersion`, `pragmaOther` (acceptance and
provenance only), and `typeValidation`, `featureDetection` (static checking
and admission, carried by the cross-cutting obligations).

## Ledger

<!-- BEGIN generated by scripts/roadmap-g00-scope.py -->
Manifest pin: `argotorg/solidity` `v0.8.38` `1835d247de183f23e7b0e2bc4a50732af525b77c`, 19 inspected files; ledger commit `1835d247de183f23e7b0e2bc4a50732af525b77c`.

### Counts

| status | manifest scope | rows |
|---|---|---|
| excluded | exclude | 30 |
| in-profile | abstract | 23 |
| in-profile | model | 152 |
| upstream-rejected | upstream | 7 |
| **total** | | **212** |

Current implementation statuses (informative; `fixedPoint` is model/missing by user decision): abstract/partial 23, exclude/notApplicable 30, model/missing 2, model/partial 143, model/present 7, upstream/notApplicable 7.

| upstream symbols | count |
|---|---|
| combination-excluded | 70 |
| combination-upstream | 28 |
| excluded | 148 |
| in-profile | 483 |
| nonprofile-mixed | 1 |
| upstream-rejected | 53 |
| **total** | **783** |

Manifest rows with no ledger symbol (semantic requirements, enumerated by hand): 26 — `callbackSemantics`, `checkedArithmetic`, `constructorLifetime`, `danglingReferences`, `defaultInitialization`, `deleteMappingTails`, `evaluationOrder`, `extensionCalls`, `implicitConversions`, `machineResources`, `memoryAliasing`, `memoryLayout`, `nonpayableEntry`, `panicCodes`, `recursiveTypes`, `removedGenericSolidity`, `revertPayloads`, `rollback`, `staticCallRestriction`, `storageAliasing`, `storageCopy`, `termination`, `transientLayout`, `typeValidation`, `uncheckedArithmetic`, `worldAssumptions`.

### Manifest rows

The obligation column names the stages with a row-specific obligation (source definition, syntax and static checking, lowering, backend and EVM), or the refusal an out-of-profile row needs.

| ID | category | scope | status | evidence | obligation |
|---|---|---|---|---|---|
| `blobhashBuiltin` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockBasefee` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockBlobbasefee` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockChainid` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockCoinbase` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockDifficulty` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockGaslimit` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockNumber` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockPrevrandao` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `blockSlotnum` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal (Amsterdam-gated; no pinned EVM target accepts it) |
| `blockhashBuiltin` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `txGasprice` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `txOrigin` | environment | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `addressCode` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `addressCodehash` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `create2Salt` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `delegatecall` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `eventLog` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal (the log is dropped; argument effects are kept) |
| `gasOption` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `gasleft` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `inlineAssembly` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `lowLevelCall` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `lowLevelStaticcall` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `machineResources` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `memoryLayout` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `rawCalldata` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `rawReturndata` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `selfdestruct` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `storageLayout` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `transientLayout` | excluded | exclude | excluded | user decision (`approvedExclusion`) | precise refusal |
| `abiDecode` | abi | model | in-profile | in profile | source, syntax, lowering, backend |
| `abiEncode` | abi | model | in-profile | in profile | source, syntax, lowering, backend |
| `abiEncodeCall` | abi | model | in-profile | in profile | source, syntax, lowering, backend |
| `abiEncodePacked` | abi | model | in-profile | in profile | source, syntax, lowering, backend |
| `abiEncodeWithSelector` | abi | model | in-profile | in profile | source, syntax, lowering, backend |
| `abiEncodeWithSignature` | abi | model | in-profile | in profile | source, syntax, lowering, backend |
| `addmodBuiltin` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `assertBuiltin` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `bytesConcat` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `ecrecoverBuiltin` | builtins | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `erc7201Builtin` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `keccakBuiltin` | builtins | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `mulmodBuiltin` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `requireBuiltin` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `revertBuiltin` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `ripemd160Builtin` | builtins | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `sha256Builtin` | builtins | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `stringConcat` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `wrapUnwrap` | builtins | model | in-profile | in profile | source, syntax, lowering, backend |
| `callbackSemantics` | calls | abstract | in-profile | in profile (abstraction): `provedSpecialCase` | source, syntax, lowering, backend |
| `creationTry` | calls | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `emptyDataValueCall` | calls | abstract | in-profile | in profile (abstraction): `replace` | source, syntax, lowering, backend |
| `extensionCalls` | calls | model | in-profile | in profile | source, syntax, lowering, backend |
| `externalLibraryCalls` | calls | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `externalSelfCalls` | calls | model | in-profile | in profile | source, syntax, lowering, backend |
| `externalTypedCalls` | calls | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `functionValues` | calls | model | in-profile | in profile | source, syntax, lowering, backend |
| `internalCalls` | calls | model | in-profile | in profile | source, syntax, lowering, backend |
| `newContract` | calls | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `recursiveCalls` | calls | model | in-profile | in profile | source, syntax, lowering, backend |
| `sendTransfer` | calls | abstract | in-profile | in profile (abstraction): `replace` | source, syntax, lowering, backend |
| `valueOption` | calls | model | in-profile | in profile | source, syntax, lowering, backend |
| `constants` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `constructors` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `contracts` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `enumDeclarations` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `errorDeclarations` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `eventDeclarations` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `fallbackFunction` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `freeFunctions` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `functions` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `immutables` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `imports` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `inheritance` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `interfaces` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `libraries` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `modifierPlaceholder` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `modifiers` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `operatorAliases` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `overrideDeclarations` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `publicGetters` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `receiveFunction` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `sourceUnits` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `stateMutability` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `stateVariables` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `structDeclarations` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `usingFor` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `valueTypeDeclarations` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `visibility` | declarations | model | in-profile | in profile | source, syntax, lowering, backend |
| `addressBalance` | environment | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `blockTimestamp` | environment | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `msgSender` | environment | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `msgValue` | environment | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `thisAddress` | environment | abstract | in-profile | in profile (abstraction): `approved` | source, syntax, lowering, backend |
| `arithmetic` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `assignment` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `bitwise` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `callOptions` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `comparisons` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `compoundAssignment` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `conditional` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `deleteExpression` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `explicitConversions` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `functionCalls` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `implicitConversions` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `increments` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `indexAccess` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `inlineArrays` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `memberAccess` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `metaTypeExpression` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `namedArguments` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `names` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `newMemory` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `parentheses` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `rangeAccess` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `shifts` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `shortCircuit` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `structConstruction` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `tupleExpressions` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `unaryArithmetic` | expressions | model | in-profile | in profile | source, syntax, lowering, backend |
| `addressLiterals` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `booleanLiterals` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `comments` | lexical | model | in-profile | in profile | source, syntax |
| `etherUnits` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `hexLiterals` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `identifiers` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `numericLiterals` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `pragmaAbicoder` | lexical | model | in-profile | in profile; settings: `twoPipelines` | source, syntax, lowering, backend |
| `pragmaOther` | lexical | model | in-profile | in profile | source, syntax |
| `pragmaVersion` | lexical | model | in-profile | in profile | source, syntax |
| `stringLiterals` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `timeUnits` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `unicodeLiterals` | lexical | model | in-profile | in profile | source, syntax, lowering, backend |
| `creationCode` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `errorEventSelector` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `functionAddress` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `functionSelector` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `interfaceId` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `runtimeCode` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `typeBounds` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `typeName` | metadata | model | in-profile | in profile | source, syntax, lowering, backend |
| `abiEntryValidation` | semantics | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `checkedArithmetic` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `constructorLifetime` | semantics | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `defaultInitialization` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `evaluationOrder` | semantics | model | in-profile | in profile; settings: `twoPipelines` | source, syntax, lowering, backend |
| `exactConstants` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `featureDetection` | semantics | model | in-profile | in profile | source, syntax |
| `nonpayableEntry` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `panicCodes` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `referenceCopyRules` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `revertPayloads` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `rollback` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `staticCallRestriction` | semantics | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `termination` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `typeValidation` | semantics | model | in-profile | in profile | source, syntax |
| `uncheckedArithmetic` | semantics | model | in-profile | in profile | source, syntax, lowering, backend |
| `worldAssumptions` | semantics | abstract | in-profile | in profile (abstraction): `replace` | source, syntax, lowering, backend |
| `blocks` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `breakStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `canonicalRethrow` | statements | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `catchClauses` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `continueStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `doWhileStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `emitStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `expressionStatements` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `forStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `ifStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `returnStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `revertStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `tryStatement` | statements | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `uncheckedBlock` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `variableDeclarations` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `whileStatement` | statements | model | in-profile | in profile | source, syntax, lowering, backend |
| `arrayLength` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `arrayPop` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `arrayPush` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `arrayPushReference` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `danglingReferences` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `deleteMappingTails` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `logicalStorageBase` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `memoryAliasing` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `storageAliasing` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `storageCopy` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `transientState` | storage | model | in-profile | in profile | source, syntax, lowering, backend |
| `addressTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `boolType` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `calldataLocation` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `dynamicArrays` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `dynamicBytesType` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `enumTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `externalFunctionTypes` | types | abstract | in-profile | in profile (abstraction): `followsG01` | source, syntax, lowering, backend |
| `fixedArrays` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `fixedBytesTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `fixedPoint` | types | model | in-profile | in profile; `fullSupport` | source, syntax, lowering, backend |
| `integerTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `internalFunctionTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `mappings` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `memoryLocation` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `recursiveTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `storageLocation` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `stringType` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `structTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `tupleTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `valueTypes` | types | model | in-profile | in profile | source, syntax, lowering, backend |
| `invalidLexemes` | upstream | upstream | upstream-rejected | upstream pin | match the pinned compiler's acceptance boundary |
| `invalidModifierBody` | upstream | upstream | upstream-rejected | upstream pin | match the pinned compiler's acceptance boundary |
| `removedAliases` | upstream | upstream | upstream-rejected | upstream pin | match the pinned compiler's acceptance boundary |
| `removedGenericSolidity` | upstream | upstream | upstream-rejected | upstream pin | match the pinned compiler's acceptance boundary |
| `removedUnits` | upstream | upstream | upstream-rejected | upstream pin | match the pinned compiler's acceptance boundary |
| `reservedKeywords` | upstream | upstream | upstream-rejected | upstream pin | match the pinned compiler's acceptance boundary |
| `unsignedRightShift` | upstream | upstream | upstream-rejected | upstream pin | match the pinned compiler's acceptance boundary |

### Upstream symbols by kind

- **parserRules** — in-profile (70): `block`, `booleanLiteral`, `breakStatement`, `callArgumentList`, `catchClause`, `constantVariableDeclaration`, `constructorDefinition`, `continueStatement`, `contractBodyElement`, `dataLocation`, `doWhileStatement`, `elementaryTypeName`, `emitStatement`, `enumDefinition`, `errorDefinition`, `errorParameter`, `expression`, `expressionStatement`, `forStatement`, `functionDefinition`, `functionTypeName`, `hexStringLiteral`, `identifier`, `identifierPath`, `ifStatement`, `importAliases`, `importDirective`, `inheritanceSpecifier`, `inheritanceSpecifierList`, `inlineArrayExpression`, `interfaceDefinition`, `libraryDefinition`, `literal`, `mappingKeyType`, `mappingType`, `modifierInvocation`, `namedArgument`, `numberLiteral`, `overrideSpecifier`, `parameterDeclaration`, `parameterList`, `path`, `pragmaDirective`, `receiveFunctionDefinition`, `returnStatement`, `revertStatement`, `simpleStatement`, `sourceUnit`, `stateMutability`, `stateVariableDeclaration`, `statement`, `stringLiteral`, `structDefinition`, `structMember`, `symbolAliases`, `tryStatement`, `tupleExpression`, `typeName`, `uncheckedBlock`, `unicodeStringLiteral`, `userDefinableOperator`, `userDefinedValueTypeDefinition`, `usingAliases`, `usingDirective`, `variableDeclaration`, `variableDeclarationList`, `variableDeclarationStatement`, `variableDeclarationTuple`, `visibility`, `whileStatement`; combination-excluded (12): `assemblyFlags`, `assemblyStatement`, `contractDefinition`, `eventDefinition`, `eventParameter`, `fallbackFunctionDefinition`, `yulBlock`, `yulExpression`, `yulFunctionCall`, `yulLiteral`, `yulPath`, `yulStatement`; combination-upstream (3): `assignOp`, `literalWithSubDenomination`, `modifierDefinition`; excluded (8): `yulAssignment`, `yulBoolean`, `yulForStatement`, `yulFunctionDefinition`, `yulIfStatement`, `yulSwitchCase`, `yulSwitchStatement`, `yulVariableDeclaration`
- **expressionAlternatives** — in-profile (23): `AddSubOperation`, `AndOperation`, `Assignment`, `BitAndOperation`, `BitOrOperation`, `BitXorOperation`, `Conditional`, `EqualityComparison`, `ExpOperation`, `FunctionCall`, `IndexAccess`, `IndexRangeAccess`, `InlineArray`, `MemberAccess`, `MetaType`, `MulDivModOperation`, `OrOperation`, `OrderComparison`, `PayableConversion`, `PrimaryExpression`, `Tuple`, `UnaryPrefixOperation`, `UnarySuffixOperation`; combination-excluded (2): `FunctionCallOptions`, `NewExpr`; combination-upstream (1): `ShiftOperation`
- **lexerRules** — in-profile (120): `Add`, `Address`, `And`, `As`, `AssignSar`, `AssignShl`, `BitAnd`, `BitNot`, `BitOr`, `BitXor`, `Bool`, `Break`, `Bytes`, `COMMENT`, `Calldata`, `Catch`, `Colon`, `Conditional`, `Constant`, `Constructor`, `Continue`, `Dec`, `DecimalDigits`, `DecimalNumber`, `Delete`, `Div`, `Do`, `DoubleArrow`, `DoubleQuote`, `DoubleQuotedPrintable`, `DoubleQuotedStringCharacter`, `DoubleQuotedUnicodeStringCharacter`, `Else`, `Emit`, `EmptyStringLiteral`, `Enum`, `Equal`, `Error`, `EscapeSequence`, `EvenHexDigits`, `Exp`, `False`, `Fixed`, `FixedBytes`, `For`, `From`, `Function`, `Global`, `GreaterThan`, `GreaterThanOrEqual`, `Hex`, `HexCharacter`, `HexDigits`, `HexNumber`, `HexString`, `Identifier`, `IdentifierPart`, `IdentifierStart`, `If`, `Immutable`, `Import`, `Inc`, `Interface`, `Internal`, `Is`, `LBrack`, `LINE_COMMENT`, `LessThan`, `LessThanOrEqual`, `Library`, `Mapping`, `Memory`, `Mod`, `Modifier`, `Mul`, `New`, `NonEmptyStringLiteral`, `Not`, `NotEqual`, `Or`, `Override`, `Payable`, `Period`, `Pragma`, `PragmaCOMMENT`, `PragmaLINE_COMMENT`, `PragmaSemicolon`, `PragmaToken`, `PragmaWS`, `Private`, `Public`, `Pure`, `RBrack`, `Receive`, `Return`, `Revert`, `Sar`, `Shl`, `SignedIntegerType`, `SingleQuote`, `SingleQuotedPrintable`, `SingleQuotedStringCharacter`, `SingleQuotedUnicodeStringCharacter`, `Storage`, `String`, `Struct`, `Sub`, `Transient`, `True`, `Try`, `Type`, `Ufixed`, `Unchecked`, `Unicode`, `UnicodeStringLiteral`, `UnsignedIntegerType`, `Using`, `View`, `WS`, `While`; combination-excluded (27): `Abstract`, `Anonymous`, `Assembly`, `AssemblyLBrace`, `At`, `Comma`, `Contract`, `Event`, `External`, `Fallback`, `Indexed`, `LBrace`, `LParen`, `Layout`, `RBrace`, `RParen`, `Returns`, `Semicolon`, `Virtual`, `YulComma`, `YulDecimalNumber`, `YulEVMBuiltin`, `YulIdentifier`, `YulLParen`, `YulRBrace`, `YulRParen`, `YulWS`; combination-upstream (10): `Assign`, `AssignAdd`, `AssignBitAnd`, `AssignBitOr`, `AssignBitXor`, `AssignDiv`, `AssignMod`, `AssignMul`, `AssignSub`, `SubDenomination`; excluded (32): `AssemblyBlockCOMMENT`, `AssemblyBlockComma`, `AssemblyBlockLINE_COMMENT`, `AssemblyBlockLParen`, `AssemblyBlockRParen`, `AssemblyBlockWS`, `AssemblyDialect`, `AssemblyFlagString`, `YulArrow`, `YulAssign`, `YulBreak`, `YulCOMMENT`, `YulCase`, `YulContinue`, `YulDefault`, `YulFalse`, `YulFor`, `YulFunction`, `YulHex`, `YulHexNumber`, `YulHexStringLiteral`, `YulIdentifierPart`, `YulIdentifierStart`, `YulIf`, `YulLBrace`, `YulLINE_COMMENT`, `YulLeave`, `YulLet`, `YulPeriod`, `YulStringLiteral`, `YulSwitch`, `YulTrue`; upstream-rejected (6): `AssignShr`, `DecimalNumberFollowedByIdentifier`, `OctalNumber`, `ReservedKeywords`, `RightArrow`, `Shr`
- **astClasses** — in-profile (64): `ASTNode`, `ArrayTypeName`, `Assignment`, `BinaryOperation`, `Block`, `Break`, `BreakableStatement`, `CallableDeclaration`, `Conditional`, `Continue`, `ContractDefinition`, `Declaration`, `Documented`, `ElementaryTypeName`, `ElementaryTypeNameExpression`, `EmitStatement`, `EnumDefinition`, `EnumValue`, `ErrorDefinition`, `EventDefinition`, `Expression`, `ExpressionStatement`, `ForStatement`, `FunctionCall`, `FunctionDefinition`, `FunctionTypeName`, `Identifier`, `IdentifierPath`, `IfStatement`, `ImplementationOptional`, `ImportDirective`, `IndexAccess`, `IndexRangeAccess`, `InheritanceSpecifier`, `MagicVariableDeclaration`, `Mapping`, `MemberAccess`, `ModifierInvocation`, `NewExpression`, `OverrideSpecifier`, `ParameterList`, `PragmaDirective`, `PrimaryExpression`, `Return`, `RevertStatement`, `Scopable`, `ScopeOpener`, `SourceUnit`, `Statement`, `StructDefinition`, `StructurallyDocumented`, `StructuredDocumentation`, `TryCatchClause`, `TryStatement`, `TupleExpression`, `TypeName`, `UnaryOperation`, `UserDefinedTypeName`, `UserDefinedValueTypeDefinition`, `UsingForDirective`, `VariableDeclaration`, `VariableDeclarationStatement`, `VariableScope`, `WhileStatement`; combination-excluded (3): `FunctionCallOptions`, `InlineAssembly`, `StorageLayoutSpecifier`; combination-upstream (3): `Literal`, `ModifierDefinition`, `PlaceholderStatement`; upstream-rejected (1): `Throw`
- **functionKinds** — in-profile (31): `ABIDecode`, `ABIEncode`, `ABIEncodeCall`, `ABIEncodePacked`, `ABIEncodeWithSelector`, `ABIEncodeWithSignature`, `AddMod`, `ArrayPop`, `ArrayPush`, `Assert`, `BytesConcat`, `Declaration`, `DelegateCall`, `ECRecover`, `ERC7201`, `Error`, `External`, `Internal`, `KECCAK256`, `MetaType`, `MulMod`, `ObjectCreation`, `RIPEMD160`, `Require`, `Revert`, `SHA256`, `Send`, `StringConcat`, `Transfer`, `Unwrap`, `Wrap`; combination-excluded (3): `BareCall`, `Creation`, `Event`; combination-upstream (1): `SetValue`; excluded (6): `BareDelegateCall`, `BareStaticCall`, `BlobHash`, `BlockHash`, `GasLeft`, `Selfdestruct`; nonprofile-mixed (1): `SetGas`; upstream-rejected (1): `BareCallCode`
- **globalNames** — in-profile (14): `abi`, `addmod`, `assert`, `ecrecover`, `erc7201`, `keccak256`, `mulmod`, `require`, `revert`, `ripemd160`, `sha256`, `super`, `this`, `type`; combination-excluded (2): `block`, `msg`; excluded (5): `blobhash`, `blockhash`, `gasleft`, `selfdestruct`, `tx`; upstream-rejected (3): `now`, `sha3`, `suicide`
- **yulBuiltins** — combination-excluded (3): `add`, `mload`, `revert`; excluded (78): `addmod`, `address`, `and`, `balance`, `basefee`, `blobbasefee`, `blobhash`, `blockhash`, `byte`, `call`, `callcode`, `calldatacopy`, `calldataload`, `calldatasize`, `caller`, `callvalue`, `chainid`, `clz`, `coinbase`, `create`, `create2`, `delegatecall`, `difficulty`, `div`, `eq`, `exp`, `extcodecopy`, `extcodehash`, `extcodesize`, `gas`, `gaslimit`, `gasprice`, `gt`, `invalid`, `iszero`, `keccak256`, `log0`, `log1`, `log2`, `log3`, `log4`, `lt`, `mcopy`, `mod`, `msize`, `mstore`, `mstore8`, `mul`, `mulmod`, `not`, `number`, `or`, `origin`, `pop`, `prevrandao`, `return`, `returndatacopy`, `returndatasize`, `sar`, `sdiv`, `selfbalance`, `selfdestruct`, `sgt`, `shl`, `shr`, `signextend`, `sload`, `slotnum`, `slt`, `smod`, `sstore`, `staticcall`, `stop`, `sub`, `timestamp`, `tload`, `tstore`, `xor`
- **compilerTokens** — in-profile (106): `Add`, `Address`, `And`, `As`, `AssignSar`, `AssignShl`, `BitAnd`, `BitNot`, `BitOr`, `BitXor`, `Bool`, `Break`, `Bytes`, `BytesM`, `CallData`, `Catch`, `Colon`, `CommentLiteral`, `Conditional`, `Constant`, `Constructor`, `Continue`, `Dec`, `Delete`, `Div`, `Do`, `DoubleArrow`, `EOS`, `Else`, `Emit`, `Enum`, `Equal`, `Exp`, `FalseLiteral`, `Fixed`, `FixedMxN`, `For`, `Function`, `GreaterThan`, `GreaterThanOrEqual`, `Hex`, `HexStringLiteral`, `Identifier`, `If`, `Immutable`, `Import`, `Inc`, `Int`, `IntM`, `Interface`, `Internal`, `Is`, `LBrack`, `LessThan`, `LessThanOrEqual`, `Library`, `Mapping`, `Memory`, `Mod`, `Modifier`, `Mul`, `New`, `Not`, `NotEqual`, `Number`, `Or`, `Override`, `Payable`, `Period`, `Pragma`, `Private`, `Public`, `Pure`, `RBrack`, `Receive`, `Return`, `SAR`, `SHL`, `Storage`, `String`, `StringLiteral`, `Struct`, `Sub`, `SubDay`, `SubEther`, `SubGwei`, `SubHour`, `SubMinute`, `SubSecond`, `SubWeek`, `SubWei`, `TrueLiteral`, `Try`, `Type`, `TypesEnd`, `UFixed`, `UFixedMxN`, `UInt`, `UIntM`, `Unchecked`, `Unicode`, `UnicodeStringLiteral`, `Using`, `View`, `While`, `Whitespace`; combination-excluded (16): `Abstract`, `Anonymous`, `Assembly`, `Comma`, `Contract`, `Event`, `External`, `Fallback`, `Indexed`, `LBrace`, `LParen`, `RBrace`, `RParen`, `Returns`, `Semicolon`, `Virtual`; combination-upstream (9): `Assign`, `AssignAdd`, `AssignBitAnd`, `AssignBitOr`, `AssignBitXor`, `AssignDiv`, `AssignMod`, `AssignMul`, `AssignSub`; excluded (2): `AssemblyAssign`, `Leave`; upstream-rejected (37): `After`, `Alias`, `Apply`, `AssignShr`, `Auto`, `Byte`, `Case`, `CopyOf`, `Default`, `Define`, `Final`, `Illegal`, `Implements`, `In`, `Inline`, `Let`, `Macro`, `Match`, `Mutable`, `NullLiteral`, `Of`, `Partial`, `Promise`, `Reference`, `Relocatable`, `RightArrow`, `SHR`, `Sealed`, `Sizeof`, `Static`, `SubYear`, `Supports`, `Switch`, `Throw`, `TypeOf`, `Typedef`, `Var`
- **typeCategories** — in-profile (21): `Address`, `Array`, `ArraySlice`, `Bool`, `Contract`, `Enum`, `FixedBytes`, `FixedPoint`, `Function`, `InaccessibleDynamic`, `Integer`, `Magic`, `Mapping`, `Modifier`, `Module`, `RationalNumber`, `StringLiteral`, `Struct`, `Tuple`, `TypeType`, `UserDefinedValueType`
- **magicMembers** — in-profile (15): `ABI.decode`, `ABI.encode`, `ABI.encodeCall`, `ABI.encodePacked`, `ABI.encodeWithSelector`, `ABI.encodeWithSignature`, `Block.timestamp`, `Message.sender`, `Message.value`, `MetaType.creationCode`, `MetaType.interfaceId`, `MetaType.max`, `MetaType.min`, `MetaType.name`, `MetaType.runtimeCode`; excluded (13): `Block.basefee`, `Block.blobbasefee`, `Block.chainid`, `Block.coinbase`, `Block.difficulty`, `Block.gaslimit`, `Block.number`, `Block.prevrandao`, `Block.slotnum`, `Message.data`, `Message.sig`, `Transaction.gasprice`, `Transaction.origin`; upstream-rejected (2): `Block.blockhash`, `Message.gas`
- **AddressTypeMembers** — in-profile (3): `balance`, `send`, `transfer`; combination-excluded (1): `call`; excluded (4): `code`, `codehash`, `delegatecall`, `staticcall`; upstream-rejected (1): `callcode`
- **FixedBytesTypeMembers** — in-profile (1): `length`
- **ArrayTypeMembers** — in-profile (3): `length`, `pop`, `push`
- **FunctionTypeMembers** — in-profile (2): `address`, `selector`; upstream-rejected (2): `gas`, `value`
- **TypeTypeMembers** — in-profile (3): `concat`, `unwrap`, `wrap`
- **nativeMemberOwners** — in-profile (7): `ArrayType`, `ContractType`, `FixedBytesType`, `MagicType`, `ModuleType`, `StructType`, `TypeType`; combination-excluded (1): `AddressType`; combination-upstream (1): `FunctionType`

### Ledger combinations (symbols mapped to in-profile and non-profile rows)

| kind | symbol | in-profile IDs | other IDs |
|---|---|---|---|
| parserRules | `assemblyFlags` | canonicalRethrow | inlineAssembly |
| parserRules | `assemblyStatement` | canonicalRethrow | inlineAssembly |
| parserRules | `assignOp` | assignment, compoundAssignment | unsignedRightShift |
| parserRules | `contractDefinition` | contracts, inheritance, logicalStorageBase | storageLayout |
| parserRules | `eventDefinition` | eventDeclarations | eventLog |
| parserRules | `eventParameter` | eventDeclarations | eventLog |
| parserRules | `fallbackFunctionDefinition` | fallbackFunction | rawCalldata, rawReturndata |
| parserRules | `literalWithSubDenomination` | etherUnits, timeUnits | removedUnits |
| parserRules | `modifierDefinition` | modifierPlaceholder, modifiers | invalidModifierBody |
| parserRules | `yulBlock` (supplement) | canonicalRethrow | inlineAssembly |
| parserRules | `yulExpression` (supplement) | canonicalRethrow | inlineAssembly |
| parserRules | `yulFunctionCall` (supplement) | canonicalRethrow | inlineAssembly |
| parserRules | `yulLiteral` (supplement) | canonicalRethrow | inlineAssembly |
| parserRules | `yulPath` (supplement) | canonicalRethrow | inlineAssembly |
| parserRules | `yulStatement` (supplement) | canonicalRethrow | inlineAssembly |
| expressionAlternatives | `FunctionCallOptions` | callOptions, valueOption | create2Salt, gasOption |
| expressionAlternatives | `NewExpr` | newContract, newMemory | create2Salt |
| expressionAlternatives | `ShiftOperation` | shifts | unsignedRightShift |
| lexerRules | `Abstract` | contracts, inheritance | storageLayout |
| lexerRules | `Anonymous` | eventDeclarations | eventLog |
| lexerRules | `Assembly` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `AssemblyLBrace` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `Assign` | assignment, compoundAssignment, constants, immutables, stateVariables, transientState, tupleExpressions, variableDeclarations | unsignedRightShift |
| lexerRules | `AssignAdd` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `AssignBitAnd` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `AssignBitOr` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `AssignBitXor` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `AssignDiv` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `AssignMod` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `AssignMul` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `AssignSub` | assignment, compoundAssignment | unsignedRightShift |
| lexerRules | `At` | contracts, identifiers, inheritance, logicalStorageBase, names | storageLayout |
| lexerRules | `Comma` | arithmetic, assignment, calldataLocation, conditional, constructors, enumDeclarations, errorDeclarations, eventDeclarations, functionCalls, functions, imports, inheritance, inlineArrays, memoryLocation, namedArguments, operatorAliases, overrideDeclarations, shortCircuit, storageLocation, tupleExpressions, tupleTypes, usingFor, variableDeclarations | eventLog |
| lexerRules | `Contract` | contracts, inheritance | storageLayout |
| lexerRules | `Event` | eventDeclarations | eventLog |
| lexerRules | `External` | fallbackFunction, receiveFunction, visibility | rawCalldata, rawReturndata |
| lexerRules | `Fallback` | fallbackFunction, freeFunctions, functions | rawCalldata, rawReturndata |
| lexerRules | `Indexed` | eventDeclarations | eventLog |
| lexerRules | `LBrace` | arithmetic, assignment, blocks, conditional, contracts, enumDeclarations, functionCalls, imports, inheritance, interfaces, libraries, namedArguments, operatorAliases, shortCircuit, structDeclarations, usingFor | storageLayout |
| lexerRules | `LParen` | arithmetic, assignment, catchClauses, conditional, constructors, creationTry, doWhileStatement, errorDeclarations, eventDeclarations, externalFunctionTypes, fallbackFunction, forStatement, freeFunctions, functionCalls, functions, ifStatement, internalFunctionTypes, mappings, modifierPlaceholder, modifiers, namedArguments, overrideDeclarations, receiveFunction, shortCircuit, tryStatement, tupleExpressions, variableDeclarations, whileStatement | eventLog, rawCalldata, rawReturndata |
| lexerRules | `Layout` | contracts, identifiers, inheritance, logicalStorageBase, names | storageLayout |
| lexerRules | `RBrace` | arithmetic, assignment, blocks, conditional, contracts, enumDeclarations, functionCalls, imports, inheritance, interfaces, libraries, namedArguments, operatorAliases, shortCircuit, structDeclarations, usingFor | storageLayout |
| lexerRules | `RParen` | arithmetic, assignment, catchClauses, conditional, constructors, creationTry, doWhileStatement, errorDeclarations, eventDeclarations, externalFunctionTypes, fallbackFunction, forStatement, freeFunctions, functionCalls, functions, ifStatement, internalFunctionTypes, mappings, modifierPlaceholder, modifiers, namedArguments, overrideDeclarations, receiveFunction, shortCircuit, tryStatement, tupleExpressions, variableDeclarations, whileStatement | eventLog, rawCalldata, rawReturndata |
| lexerRules | `Returns` | creationTry, externalFunctionTypes, fallbackFunction, freeFunctions, functions, internalFunctionTypes, tryStatement | rawCalldata, rawReturndata |
| lexerRules | `Semicolon` | breakStatement, constants, continueStatement, doWhileStatement, emitStatement, errorDeclarations, eventDeclarations, expressionStatements, fallbackFunction, forStatement, freeFunctions, functions, immutables, imports, modifierPlaceholder, modifiers, operatorAliases, receiveFunction, returnStatement, revertStatement, stateVariables, structDeclarations, transientState, tupleExpressions, usingFor, valueTypeDeclarations, variableDeclarations | eventLog, rawCalldata, rawReturndata |
| lexerRules | `SubDenomination` | etherUnits, timeUnits | removedUnits |
| lexerRules | `Virtual` | fallbackFunction, freeFunctions, functions, modifierPlaceholder, modifiers, receiveFunction | rawCalldata, rawReturndata |
| lexerRules | `YulComma` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `YulDecimalNumber` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `YulEVMBuiltin` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `YulIdentifier` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `YulLParen` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `YulRBrace` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `YulRParen` (supplement) | canonicalRethrow | inlineAssembly |
| lexerRules | `YulWS` (supplement) | canonicalRethrow | inlineAssembly |
| astClasses | `FunctionCallOptions` | callOptions, valueOption | create2Salt, gasOption |
| astClasses | `InlineAssembly` | canonicalRethrow | inlineAssembly |
| astClasses | `Literal` | addressLiterals, booleanLiterals, etherUnits, hexLiterals, numericLiterals, stringLiterals, timeUnits, unicodeLiterals | removedUnits |
| astClasses | `ModifierDefinition` | modifiers | invalidModifierBody |
| astClasses | `PlaceholderStatement` | modifierPlaceholder | invalidModifierBody |
| astClasses | `StorageLayoutSpecifier` | logicalStorageBase | storageLayout |
| functionKinds | `BareCall` | emptyDataValueCall | lowLevelCall |
| functionKinds | `Creation` | creationTry, newContract | create2Salt |
| functionKinds | `Event` | emitStatement | eventLog |
| functionKinds | `SetValue` | valueOption | removedAliases |
| globalNames | `block` | blockTimestamp | blockBasefee, blockBlobbasefee, blockChainid, blockCoinbase, blockDifficulty, blockGaslimit, blockNumber, blockPrevrandao, blockSlotnum |
| globalNames | `msg` | msgSender, msgValue | rawCalldata |
| yulBuiltins | `add` (supplement) | canonicalRethrow | inlineAssembly |
| yulBuiltins | `mload` (supplement) | canonicalRethrow | inlineAssembly |
| yulBuiltins | `revert` (supplement) | canonicalRethrow | inlineAssembly |
| compilerTokens | `Abstract` | contracts, inheritance | storageLayout |
| compilerTokens | `Anonymous` | eventDeclarations | eventLog |
| compilerTokens | `Assembly` (supplement) | canonicalRethrow | inlineAssembly |
| compilerTokens | `Assign` | assignment, compoundAssignment, constants, immutables, stateVariables, transientState, tupleExpressions, variableDeclarations | unsignedRightShift |
| compilerTokens | `AssignAdd` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `AssignBitAnd` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `AssignBitOr` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `AssignBitXor` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `AssignDiv` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `AssignMod` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `AssignMul` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `AssignSub` | assignment, compoundAssignment | unsignedRightShift |
| compilerTokens | `Comma` | arithmetic, assignment, calldataLocation, conditional, constructors, enumDeclarations, errorDeclarations, eventDeclarations, functionCalls, functions, imports, inheritance, inlineArrays, memoryLocation, namedArguments, operatorAliases, overrideDeclarations, shortCircuit, storageLocation, tupleExpressions, tupleTypes, usingFor, variableDeclarations | eventLog |
| compilerTokens | `Contract` | contracts, inheritance | storageLayout |
| compilerTokens | `Event` | eventDeclarations | eventLog |
| compilerTokens | `External` | fallbackFunction, receiveFunction, visibility | rawCalldata, rawReturndata |
| compilerTokens | `Fallback` | fallbackFunction, freeFunctions, functions | rawCalldata, rawReturndata |
| compilerTokens | `Indexed` | eventDeclarations | eventLog |
| compilerTokens | `LBrace` | arithmetic, assignment, blocks, conditional, contracts, enumDeclarations, functionCalls, imports, inheritance, interfaces, libraries, namedArguments, operatorAliases, shortCircuit, structDeclarations, usingFor | storageLayout |
| compilerTokens | `LParen` | arithmetic, assignment, catchClauses, conditional, constructors, creationTry, doWhileStatement, errorDeclarations, eventDeclarations, externalFunctionTypes, fallbackFunction, forStatement, freeFunctions, functionCalls, functions, ifStatement, internalFunctionTypes, mappings, modifierPlaceholder, modifiers, namedArguments, overrideDeclarations, receiveFunction, shortCircuit, tryStatement, tupleExpressions, variableDeclarations, whileStatement | eventLog, rawCalldata, rawReturndata |
| compilerTokens | `RBrace` | arithmetic, assignment, blocks, conditional, contracts, enumDeclarations, functionCalls, imports, inheritance, interfaces, libraries, namedArguments, operatorAliases, shortCircuit, structDeclarations, usingFor | storageLayout |
| compilerTokens | `RParen` | arithmetic, assignment, catchClauses, conditional, constructors, creationTry, doWhileStatement, errorDeclarations, eventDeclarations, externalFunctionTypes, fallbackFunction, forStatement, freeFunctions, functionCalls, functions, ifStatement, internalFunctionTypes, mappings, modifierPlaceholder, modifiers, namedArguments, overrideDeclarations, receiveFunction, shortCircuit, tryStatement, tupleExpressions, variableDeclarations, whileStatement | eventLog, rawCalldata, rawReturndata |
| compilerTokens | `Returns` | creationTry, externalFunctionTypes, fallbackFunction, freeFunctions, functions, internalFunctionTypes, tryStatement | rawCalldata, rawReturndata |
| compilerTokens | `Semicolon` | breakStatement, constants, continueStatement, doWhileStatement, emitStatement, errorDeclarations, eventDeclarations, expressionStatements, fallbackFunction, forStatement, freeFunctions, functions, immutables, imports, modifierPlaceholder, modifiers, operatorAliases, receiveFunction, returnStatement, revertStatement, stateVariables, structDeclarations, transientState, tupleExpressions, usingFor, valueTypeDeclarations, variableDeclarations | eventLog, rawCalldata, rawReturndata |
| compilerTokens | `Virtual` | fallbackFunction, freeFunctions, functions, modifierPlaceholder, modifiers, receiveFunction | rawCalldata, rawReturndata |
| AddressTypeMembers | `call` | emptyDataValueCall | lowLevelCall |
| nativeMemberOwners | `AddressType` | addressBalance, sendTransfer | addressCode, addressCodehash, lowLevelCall, delegatecall, lowLevelStaticcall |
| nativeMemberOwners | `FunctionType` | functionSelector, functionAddress, errorEventSelector | removedAliases |

### Named feature combinations

| construct | in-profile IDs | excluded IDs |
|---|---|---|
| `f{value:v,gas:g}(…)` | callOptions, valueOption | gasOption |
| `new C{salt:s,value:v}(…)` | callOptions, newContract, valueOption | create2Salt |
| byte-oriented `fallback(bytes calldata) returns (bytes memory)` | fallbackFunction | rawCalldata, rawReturndata |
| `emit E(args)` under a log-observing property | emitStatement, eventDeclarations | eventLog |
| `assembly { revert(add(d,32), mload(d)) }` vs any other assembly | canonicalRethrow | inlineAssembly |
| `(bool ok,) = a.call{value:v}("")` vs `a.call(data)` | emptyDataValueCall, callOptions, valueOption | lowLevelCall, rawReturndata |
| literal `layout at` base vs physical layout | logicalStorageBase | storageLayout |
| `T transient x` vs physical transient slots | transientState | transientLayout |
| loops/recursion vs gas/stack exhaustion | termination, recursiveCalls | machineResources |
| `send`/`transfer` vs exact stipend | sendTransfer | gasOption, machineResources |
| `type(C).creationCode`/`runtimeCode` vs `address.code` | creationCode, runtimeCode | addressCode, addressCodehash |
| `block.timestamp` vs other `block.*`/`tx.*` members and hashes | blockTimestamp | blockCoinbase, blockDifficulty, blockPrevrandao, blockNumber, blockGaslimit, blockChainid, blockBasefee, blockBlobbasefee, blockSlotnum, txOrigin, txGasprice, blockhashBuiltin, blobhashBuiltin |
| `msg.sender`/`msg.value` vs `msg.data`/`msg.sig` | msgSender, msgValue | rawCalldata |
| `msg.data[4:]` (slice of raw calldata) | rangeAccess, calldataLocation | rawCalldata |
| `catch (bytes memory d)` vs raw low-level return bytes | catchClauses, revertPayloads | rawReturndata |
| `view` external call vs low-level `staticcall` | staticCallRestriction, externalTypedCalls | lowLevelStaticcall |
| linked library call vs `delegatecall` | externalLibraryCalls | delegatecall |
<!-- END generated by scripts/roadmap-g00-scope.py -->

## Remaining obligations

The profile is **decided**: every exclusion is tier A, every abstraction has
its Q2 outcome, and `fixedPoint` is in profile. It is **not frozen** until the
pin work below is done.
- The 30 exclusions stay refused; closure is against tier-A rows only.
- Theorem contracts: the settings (solc's two pipelines, solc 0.8.38, Osaka)
  and static code constants (Q5: the `Artifact` table).
- Extend this ledger through admission → lowering → backend → EVM →
  theorem, including the `combination-*` symbols, the rethrow supplement and
  the 17 named combinations.
- Provenance: the empty-link-map rule and session-side linking
  (disagreement 6); marking 0.8.34 fixtures as SolKey compatibility checks
  only (disagreement 1); settings provenance for the two pipelines
  (disagreement 7).
- EVM: the Osaka fork for the core machine and the bridge
  (`TargetSchedule := "Cancun"`); reference-EVM versions (disagreement 5).
  The vector scripts are on Osaka.
- `abstract` rows with outcome `replace` (`worldAssumptions`, `sendTransfer`,
  `emptyDataValueCall`): replace the premise or propose it again;
  `callbackSemantics` (`provedSpecialCase`): the special-case proof of the
  no-callback reading in the interface environment.
- `fixedPoint`: a reference semantics encoding the second-round fixed-point
  answers (shifts stay rejected), then source, admission, lowering and
  backend; until then admission keeps fixed-point input refused (by
  `validateNode`'s `solidity.fixedPoint` diagnostic, not the scope scan).
- Check the seven `upstream` rows against the pinned corpus.
- Outside this document: `docs/solidity-scope.md` still says
  "`fixedPoint` is still scoped `upstream`" and "the 174 in-profile count"
  (Manifest follow-up). ("Fixed-point syntax remains upstream incomplete"
  there is still true of solc.)
- Every in-profile row, at its current status (see [Counts](#counts)).
