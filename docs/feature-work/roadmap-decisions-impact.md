# Impact of the 2026-10-29 scope decisions

This audit lists what each
[user decision](../solidity-scope.md#user-decisions-2026-10-29) affects in
the repository. That covers Lean definitions and theorems, calculus rules,
examples and TestSuite expectations, scripts and documents. The tables record
the verdict on the existing proofs at the audit base, rather than current
implementation status. The audit reopens no
decision and changes no Lean.

- **Base revision:** `caf52ecd4dde5d37cbc0098d47de1a01aa218285` ("Record
  resource and environment decisions"). Every `file:line` refers to it.
- **Method:** four read-only searches, one per decision cluster: hashes;
  environment and payments; resources; pins, settings and observations.
  Each used `grep`/`sed` only, and no Lean server. Every cited line was then
  re-read at the base, and the claims marked F were checked against the
  refuting theorem.
- **Companion:** the compiler restriction ledger
  [roadmap-g04-restrictions.md](roadmap-g04-restrictions.md). Its R32–R36 and
  its [§8](roadmap-g04-restrictions.md#8-decision-follow-up-2026-10-29) carry
  the decided premise forms. This document does not repeat R-rows; it cites
  them.

**Verdict key.** Every Lean theorem cited stays kernel-checked. A decision
changes which theorems count as evidence for the public claim.

| Mark | Meaning |
|---|---|
| **V** | Valid as a statement about a narrower environment, such as a history-free oracle, the no-callback reading, the gasless machine or a source with a depth cutoff. It may become a special case or corollary of the final theorem. |
| **R** | The definition or statement must change shape to meet the decision. The existing theorem stays true of the old definition, but is not the required statement. |
| **F** | The claim it carries is false under the decided environment: a theorem used as a verdict there is refuted, or a document asserts the opposite of the decision. |
| **U** | Unaffected, or already consistent with the decision. |

## 1. Summary

| Decision | Existing proofs |
|---|---|
| 30 exclusions approved | U. The ledger and status wording are stale. |
| Abstract premises | V for every payment and callback result. R for `worldAssumptions` and the acceptance boolean. |
| Osaka | V for the Cancun vector evidence, which must be re-run |
| Eight `EvalOrder` combinations, solc 0.8.38 | U for the compiler (it works on elaborated `Prog`). R for the frontend settings. |
| `creationCode`/`runtimeCode` | R: the source reads solc's bytes from the fixture |
| Fixed point | R: manifest scope, admission, a frontend path past solc's refusal and a reference semantics |
| Idealized source | R: the 1024-frame recursion cutoff (§2.4) and the "open question" wording |
| Resource failures (with follow-ups) | V for the gasless machine and the cutoff source. R for the 1024-frame cutoff and the caller-halting nested exhaustion. F for "exhaustion ends the session" and the EVM-stack rationale of the depth bound. |
| Per-run hash premise | V for the symbolic machine and the per-goal calculus premise. R for `Slot`, `PublicCorrectness`. |
| History-dependent callees | V for every no-callback and fixed-table result, including the three `⊨ᶠ` examples whose docstrings already limit them to callees keeping the state. |
| Full observation | V for the bytes-less machine revert. R for the source halt classes. |
| `decode` export | R for `PublicCorrectness` |
| Answers regardless of gas | R: four texts justify the no-callback reading by the 2300-gas stipend |
| Whole input | R for `validateSettings` and the open-question wording |
| Dangling aliases | V for the compiler's refusal. R for the source's `push(v)` over a recycled slot. |
| Payments: any outcome | V for every payment theorem (history-free table) |
| Follow-up — sender funds | R for transaction entry |
| Follow-up — precompiles | R for calls to precompile addresses (read from the table) |

## 2. Per decision

### 2.1 The 30 exclusions

| `file:line` | Item | Verdict |
|---|---|---|
| `Solidity/Language/Features.lean:1771` | `Unmodelled` (22 constructors; `blockField` covers 9 fields, so 30 rows) | U |
| `Features.lean:1252`, `FeatureInfo.lean:1094`, `:1120` | `outsideScope`, `Unmodelled.excluded`, `Feature.exclusion_complete`: classification, not approval | U |
| `scripts/roadmap-g00-scope.py:36`, `:335` | `EXCLUSION_EVIDENCE`, `g00_status`: `exclude` still maps to `unresolved` | R (an evidence entry naming the decision) |
| `docs/feature-work/roadmap-g00-scope.md:18–24`, `:563–587` | "30 unresolved" wording, superseded by its own note at `:25` | R |
| `docs/coverage-plan.md:172` | scope row: "Unconfirmed exclusions remain unresolved work" | R (none remain unconfirmed) |

**Events and logs do not conflict.** `logs` stays excluded (`eventLog`,
`Features.lean:1478`). The `Event` of the full-observation decision is the session-event type of the
contracts (`Solidity/Roadmap/Contracts.lean:258`: deployment, call, answer,
transaction), not an `emit` log. `Contracts.lean:241` and
[roadmap-g01-interfaces.md](roadmap-g01-interfaces.md) already say logs are
excluded observations. `emit` keeps evaluating its arguments and erasing the
log (`emitStatement`, `Features.lean:963`; the `eventLog` row, `:1478–1481`).

### 2.2 Environment, callees and payments

These four decisions act together. Callees and payment recipients outside
the system follow history-dependent strategies with unbounded reentrancy.
Recipients inside the system run their own code. Answers range over all
outcomes whatever gas is forwarded. The no-callback reading must be a proved
special case. Neither `worldAssumptions` nor a payment-acceptance boolean is
an approved premise.

**Source environment**

| `file:line` | Declaration | What it assumes | Verdict |
|---|---|---|---|
| `Solidity/Language/Features.lean:220`, `:1373` | `worldAssumptions` row | the premise the abstract-premises decision did not approve | R (replace or propose again) |
| `Features.lean:1183` | `callbackSemantics` row | the modality is chosen by option | R (callbacks become the default, no-callback a lemma) |
| `Solidity/Semantics/State.lean:110` | `TTx.ext` | a fixed per-transaction table: identical calls read one entry, with no history, and a callback leaves `tx` unchanged | R (a history-dependent strategy) |
| `Solidity/Semantics.lean:111` | `sendKey` | a payment answer depends on address and amount only | R |
| `Solidity/Semantics/Run.lean:164` | `State.canPay` | funds plus a table lookup; no entry means accept | R (any outcome, history-dependent) |
| `Run.lean:877` | `TRun.tryCall` | address `0` reverts (kept by the history-dependent-callees decision); every other receiver, precompiles included, is read from the table | R for precompiles and history; U for address `0` |
| `Solidity/Semantics/Callback.lean:153` | `StateInv.pay` | the no-callback switch as a premise | R (a proved special case) |
| `Callback.lean:493–542` | `ExecS` transfer and send constructors | invariant havoc for the callee; `tx` fixed | V for the box; under unbounded reentrancy the invariant `J` must be a proved contract invariant |
| `Callback.lean:1259`, `:1282`, `:1504` | `Prog.exec_run`, `Frames.exec_run`, `ExecP.eq_run` | the deterministic run over the fixed table | V, and the seed of the "no-callback is a special case" lemma |
| `Solidity/Semantics/RunFrame.lean:1158` | `State.havoc` | own balance arbitrary, not tied to the ledger | V (a sound over-approximation, too loose for diamonds under the ledger reading) |

**Compiler and machine** (restriction ledger R32, R33)

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Evm/Machine.lean:336`, `:574` | `Machine.accepts`, the `CALL` step | R (account execution or a shared history-dependent strategy) |
| `Machine.lean:346` | `Machine.init` (every payment accepted) | V |
| `Solidity/Evm/Sim.lean:223`, `:226` | `funds`, `oracle` fields | R (a joint world/payment relation) |
| `Solidity/Evm/Stmt.lean:892` | `transfer_sim` | V |
| `Solidity/Evm/Correct.lean:1089`, `:1181`, `:1197` | `compile_correct`, `Sim.init`, `compile_storage` | V. The R32 disjunct is still to discharge. |
| `Bridge/SolidityBridge/Evm.lean:153`, `:171`; `Bridge/SolidityBridge/CompilerSimulation.lean:45` | `compile_trace_complete`, `compile_terminates_iff`, `Compiler.bisimulation`: Bridge results under `Prog.pays P = false` | V |
| `Solidity/Evm/Examples.lean:268`; `Solidity/Tools/DiffTest.lean:275` | `transfer_refused` and the differential tester, each with a hand-written `accepts` | R when `accepts` goes |

**Calculus and examples**

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Calculus/CallbackHolds.lean:153` | `TransferSem`: its docstring justifies no-callback by the 2300-gas stipend | R: a stale rationale under the answers-regardless-of-gas decision (the stipend fact stays true; it no longer justifies the reading). The definition is U. |
| `CallbackHolds.lean:174`, `:329`, `:334` | `validT_noCallback`, `validC_false_iff`, `validT_noCallback_iff` | V |
| `Solidity/Calculus/Rules.lean:735`, `:746`, `:754`, `:899` | `transferNoCallbackBox`, `sendNoCallbackBox`, `sendNoCallbackDiamond`, `tryCallNoCallbackBox` | V (sound for `holds`, the reading where callees keep the state) |
| `Rules.lean:1026`, `:1063` | `tryCallDiamond`, `transferDiamond` (close to `false`) | U (conservative) |
| `Solidity/Calculus/CallbackRules.lean:25` | `CallbackTaclet` | V (fixed table); `transferWithCallbackDiamond` stays unclaimed |
| `Solidity/Calculus/CallbackSound/Rules.lean:485`, `:522`, `:565`, `:728`, `:841` | `holdsC_transferCb`, `holdsC_sendCb`, `holdsC_tryCb`, `holdsC_trySelfCb`, `holdsC_sendDet` | V |
| `Solidity/Examples/Tactics/Callback.lean:112`, `:120` | `withdrawUnsafe_valid` (`⊨ᶠ`), `withdrawUnsafe_noCallback` | V: the docstring limits them to "without callbacks"; `withdrawUnsafe_withCallback` (`:252`) shows the property fails under callbacks, so neither may be cited as a verdict for the decided environment |
| `Callback.lean:287` | `withdrawCall_valid` (`⊨ᶠ`, callee keeps the state) | V (the docstring states the reading) |
| `Solidity/Examples/Tactics/TryCatch.lean:269` | `selfCall_valid` (`⊨ᶠ`) | V (the docstring states the reading); `selfCall_noCallback` (`:288`) shows it fails even under the no-callback reading |
| `Solidity/Frontend/Testing.lean:226` | TestSuite obligations stated as `ValidT` with an explicit `TransferSem` | V; restate at the callback reading |
| `Solidity/Examples/Tactics/SelfCall.lean:156` | `noCodeAtZero` | U (assumption kept) |

**Documents:** [options.md](../options.md) O1/O7 and the `call{value:}` row of
[solc-alignment.md](../solc-alignment.md#where-the-interpreter-follows-solc-not-key)
("under which the no-callback reading is the EVM's") (the stipend justification),
[correctness.md](../correctness.md) "Payments" (table acceptance),
[function-specs.md](../function-specs.md) (invariant only at `withCallback`).
Each is R under these decisions. None is edited here; the
§4 payment-wording fix in options.md O4 is a different, factual correction.

### 2.3 Follow-ups — sender funds, precompiles, `this` and own balance

| `file:line` | Declaration | What it assumes | Verdict |
|---|---|---|---|
| `Solidity/Semantics/Lifetime.lean:50` | `World.enter` | credits `msg.value` with no sender ledger | R (an unaffordable transaction is invalid and never executes) |
| `Solidity/Semantics/ContractWorld.lean:134` | `World.enter` | an unaffordable transaction gives `.error .revert` | R (invalid, not a revert) |
| `Solidity/Semantics/Deploy.lean:22` | fresh deployment state | `selfBalance := tx.msgValue` | R (own balance follows the ledger, prefunded addresses included) |
| `Lifetime.lean:79` | `World.accepts` (`selfAddress = s.address`) | `this` from deployment | U |
| `Run.lean:877` | `TRun.tryCall` (see §2.2) | precompile addresses answered from the table | R (their EVM definitions; the crypto ones through the fixed functions) |
| `Solidity/AST.lean:933` | `HashKind` (`sha256`, `ripemd160`, `ecrecover` builtins) | fixed functions | U |
| `Solidity/Roadmap/Contracts.lean:263` | `Event.call` ("outside the system") | precompile calls would be environment events | R (precompiles are not environment code) |

[lifetime.md](../lifetime.md) and [semantic-gaps.md](../semantic-gaps.md)
(the precompile note) are R; the address-0 assumption there is U.

### 2.4 Idealized source, resource failures and follow-ups

The source is idealized: unbounded fuel and recursion. Running out of gas,
including the 1024 call-depth limit and gas exhaustion inside a callback, is
a failure the source allows. A nested external frame may revert to its
caller, which continues. A transaction may revert, and the session continues
with the next one. At the audit base, every resource stop (`exhausted`, the recursion
bottom, a push at `2^256`, the machine's `.fault`) is a halt that ends a
prefix and that both modalities accept.

| `file:line` | Declaration | What it assumes | Verdict |
|---|---|---|---|
| `Solidity/Roadmap/Contracts.lean:240` | outcome-section docstring: "Exhaustion of excluded resources is not an observation (it ends a prefix)" | exhaustion ends the session | F for gas and call depth |
| `Contracts.lean:104–112` | `Lang` (`Res`, `Admissible`, `sem`) | one resource bound per session | R. Allowed failures must enter through `Env` (or `sem` becomes a relation), because `sem` is a function. |
| `Contracts.lean:302`, `:319` | `SourceSpec.Idealized`, `SourceSpec.NonVacuous` | `Idealized` is decided (drop "open question"); a revert witness becomes trivial once any transaction may revert | R |
| `Contracts.lean:382` | `EvmSpec` (resources "gas, memory, stack and code size") | code size is a resource | R (drop code size: EIP-170/EIP-3860 idealization) |
| `Contracts.lean:451–455` | `typedRunPrefixes` and its docstring (`recDepth`) | `.exhausted` completes as an error | R (a frame or transaction revert) |
| `Solidity/Syntax/Scoped.lean:469`; `Solidity/Syntax/Elab/Arms.lean:997`, `:1009` | `recDepth := 1024` with `recUnroll`, `Prog.recBase`, and where the elaborator writes them | internal recursion cut at 1024 frames | R under the idealized-source and resource-failure decisions: frames live in memory and only gas bounds depth (the cutoff's `exhausted` asserts nothing false, but breaks the idealization) |
| `Solidity/Semantics/Run.lean:58` | `THalt` (`exhausted`) | a halt both modalities accept | R (a failure the caller sees) |
| `Run.lean:876` | `TRun.tryCall` docstring: "one that exhausts or diverges halts the caller alike" | a nested exhaustion is not caught | R under the nested-frame follow-up: the caller must see a revert and continue |
| `Solidity/Semantics/Callback.lean:1120` | `ExecS.trySelfHalt` on an exhausted self-call | as above | R (same) |
| `Solidity/Semantics/Storage/Ops.lean:916` | `Storage.full` (push at `2^256` → `exhausted`) | a length cap as a resource stop | V; the transaction-level reading becomes an allowed revert |
| `Solidity/Semantics/RunFrame.lean:34` | `Modality.onTHalt` (the diamond accepts `exhausted`) | decision 15 of [intrinsic.md](../intrinsic.md) | V for the intrinsic run; the completion transfer into the calculus must exclude it |
| `Solidity/Calculus/Recursion.lean:164`; `Solidity/Calculus/RecursionCallback.lean:116,133`; `Solidity/Semantics/Callback.lean:331` | `RecContract.base`: the bottom frame meets every contract; the callback variant and `recUnroll_induct` read the same frames | the 1024-frame unrolling | R (no bottom once the cutoff goes) |
| `Solidity/Examples/Tactics/Recursion.lean:301` | the countdown diamond, true because of the bottom frame | the cutoff | R (needs a termination argument) |
| `tests/upstream/RecursionResource.lean:13` | `bottom_exhausted` | the cutoff exists | R (obsolete once the cutoff is removed) |
| `Solidity/Tools/Upstream.lean:296` | `exhausted` reported as blocked, never as an EVM failure | — | R (may match an empty-data revert) |
| `Solidity/Evm/Machine.lean:359` | `Out` (`.fault` for divergence); no gas | the gasless machine | V |
| `Solidity/Evm/Compile.lean:298` | `assumeFalse ⇒ none` | exhaustion outside the fragment | V |
| `Solidity/Evm/MemoryCompile.lean:51` | `frameNeedProg` | frames in memory | U (consistent with the resource-failure decision) |
| `Solidity/Language/Features.lean:1483` | `machineResources` row text | exhaustion ends a prefix | R |

Restriction-ledger rows: R08 is R at the source (the cutoff), R27, R38 and R39 are R,
and R25's capacity premise can be discharged as an allowed out-of-gas
revert. R24 (`Panic(0x41)` at `2^64`) is U.

**Documents:** the "Recursion depth" row of
[solc-alignment.md](../solc-alignment.md#where-the-interpreter-follows-solc-not-key)
is F (it states a 1024-frame source bound). Its "Gas" and "Array lengths"
deltas, [lifetime.md](../lifetime.md), [kernel-port.md](../kernel-port.md)
"Recursion", and decision 15 of [intrinsic.md](../intrinsic.md) are R. The
idealized-source, resource-failure and gas-answer text of
[roadmap-g01-interfaces.md](roadmap-g01-interfaces.md) is R. None is edited
here, because each rewrite depends on restating the source resource model.
`scripts/evm-reference/README.md` already disables the code-size caps
(U).

### 2.5 Hashes

The source already treats hashes as fixed functions, not environment
inputs (`keccakBytes`, `HashKind.apply`, `Solidity/Semantics/Heap.lean:466–530`).
No `Function.Injective` hypothesis on a hash exists anywhere. The decision
falls on the machine, the contracts and the calculus bridge.

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Evm/Machine.lean:99`, `:106` | `Slot`, `Slot.add`: global injectivity and no wrap, built into the type | R (numeric slots under the per-run premise) |
| `Solidity/Evm/Layout.lean:212`, `:310` | `Slot.add_inj`, `occ_entries_disjoint` | V on the symbolic machine; on words, a lemma under the per-run premise |
| `Solidity/Evm/Repr.lean:85`, `:805` | `ReprAt.map`, `OccAt.kind_unique` | R with `Slot` |
| `Solidity/Evm/Correct.lean:1089` | `compile_correct` (symbolic machine) | V; the bridge to numeric slots carries the premise |
| `Bridge/SolidityBridge/ExternalEvm/Obstructions.lean:15`, `:65` | `no_injective_slot_encoding`, `slot_add_wrap_mismatch` | U (the evidence that no global premise is possible) |
| `Solidity/Calculus/HashPremise.lean:87`, `:117` | `Fml.HashFree`, `Fml.ValidH`: a per-goal premise over the formula's own hashes | V. It is not the per-run premise; specification transfer must bridge the two. |
| `Solidity/Calculus/Decision.lean:724`; `Solidity/Calculus/HashSwap.lean:828` | `decideHashK_sound`, `Fml.swPrefix_validH` | V (verdicts are `ValidH`) |
| `Solidity/Roadmap/Contracts.lean:410`, `:423`, `:435` | `PublicCorrectness`, `SpecTransfer`, `PublicCorrectness.transfer`: no hash premise | R (add the per-run premise; re-prove `.transfer`) |
| `Solidity/Language/Features.lean:998` | `keccakBuiltin` row (`abstract`) | U in substance; "abstract" now means a fixed parameter |
| `Solidity/Keccak.lean`, `Solidity/Hashes.lean`, `Solidity/Secp256k1.lean` | the fixed functions | U (the approved instantiation) |

At the audit base, the random-oracle bound has no Lean artifact; the
hash-collision-bound task owns it. The per-run predicate is also missing: its
statement belongs to the contracts interface, and its use to numeric storage
slots. Documents to restate: [roadmap-g01-interfaces.md](roadmap-g01-interfaces.md) ("no
hash-injectivity premise") and [bridge.md](../bridge.md) (§ on injective
encodings). [compiler-verification.md](../compiler-verification.md) now
points at the decision (§4 below).

### 2.6 Osaka

| Location | Pin | Verdict |
|---|---|---|
| `Bridge/vendor/EvmYul/Wheels.lean:148` | `TargetSchedule := "Cancun"`; the vendored EVM has no `CLZ` (EIP-7939) | R; the Bridge word lemmas do not depend on the fork (U) |
| `scripts/check-abi-vectors.mjs`, `check-call-exception-vectors.mjs`, `check-modifier-frames.mjs`, `check-recursive-types.mjs`, `check-self-power-data.mjs`, `check-operator-aliases.mjs`, `check-slice-copies.mjs`, `check-public-getters.mjs`, `check-transient-world-vectors.mjs`, `check-transient-vectors.mjs`, `check-source-admission.mjs`, `check-abi-hex-call.mjs` | `evmVersion: 'cancun'` and `Hardfork.Cancun` | V as Cancun evidence; re-run on Osaka |
| fixtures under `tests/solc/`, `tests/upstream/` | `"evmVersion": "cancun"` records | R (regenerate) |
| `Solidity/Frontend/Source.lean:169` | `validateSettings` accepts every listed EVM target | R (narrow to Osaka for the public profile) |
| `scripts/solidity-upstream.mjs`, `scripts/evm-reference/replay.mjs` | already Osaka | U |
| `scripts/evm-reference/`; hand-written vector runners | `common`/`util` pinned at 10.1.2 where the documentation says 10.1.3, and no lockfile for the vector runners. The scope follow-up asks to resolve it together with the re-pin. | R |

### 2.7 `EvalOrder` and the solc pin

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Syntax/Raw.lean:392` | `EvalOrder` (three flags, eight combinations) | U |
| `Solidity/Frontend/Import.lean:666` | `legacyOrderOverride`; modern imports reach only two combinations | R (settings must express all eight) |
| `Solidity/Evm/Correct.lean:1089` | `compile_correct` over elaborated `Prog` | U (holds for every order) |
| `Solidity/Frontend/Source.lean:154` | `parseCompiler` with the 0.8.34 and 0.8.38 pins | R (0.8.34 for SolKey compatibility only) |
| `scripts/solc-ast.mjs`, `scripts/solc-unit.mjs`, `.github/workflows/lean.yml` | 0.8.34 defaults | R |

### 2.8 `creationCode`/`runtimeCode`

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Frontend/Source.lean:360`, `:382` | `readCompilerCode`: solc's `bytecode`/`deployedBytecode` from the fixture | R (the decision makes these this compiler's bytes) |
| `Source.lean:287`; `Solidity/Frontend/SolcJson/Body.lean:1063`, `:1208` | `requireCompilerCode`; the elaborator inlines solc's bytes as a `bytes(hex"…")` literal | R (the source takes the `Artifact` table as a parameter) |
| `Solidity/Roadmap/Contracts.lean:373`, `:281` | `Artifact` exists; `SourceSpec` has no `Artifact` parameter | R |

### 2.9 Fixed point

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Language/Features.lean:1488` | `fixedPoint`, scoped `upstream` | R (manifest change; the 174 in-profile count changes) |
| `Solidity/Frontend/SolcJson/Admission.lean:159` | fixed types classified and refused | R |
| — | reference semantics beyond solc 0.8.38, and a frontend path for programs solc 0.8.38 refuses (the public frontend reads solc JSON) | missing (the fixed-point-semantics task owns the semantics) |

### 2.10 Observation, state transfer, system boundary

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Roadmap/Contracts.lean:245`, `:258` | `Outcome` (revert bytes), `Event` | U |
| `Solidity/Evm/Machine.lean:359` | `Out.revert` without bytes | V (coarser than the decided observation) |
| `Solidity/Semantics/Run.lean:58` | `THalt`: panics 0x11/0x12/0x31/0x32 collapse to `.revert` | R |
| `Solidity/RevertBytes.lean` | selectors and `Panic` encoding | U (reusable) |
| `Contracts.lean:410` | `PublicCorrectness`: no `decode` conjunct; `EvmSpec` has no world type | R |
| `Solidity/Frontend/Source.lean:183` | `validateSettings`: "library linking is not in this source boundary" | R |
| `docs/solidity-features.json` | `externalLibraryCalls` (abstract) | R (linked libraries are in the system) |

### 2.11 Dangling aliases

| `file:line` | Declaration | Verdict |
|---|---|---|
| `Solidity/Evm/Compile.lean:87`, `:161` | `Frag.dropFragile`, `bindFl` (R36) | V (a refusal to remove) |
| `Solidity/Evm/Sim.lean:216` | `Sim.fragile` (live elements only) | V |
| `Solidity/Semantics/Storage/Ops.lean:785` | `pushSlot`: an empty push exposes the recycled slot as solc leaves it | U |
| `docs/solc-alignment.md` "`push` over a recycled slot" | `push(v)` lays a struct or array on fresh slots (`SVal.strip`), dropping what solc keeps; the entry records the delta correctly | R for the source (a source/solc delta now in profile) |
| `Solidity/Calculus/Rules.lean:704`, `:708` | `storagePopSave`, `storagePopSaveMappingElement` | U |
| `Solidity/Examples/Tactics/StorageDangling.lean`, `Solidity/Examples/Tactics/Dangling.lean` | dangling-survives theorems; docstrings say "undefined" | V; reword docstrings |

[solc-alignment.md](../solc-alignment.md#arrays-past-their-end) still
classifies the dangling writes as compiler-specific migration cases. That
wording is R for S04.01; it is not edited here, because the
`push(v)` delta must be fixed first.

## 3. Codex lanes whose assumptions change

The lane names are those of the audit base. Each row records the assumption
that work relied on, not a current assignment.

| Lane | Assumption that no longer holds |
|---|---|
| diamond-payments | Acceptance is a history-free table or boolean (`canPay`, `Sim.oracle`, `Machine.accepts`); `transferDiamond`'s rationale; the R32 disjunct |
| diamond-try | A self-call that exhausts halts the caller; `holdsC_tryCb`/`holdsC_trySelfCb` read a fixed table |
| readonly-external | External frames cannot fail on resources; precompile addresses answered by the table |
| revert-outcome-specs | Gas and call-depth failures are reverts the caller sees; answers are history-dependent; panic codes must be kept |
| evm-control-flow | `.fault` stands for divergence; on Osaka a non-terminating transaction is an out-of-gas revert and the session continues (R38) |
| evm-storage-slots | Symbolic slots with global injectivity (R34); must not add a global encoding; dangling aliases in profile (R36) |
| evm-byte-memory | `KECCAK256` from the stack (R35); Osaka fork |
| memory-loops | Divergence/prefix correspondence (R38) under per-transaction revert |
| memory-internal-calls | Frames in memory with no depth cutoff |
| memory-storage-copy | `occ_*_disjoint` holds only on symbolic slots |
| abi-lazy-calldata | Exact ABI bytes are the observation |
| function-ref-args | Recursion through function values has no cutoff |

## 4. Stale documentation

The audit applied the following Markdown corrections outside
`Solidity/Evm/**` (restriction ledger §4), distinct from the unresolved docstrings below:

- [compiler-verification.md](../compiler-verification.md):
  - the `compile_storage` block now has disjunct (iv) and the `Fin W`/`hbalance` signature;
  - `compile_net` quantifies over `Fin W`;
  - the payment disjunct is described as a stale weakening no proof reaches;
  - loops are admitted (`LOOP`), and copy loops are simply not emitted;
  - the loop-payment refusal is explained by `TurnRel`;
  - the slot and `accepts` bullets point at the decisions.
- [assurance.md](../assurance.md): the per-allocation premise is
  distinguished from the public `AllocationInput` premise.
- [solc-alignment.md](../solc-alignment.md#where-the-interpreter-follows-solc-not-key):
  the `transfer` row now says both sides revert on refusal.
- [options.md](../options.md) O4: the `transfer` diamond rationale no longer
  says the run books a refused payment.

**Child obligations: Lean docstrings** (left to their owners):

| Location | Stale text |
|---|---|
| `Solidity/Evm/Compile.lean:25–26` | "no `send`/`try`/loop" (loops are admitted at `:307`) |
| `Solidity/Evm/Compile.lean:228` | `Stmt.pushes`: "since the fragment has no loop" |
| `Solidity/Evm/Stmt.lean:889–891`; `Solidity/Evm/Correct.lean:976–981` | `transfer_sim`; `stmt_sim` (`Correct.lean:985`): "the machine alone reverts" on refusal |
| `Solidity/Evm/Correct.lean:1077–1081`, `:1188–1195` | `compile_correct`, `compile_storage` docstrings, same |
| `Solidity/Evm/Repr.lean:771` | cites `TyCtx.dropFragile`; the definition is `Frag.dropFragile` |
| `Solidity/Theorems.lean:264` | `compiler_correct` docstring, same payment wording |
| `Solidity/Calculus/Rules.lean:1061–1062` | `transferDiamond` rationale: "reverts the machine alone" |
| `Solidity/Evm/Machine.lean:333–335` | `accepts` docstring: the 2300-gas stipend as the reason for a boolean answer |
| `Solidity/Examples/Tactics/TryCatch.lean:258–259` | stipend wording for the no-callback reading |

## 5. Questions

None. Every decision can be met as stated. Two choices are design work for
the owners, not scope questions:

- how allowed resource failures enter `Lang` (through `Env`, or `sem` as a
  relation);
- how `ValidH` (per goal) relates to the per-run premise in specification
  transfer.

## 5a. Second-round decisions

The second round of user decisions is recorded in `origin/master`
(`7a6a8975`), `docs/solidity-scope.md`, section "Second round (2026-10-29)",
after this audit's base. The rows below grade the second round against the
same base with the same key. Each row received a reread; this pass included
no separate search.

| Decision | Revises | Affected here | Verdict |
|---|---|---|---|
| Settings revised: solc's two pipelines only (legacy order with the pragma's ABI coder; via-IR with coder v2) | §2.7, §1 (settings row) | `legacyOrderOverride` (`Solidity/Frontend/Import.lean:666`) no longer needs to express six more combinations: modern imports already reach the two pipeline orders. The ABI coder becomes a settings axis that `Solidity/Frontend/Source.lean` and `Solidity/Frontend/SolcJson/Admission.lean` already read. `compile_correct` is U. | U for the order; R for stating the public theorem over two pipelines |
| Osaka gas caps (EIP-7825, block limit) idealized | §2.4 | No Lean models gas. "Any transaction may revert from gas exhaustion" now covers only a gas limit chosen too low. The `Contracts.lean:382` resource list gains the cap idealization. | U for Lean; R for `EvmSpec` |
| Forced ether credited by the environment | §2.3, R32/R33 | `Sim.netSelf` (`Solidity/Evm/Sim.lean:211`, "the contract's own entry is never moved") and `compile_net` hold within one transaction without environment frames (V). `State.havoc` (`Solidity/Semantics/RunFrame.lean:1158`) already lets the own balance change across a callback: U, now justified. `World.enter` (`Solidity/Semantics/Lifetime.lean:50`, `Solidity/Semantics/ContractWorld.lean:134`) has no credit between transactions. | V / R |
| Stipend cost rule for payments to our own instances | §2.2 (stipend texts), R33 | A carve-out from the answers-regardless-of-gas decision. For our own instances the rule decides whether `receive`/fallback runs within 2300 gas; for environment callees, answers still range over all outcomes. The stipend texts in §2.2 and §4 stay R: they must say which case they cover. The rule has no Lean artifact, and the compiler must enforce failure for bodies it does not admit. | R |
| Hash regions (length ≤ L at a hashed slot, about q²·L/2²⁵⁶) | §2.5, R34 | The premise now covers what `Slot.add`'s no-wrap (`Solidity/Evm/Machine.lean:106`) and `occ_entries_disjoint` (`Solidity/Evm/Layout.lean:310`) build into the symbolic machine: the regions at `data s`/`hash k s` offsets. Those lemmas are V and become dischargeable on words under the region premise. | V; R for `PublicCorrectness` |
| Empty link map only | §2.10 | `validateSettings` (`Solidity/Frontend/Source.lean:183`, `onlyKeys libraries []`) already admits exactly an empty map. The open part is that the session deploys and links every library itself. | U for the frontend check; R for deployment and linking |
| Fixed-point choices (`*`/`/`, conversions, rounding, shifts rejected, unary minus, `++`/`--`) | §2.9 | Shifts are rejected, which narrows the fixed-point decision. Fixed types are refused today (`Solidity/Frontend/SolcJson/Admission.lean:159`), so no existing proof is affected. | U for existing Lean; the semantics is missing |

The second round asks no new question of this audit.

## 6. Handoff

- **Base:** `caf52ecd4dde5d37cbc0098d47de1a01aa218285`.
- **Coverage:** the decision audit, the restriction-ledger update (R32–R36, §6
  answers, §8), the Markdown corrections in §4 and the second-round
  assessment in §5a.
- **Checked:**
  - every cited line re-read at the base;
  - every F verdict against the decision text, and the V verdicts of the `⊨ᶠ` examples against their refuting theorems (`withdrawUnsafe_withCallback`, `selfCall_noCallback`);
  - `scripts/check-doc-paths.sh` (no new missing reference).
- **Lean:** none changed, and no Lean server was used.
- **Historical validation:** `check-layers` (155 core modules, 0 reaching the
  elaborator), `check-orphans` (0 orphaned) and `check-trust` (0 findings)
  passed at the audit revision. `check-doc-paths` had the same 46 missing
  references as the base. These results do not validate the current tree.
- **Historical full-gate limits:** three `./run-lean.sh` runs on a 4-core,
  15 GB VM. In the first, `OpenLoops` ended with exit 137, out of memory in
  the parallel build. In the second, `lake build` completed (718 jobs), and
  the `SolkeyTestSuite` target `Derived17` ended with exit 137; it is
  documented to exceed 10 GiB (integration.md). In the third, `Derived17`
  built alone (262 jobs), and `check-solkey` reported the base count of 37
  mismatches. Neither exit comes from the audit, which changed no Lean. Peak
  memory is unknown because the sampler recorded nothing.
- **Child obligations:**
  - every R and F row above, by its owner;
  - the docstring table of §4;
  - the restriction ledger's §8 discharge requirements.

## Review

The audit methodology includes independent read-only finder and skeptic
reviews of `c8c88ef`, using git, grep and sed without a Lean server. Their
approximately 125 citation checks support the corrections below. Every
confirmed finding was re-read against the code and corrected in the reviewed
audit; these are historical review conclusions, not a review of the current
tree.

**Finder**

1. "`StmtOut.refused` is never constructed" read as false, because it is
   rebuilt at every propagation site. The precise claim is "only propagated
   from an inner `refused`, never originated", in compiler-verification.md
   and the restriction ledger's R32.
2. The idealized-source summary agrees with §2.4 after correction: the 1024-frame
   cutoff is R under that decision, not U.
3. Shifted citations corrected:
   - `roadmap-g00-scope.py:36/:335`;
   - `Callback.lean:1120` (the `exhausted` case);
   - `SelfCall.lean:156`;
   - `Correct.lean:985` and `:1188–1195`;
   - `Recursion.lean:164`, `RecursionResource.lean:13`, `Ops.lean:785`, `Source.lean:360`;
   - the `emit` claim, now cited to `emitStatement`/`eventLog`.
   The Bridge rows now name their theorems.
4. Omissions added:
   - the reference-EVM version disagreement;
   - the `creationCode` inlining in `SolcJson/Body.lean`;
   - the other users of the recursion cutoff (elaborator, `RecursionCallback`, `recUnroll_induct`, the `typedRunPrefixes` docstring);
   - the second hand-written `accepts` in `Tools/DiffTest.lean`.
5. The restriction ledger's §8 R36 citation is `Examples.lean:354`.

**Skeptic**

1. Confirmed:
   - the payment-refusal facts (the run reverts on refusal; no refusal originates);
   - `TurnRel`'s cases;
   - the quoted `compile_storage`/`compile_net` signatures;
   - the capacity wording;
   - events versus logs;
   - fixed hash functions;
   - the claim that no file the restriction ledger cites changed since `127c2ee`.
2. Several F verdicts were too strong under this document's own key:
   - the three `⊨ᶠ` examples are V, because their docstrings state the reading;
   - `recDepth`, the `tryCall`/`trySelfHalt` exhaustion, `RecursionResource`, `readCompilerCode` and the `push(v)` delta are R;
   - the `TransferSem` stipend text is a stale rationale (R).
   F now remains only where a text asserts what a decision denies: "exhaustion ends a prefix" and the EVM-stack rationale of "Recursion depth".
3. Missing stipend justifications added: the solc-alignment `call{value:}`
   row, `Machine.lean:333–335`, and `TryCatch.lean:258–259`.
4. The loop-payment explanation in compiler-verification.md now names the
   stale `StmtOut.refused` case, not only `TurnRel`.
5. The solc-alignment `transfer` row said a payment books `net` "and nothing
   else". It also debits the contract's balance (`State.pay`). Corrected.
6. Fixed point needs a frontend path past solc's refusal as well as a
   manifest change. Added to §1 and §2.9.

Rejected: none.
