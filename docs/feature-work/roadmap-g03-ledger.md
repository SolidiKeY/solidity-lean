# Constructor-to-theorem ledger

This ledger, part of the [full compiler roadmap](../coverage-plan.md), maps each
source constructor/feature through admission → lowering → backend → EVM →
theorem, including feature combinations and the decision-driven
obligations of the [binding user decisions](../solidity-scope.md#user-decisions-2026-10-29),
and records the lemma-level dependencies between those obligations. It closes
no obligation and changes no feature status: every row is open work.

- **Line numbers** below are computed by the checker at the head it runs on.
- **Deliverables:** this document, `scripts/roadmap-g03-ledger.py` (standard
  library only) and the generated [roadmap-g03-ledger.json](roadmap-g03-ledger.json).
  The ledger adds no Lean file and changes no manifest, generated feature
  file or TestSuite file.
- **Inputs, read only:** the scope table and combinations
  (`scripts/roadmap-g00-scope.py`, imported, not edited), the manifest and the
  upstream ledger, the roadmap contracts (`Solidity/Roadmap/Contracts.lean`), the
  [restriction ledger](roadmap-g04-restrictions.md), the decision table and
  `coverage-plan.md`, and the Lean import graph.
- **Result:** 174 in-profile rows plus `fixedPoint` (in scope by decision,
  manifest still `upstream`), 41 named combinations (17 from the scope
  freeze and 24 in-profile ones), 122 ledger-symbol combinations, 25
  decision-driven obligations and all 41 restrictions. 684 existing
  declarations are cited as partial coverage (648 on feature rows, 75 of them
  fixed-program regressions).
- **Sizes:** size flags are static proxies, not timings: more than 60 owned
  ledger cells, more than 12,000 edited lines, or an edited module over 2,500
  lines (`Frontend/SolcJson/Body.lean`, 2,586 lines, is flagged). Eleven
  flagged checkpoints need lemma splits. The module ledger finds 378 module
  findings (345 import inversions, 32 parallel imports, one shared write);
  the shared compiler foundation resolves 301, and each of the other 77 needs
  a recorded resolution.
- **Decisions** ([solidity-scope.md](../solidity-scope.md#second-round-2026-10-29)):
  the settings cover solc's two pipelines only, so the other six `EvalOrder`
  combinations are dropped (D04). The other answers extend D07 (fixed-point
  semantics; shifts refused), D09/D20 (Osaka gas caps; "gas exhaustion"),
  D11 (hash regions), D16 (empty link map only) and add D23 (forced ether),
  D24 (the stipend cost rule) and D25 (the shared compiler foundation). The
  ledger cites `Contracts.lean` as it stands, not a revised contract.

## Method and reproduction

```sh
# Regenerate the JSON ledger and the generated block below.
python3 -I scripts/roadmap-g03-ledger.py --write
# Check: every stage has an obligation or a recorded reason, every named
# combination, restriction and binding decision has a row, every cited
# declaration is declared in its file, outputs are current.
python3 -I scripts/roadmap-g03-ledger.py --check
# The scope check, which this ledger extends (unchanged).
python3 -I scripts/roadmap-g00-scope.py --check
```

**Stages.** `source`: the independent source definition;
`admission`: syntax and static checking, including every row's
classification; `lowering`: source → intrinsic; `backend`: intrinsic →
abstract machine and executable code; `evm`: the bridge to the pinned EVM;
`theorem`: the composition theorems and the roadmap contracts (`Admission`,
`Lowering`, `Compilation`, `Execution`, `PublicCorrectness`, `SpecTransfer`)
the row enters. A stage without obligation needs a recorded reason (pragmas,
comments, `typeValidation`, `featureDetection`, `identifiers`, `imports`).

**Existing coverage.** Each row cites 1–4 declarations taken from the
manifest's `localEvidence`, the module map and the feature documents; the
checker verifies each is declared
in its file with the cited qualified name and computes its line. They are
partial evidence only. `--check` enforces where each stage's anchors may
live: an `evm` anchor must be a Bridge agreement with the external EVM
(`Bridge/SolidityBridge/ExternalEvm*`); a `theorem` anchor is a general
calculus, typing or Bridge theorem about source programs, never compiler or
semantics code, and never an instance of a roadmap contract (none exists); a
fixed-program corpus, example or test result is a `regression` anchor, shown
as `r` and counted for no stage. The `missing` lines name in-profile cases no stage covers, citing
the restriction IDs where they apply; `R` columns are derived from them.

**Combinations.** The 17 named combinations of the scope freeze (in-profile
parts beside confirmed exclusions) are matched by their ID sets. 22
in-profile combinations are new here, mostly the restrictions that bind two
constructs together (mixed core/memory programs, loops that push or pay,
aliases across shrinks, recursion with memory frames, hashed keys under the
per-run premise, …). The 122 ledger-symbol combinations are derived from the
upstream symbols as in the scope table.

**Dependencies.** Lemma-level dependencies record where one stage's proof
needs another's relation or premise; they are listed in the generated block.

## Findings

1. **No row has an end-to-end proof.** Of 175 rows, 117 have no existing
   backend anchor, 152 no EVM anchor and 136 no general theorem anchor; the
   16 EVM anchors are all Bridge word-operation or environment-opcode
   agreements with the external EVM. Every row's
   `missing` list is open work.
2. **Lemma-level dependencies** are listed under "Lemma-level dependencies"
   below. One crosses the compiler's construction order: transient state is
   shared through self-calls and callbacks, which are compiled later. The
   transient representation, reset and rollback come first, and the
   self-call/callback case is a deferred final check after those calls are
   compiled.
3. **Module hot spots.** The existing compiler modules are a shared
   foundation: `Evm.Stmt`, `Evm.Compile`, `Evm.Sim`, `Evm.Repr`,
   `Evm.StorageLemmas` and `Evm.Machine`, whose symbolic `Slot` must be
   replaced (R34) under every compiler proof. The resolution freezes the
   shared signatures: an abstract slot interface (`Evm.Machine`), the state
   relations (`Sim`, `StateRepr`, `Repr`, the allocator), and the
   statement-leaf and certificate signatures (`Stmt`, `Compile`, `Correct`,
   `Expr`, the memory statement modules), plus a unified core/memory entry
   on them. Later work extends those modules without changing the frozen
   signatures, the assembly layer is new rather than an edit of `Machine`,
   and composition lives in new modules rather than in `Frontend.Import`,
   `Evm.Compiler`, `Theorems`, `Lifetime` or `ContractWorld`. On the
   frontend side, the checked frontend must not depend on elaborator or
   adapter modules; the adapter route is `Admission`, `Source` and
   `SolcJson.Body`.
4. **Gaps covered by rows.** The settings surface → D04/D05;
   link-settings provenance → D16; static code constants → D06 (the
   `Artifact` table); external reference tooling → D03; canonical-rethrow
   syntax → its combination row; combinations through shared punctuation →
   the ledger-symbol rows. From the restriction audit: the stale payment
   disjunct → D18/R32 (an interim restatement of T1/T12/T13/T15 without it,
   a statement-only strengthening not yet proved, and the payment
   relation); `fault` conflating divergence and malformed code → D09;
   `recDepth = 1024` → D08; the missing `2^64` bound and `Panic(0x41)` → the
   allocation-capacity combination and R24; the source-only environment
   keys → confirmed exclusions; stale public documentation → the final
   audit. The compiler's **calldata representation** has a row; ABI
   decoding depends on it.
5. **Decision-driven rows** D01–D25 cover every row of both binding decision
   tables and every follow-up label. The named obligations are
   D11 (per-run hash premise and bound), D14 (`decode` export), D06
   (artifact table), D19/D20 (frame and transaction failure semantics),
   D10 (memory frames for recursion), D04 (the `EvalOrder` settings,
   restricted to solc's two pipelines)
   and D07 (fixed point). None is discharged.

## Ledger

<!-- BEGIN generated by scripts/roadmap-g03-ledger.py -->
175 feature rows (175 in-profile + 0 decision-driven), 41 named combinations (17 from the scope freeze, 24 in-profile), 98 ledger-symbol combinations, 25 decision-driven obligations, 685 existing-coverage anchors (648 on feature rows), 41 restrictions mapped.

Stages with no existing anchor (rows): source 62, admission 114, lowering 56, backend 117, evm 152, theorem 136.

### Feature stages

Columns: `contracts` lists the roadmap contracts the row enters; `cov` lists the stages with an existing anchor (s source, a admission, l lowering, b backend, e EVM, t theorem), then `r` for fixed-program regressions, which cover no stage; `R` the restrictions cited in the row's missing cases.

| ID | cat | cur | contracts | cov | R |
|---|---|---|---|---|---|
| `abiDecode` | abi | partial | Lowering, Compilation, Execution, PublicCorrectness | `··l···r` | R04, R20 |
| `abiEncode` | abi | partial | Lowering, Compilation, Execution, PublicCorrectness | `·al···r` | R04 |
| `abiEncodeCall` | abi | partial | Lowering, Compilation, Execution, PublicCorrectness | `··l···r` | R04 |
| `abiEncodePacked` | abi | partial | Lowering, Compilation, Execution, PublicCorrectness | `·al····` | R04 |
| `abiEncodeWithSelector` | abi | partial | Lowering, Compilation, Execution, PublicCorrectness | `·al····` | R04 |
| `abiEncodeWithSignature` | abi | partial | Lowering, Compilation, Execution, PublicCorrectness | `sal····` | R04 |
| `addmodBuiltin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·····r` | R10, R37 |
| `assertBuiltin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s··b··r` | R01, R29, R37 |
| `bytesConcat` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `··l····` | R10, R28, R31 |
| `ecrecoverBuiltin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·····r` | R10 |
| `erc7201Builtin` | builtins | present | Lowering, Compilation, Execution, PublicCorrectness | `s·l···r` | R10 |
| `keccakBuiltin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l····` | R10, R34, R35 |
| `mulmodBuiltin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·····r` | R10, R37 |
| `requireBuiltin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·lb··r` | R07, R37 |
| `revertBuiltin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l····` | R07, R37 |
| `ripemd160Builtin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l····` | R10, R13 |
| `sha256Builtin` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l····` | R10 |
| `stringConcat` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `··l····` | R28, R31 |
| `wrapUnwrap` | builtins | partial | Lowering, Compilation, Execution, PublicCorrectness | `··l···r` | R13 |
| `callbackSemantics` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s····t·` |  |
| `creationTry` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa·····` |  |
| `emptyDataValueCall` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·l··t·` | R06, R33 |
| `extensionCalls` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·al···r` |  |
| `externalLibraryCalls` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa·····` |  |
| `externalSelfCalls` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·l···r` | R07 |
| `externalTypedCalls` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·l··t·` | R07, R33 |
| `functionValues` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `··l····` |  |
| `internalCalls` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb·t·` | R09, R27 |
| `newContract` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa···t·` |  |
| `recursiveCalls` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s····t·` | R08, R27, R39 |
| `sendTransfer` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R06, R32, R33 |
| `valueOption` | calls | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sal····` | R06 |
| `constants` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` |  |
| `constructors` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l··tr` | R04 |
| `contracts` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` | R04, R05 |
| `enumDeclarations` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` | R13 |
| `errorDeclarations` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` | R07 |
| `eventDeclarations` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `·al···r` |  |
| `fallbackFunction` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `sal····` |  |
| `freeFunctions` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` | R08, R09 |
| `functions` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·lb··r` | R04, R08, R09 |
| `immutables` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l····` | R04 |
| `imports` | declarations | partial | Admission | `·al···r` |  |
| `inheritance` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` | R04 |
| `interfaces` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` | R07 |
| `libraries` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` | R04, R09 |
| `modifierPlaceholder` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` |  |
| `modifiers` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` | R01, R08, R09 |
| `operatorAliases` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` |  |
| `overrideDeclarations` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l····` |  |
| `publicGetters` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` | R07 |
| `receiveFunction` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` | R04, R06, R33 |
| `sourceUnits` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `·a····r` |  |
| `stateMutability` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s···e··` | R32 |
| `stateVariables` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s··b···` | R14, R17 |
| `structDeclarations` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·lb···` | R20, R28 |
| `usingFor` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` | R09 |
| `valueTypeDeclarations` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` |  |
| `visibility` | declarations | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l····` | R04 |
| `addressBalance` | environment | partial | Lowering, Compilation, Execution, PublicCorrectness | `s··be··` | R11 |
| `blockTimestamp` | environment | partial | Lowering, Compilation, Execution, PublicCorrectness | `sa··e··` |  |
| `msgSender` | environment | partial | Lowering, Compilation, Execution, PublicCorrectness | `sa·be··` | R27 |
| `msgValue` | environment | partial | Lowering, Compilation, Execution, PublicCorrectness | `s··be··` |  |
| `thisAddress` | environment | partial | Lowering, Compilation, Execution, PublicCorrectness | `sa··e··` | R27 |
| `arithmetic` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R05, R12, R13, R37 |
| `assignment` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb··r` | R17, R19, R20 |
| `bitwise` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··be··` | R12, R13 |
| `callOptions` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sal····` | R06, R33 |
| `comparisons` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··be··` | R13 |
| `compoundAssignment` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb···` | R18, R29 |
| `conditional` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb··r` | R28 |
| `deleteExpression` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b··r` | R21, R28, R29 |
| `explicitConversions` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·al····` | R13, R27 |
| `functionCalls` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb··r` | R04, R07, R08, R09 |
| `implicitConversions` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·l····` | R13 |
| `increments` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb···` | R18, R21, R29 |
| `indexAccess` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b··r` | R10, R13, R14 |
| `inlineArrays` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·al···r` | R28 |
| `memberAccess` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `salb···` | R11 |
| `metaTypeExpression` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·al···r` |  |
| `namedArguments` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·al···r` |  |
| `names` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `salb···` | R04 |
| `newMemory` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb···` | R22, R25, R28 |
| `parentheses` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `··l···r` |  |
| `rangeAccess` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `··l···r` | R04, R20 |
| `shifts` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s···e·r` | R12 |
| `shortCircuit` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa···tr` | R09, R10 |
| `structConstruction` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·alb···` | R28 |
| `tupleExpressions` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·al···r` | R09 |
| `unaryArithmetic` | expressions | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··be··` | R12, R13 |
| `addressLiterals` | lexical | partial | Admission, Lowering | `sa····r` | R13 |
| `booleanLiterals` | lexical | partial | Admission, Lowering | `··lbe·r` |  |
| `comments` | lexical | partial | Admission | `·a····r` |  |
| `etherUnits` | lexical | present | Admission, Lowering | `s·l···r` |  |
| `hexLiterals` | lexical | partial | Admission, Lowering | `s·l···r` | R10, R31 |
| `identifiers` | lexical | partial | Admission, Lowering | `·al···r` |  |
| `numericLiterals` | lexical | partial | Admission, Lowering | `··lbe··` | R13 |
| `pragmaAbicoder` | lexical | partial | Admission, Lowering, Execution, PublicCorrectness | `·a·····` | R04 |
| `pragmaOther` | lexical | partial | Admission | `·a·····` |  |
| `pragmaVersion` | lexical | partial | Admission | `·a·····` |  |
| `stringLiterals` | lexical | partial | Admission, Lowering | `s·l···r` | R10, R17 |
| `timeUnits` | lexical | partial | Admission, Lowering | `s·l···r` |  |
| `unicodeLiterals` | lexical | partial | Admission, Lowering | `·al···r` | R10, R17 |
| `creationCode` | metadata | partial | Admission, Lowering, Compilation, PublicCorrectness | `·al····` | R05 |
| `errorEventSelector` | metadata | present | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` | R10 |
| `functionAddress` | metadata | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` |  |
| `functionSelector` | metadata | partial | Admission, Lowering, Compilation, PublicCorrectness | `··l···r` |  |
| `interfaceId` | metadata | present | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` |  |
| `runtimeCode` | metadata | partial | Admission, Lowering, Compilation, PublicCorrectness | `·al····` | R05 |
| `typeBounds` | metadata | partial | Admission, Lowering, Compilation, PublicCorrectness | `s·l···r` |  |
| `typeName` | metadata | present | Admission, Lowering, Compilation, PublicCorrectness | `·al····` | R10, R17 |
| `abiEntryValidation` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `sal····` | R04 |
| `checkedArithmetic` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l··t·` | R12 |
| `constructorLifetime` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s····t·` | R04 |
| `defaultInitialization` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `sa·b···` | R16, R28 |
| `evaluationOrder` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `·al····` |  |
| `exactConstants` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `·al····` |  |
| `featureDetection` | semantics | partial | Admission, PublicCorrectness | `·a·····` |  |
| `nonpayableEntry` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `sa··e··` | R04 |
| `panicCodes` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s····t·` | R24, R25, R37 |
| `referenceCopyRules` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l··t·` | R19, R20 |
| `revertPayloads` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l··t·` | R07, R37 |
| `rollback` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s······` | R07, R41 |
| `staticCallRestriction` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l····` | R07 |
| `termination` | semantics | partial | Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R08, R38, R39 |
| `typeValidation` | semantics | partial | Admission | `·a·····` | R15, R16 |
| `uncheckedArithmetic` | semantics | partial | Lowering, Compilation, Execution, PublicCorrectness | `s·l··t·` | R12 |
| `worldAssumptions` | semantics | partial | Execution, PublicCorrectness, SpecTransfer | `s····t·` | R33 |
| `blocks` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa·b·t·` | R01, R02, R05 |
| `breakStatement` | statements | present | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `··l··t·` |  |
| `canonicalRethrow` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·l····` | R07, R31, R37 |
| `catchClauses` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s····t·` | R07 |
| `continueStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `··l··t·` |  |
| `doWhileStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sal··t·` | R21, R22, R38 |
| `emitStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `··l···r` |  |
| `expressionStatements` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·alb···` | R09, R29 |
| `forStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `··lb·t·` | R21, R22 |
| `ifStatement` | statements | present | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb·t·` | R23, R36 |
| `returnStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb···` | R09, R41 |
| `revertStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·l··tr` | R07, R37 |
| `tryStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb·t·` | R07 |
| `uncheckedBlock` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `·alb··r` | R12 |
| `variableDeclarations` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb·t·` | R16, R28 |
| `whileStatement` | statements | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s·lb·t·` | R21, R22, R38 |
| `arrayLength` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa·b···` | R24 |
| `arrayPop` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R21, R36 |
| `arrayPush` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R18, R21 |
| `arrayPushReference` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s····t·` | R18 |
| `danglingReferences` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R36 |
| `deleteMappingTails` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s····t·` | R21 |
| `logicalStorageBase` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa·····` | R34 |
| `memoryAliasing` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R04, R20, R30 |
| `storageAliasing` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b···` | R09, R36 |
| `storageCopy` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `s··b·t·` | R17, R19 |
| `transientState` | storage | partial | Lowering, Compilation, Execution, PublicCorrectness, SpecTransfer | `sa·····` |  |
| `addressTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `s·l·e··` | R27 |
| `boolType` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `s··be··` | R34 |
| `calldataLocation` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `··l····` | R20 |
| `dynamicArrays` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `s··b···` | R22, R24, R28 |
| `dynamicBytesType` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `s·l····` | R17, R31 |
| `enumTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `·al····` |  |
| `externalFunctionTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `sal··t·` | R07 |
| `fixedArrays` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `sa·b···` | R19, R28 |
| `fixedBytesTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `·al····` | R13 |
| `fixedPoint` | types | missing | Admission, Lowering, Compilation, Execution, PublicCorrectness | `·······` |  |
| `integerTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `·al·et·` | R12, R13 |
| `internalFunctionTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `·al····` |  |
| `mappings` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `sa·b···` | R14, R34 |
| `memoryLocation` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `s··b···` | R01, R02, R25, R31 |
| `recursiveTypes` | types | missing | Admission, Lowering, Compilation, Execution, PublicCorrectness | `s······` |  |
| `storageLocation` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `s··b·t·` | R09, R34 |
| `stringType` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `·al····` | R10, R14, R17 |
| `structTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `salb···` | R19, R20, R28 |
| `tupleTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `salb···` | R09 |
| `valueTypes` | types | partial | Admission, Lowering, Compilation, Execution, PublicCorrectness | `·al····` |  |

Stages with no obligation, by recorded reason: `identifiers` evm: names are resolved before code generation; `comments` lowering: no behaviour beyond token separation; `comments` backend: erased before lowering; `comments` evm: erased before lowering; `pragmaVersion` lowering: acceptance and provenance only; `pragmaVersion` backend: acceptance only; `pragmaVersion` evm: acceptance only; `pragmaOther` lowering: acceptance and provenance only; `pragmaOther` backend: acceptance only; `pragmaOther` evm: acceptance only; `imports` evm: resolved before code generation; linking happens in deployment and the EVM bridge; `typeValidation` lowering: static checking, carried by type checking and admission; `typeValidation` backend: static checking only; `typeValidation` evm: static checking only; `featureDetection` lowering: admission classification only; `featureDetection` backend: admission classification only; `featureDetection` evm: admission classification only.

### Feature detail

#### abi

- **`abiDecode`** (model/partial)
  - lowering: `Solidity.abiDecodeWith` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1503`) — decode lowering
  - lowering: `Solidity.abiBounds` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1328`) — offset/length checks before traversal
  - lowering: `Solidity.abiReadGen` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1352`) — recursive reader, noncanonical offsets accepted
  - regression: `Solidity.Examples.Tactics.AbiFeatures.byte_roundtrip` (Solidity.Examples.Tactics.AbiFeatures, `Solidity/Examples/Tactics/AbiFeatures.lean:290`) — encode/decode roundtrip
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: A top-level enum decodes at its member count; nested enums too, the import's through solcEnumBelow positions at their carriers; a struct's enum member in hand-written sol{} is a plain uint. Lazy/noncanonical aggregate entry decoding is pending.
  - missing: No backend/EVM stage. Calldata/ABI entry is outside the compiler theorems (R04, R20).

- **`abiEncode`** (model/partial)
  - admission: `Solidity.Frontend.Admission.magicMember` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:27`) — abi.encode tagged
  - lowering: `Solidity.abiWriteGen` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1206`) — head/tail offset writer
  - lowering: `Solidity.abiEncodeNested?` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1284`) — recursive shape encoding
  - regression: `Solidity.Examples.Tactics.AbiFeatures.byte_roundtrip` (Solidity.Examples.Tactics.AbiFeatures, `Solidity/Examples/Tactics/AbiFeatures.lean:290`) — decode(encode(x)) == x for uint8
  - no existing anchor: source, backend, evm, theorem
  - missing: ABI is absent from the compiler theorems (R04), with no backend/EVM stage.
  - missing: Internal function markers are refused. Struct enum members lose nominal identity, so recursive coverage is partial.

- **`abiEncodeCall`** (model/partial)
  - lowering: `Solidity.Frontend.abiCallComponents?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1501`) — target/tuple components checked vs declaration
  - lowering: `Solidity.encodeCallTypes?` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1151`) — exact parameter typing
  - lowering: `Solidity.encodeCallArg` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1469`) — contextual argument conversions
  - regression: `Solidity.Examples.Tactics.AbiHexCall.exact_hex_valid` (Solidity.Examples.Tactics.AbiHexCall, `Solidity/Examples/Tactics/AbiHexCall.lean:108`) — exact-width hex encodeCall assertion
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Implicit fixed-byte narrowing is refused.
  - missing: No backend/EVM stage (R04).

- **`abiEncodePacked`** (model/partial)
  - admission: `Solidity.Frontend.Admission.magicMember` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:27`) — abi.encodePacked tagged
  - lowering: `Solidity.AbiKind.packedWidth` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:816`) — packed widths per kind
  - lowering: `Solidity.abiEncodeWith` (Solidity.Syntax.Elab.Arms, `Solidity/Syntax/Elab/Arms.lean:676`) — packed assembly, struct refused
  - no existing anchor: source, backend, evm, theorem
  - missing: Packed arrays and hex-literal aggregates have only partial contextual coercions.
  - missing: No backend/EVM stage (R04). Packed collisions are only kept, never proved.

- **`abiEncodeWithSelector`** (model/partial)
  - admission: `Solidity.Frontend.Admission.magicMember` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:27`) — encodeWithSelector tagged
  - lowering: `Solidity.encodeSelector?` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1611`) — selector-prefix lowering
  - lowering: `Solidity.fnSelector?` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1108`) — function selector computation
  - no existing anchor: source, backend, evm, theorem
  - missing: Selector-prefix lowering supports restricted argument shapes only. Full recursive ABI is unestablished.
  - missing: No backend/EVM stage (R04).

- **`abiEncodeWithSignature`** (model/partial)
  - admission: `Solidity.Frontend.Admission.magicMember` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:27`) — encodeWithSignature tagged
  - source: `Solidity.Keccak.selector` (Solidity.Keccak, `Solidity/Keccak.lean:109`) — bytes4(keccak256(sig))
  - lowering: `Solidity.encodeSelector?` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1611`) — selector-prefix lowering
  - no existing anchor: backend, evm, theorem
  - missing: Only literal signatures are hashed once at elaboration. Argument shapes are restricted.
  - missing: No backend/EVM stage (R04). The hash is computed concretely with no injectivity claim (correct).

#### builtins

- **`addmodBuiltin`** (model/partial)
  - source: `Solidity.ModOp.evalT` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:130`) — wide intermediate, zero-modulus failure
  - source: `Solidity.Bridge.Arith.modular_exact` (SolidityBridge.Arith.Modular, `Bridge/SolidityBridge/Arith/Modular.lean:6`) — modular op exactness
  - source: `Solidity.Bridge.Arith.addmod_zmod` (SolidityBridge.Arith.Modular, `Bridge/SolidityBridge/Arith/Modular.lean:21`) — addmod equals ZMod sum
  - regression: `Solidity.Corpus.TestSuite.addmodMulmod` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2390`) — addmod/mulmod corpus
  - no existing anchor: admission, lowering, backend, evm, theorem
  - missing: The compiler refuses modular values (R10: valIn rejects modular).
  - missing: The Panic(0x12) code is erased at the machine (R37). Constant-zero-modulus rejection depends on solc admission only.

- **`assertBuiltin`** (model/partial)
  - source: `Solidity.TRun.assert` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:837`) — false raises panic
  - backend: `Solidity.Evm.assert_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:332`) — assert simulation
  - source: `Solidity.Bridge.Arith.uintGuard_assert` (SolidityBridge.Arith.NarrowChecked, `Bridge/SolidityBridge/Arith/NarrowChecked.lean:66`) — guard via assert
  - regression: `Solidity.Corpus.TestSuite.testSimpleAssert` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:1405`) — assert corpus case
  - no existing anchor: admission, lowering, evm, theorem
  - missing: Revert data is erased: a failed assert (Panic 0x01) matches a plain machine revert (R37).
  - missing: assert is a core-only construct, refused in memory programs (R29, R01).

- **`bytesConcat`** (model/partial)
  - lowering: `Solidity.Frontend.call` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1855`) — bytes.concat rendered
  - lowering: `Solidity.abiEncode` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:202`) — concat as packed byte write
  - lowering: `Solidity.abiEncodeWith` (Solidity.Syntax.Elab.Arms, `Solidity/Syntax/Elab/Arms.lean:676`) — argument-order byte assembly
  - lowering: `Solidity.bytesPure` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1663`) — bytesN argument kinds
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: No distinct admission tag (memberAccess only).
  - missing: No backend: dynamic bytes memory objects are outside both compilers (R10 readMem, R28, word memory R31).

- **`ecrecoverBuiltin`** (abstract/partial)
  - source: `Solidity.Secp256k1.recover` (Solidity.Secp256k1, `Solidity/Secp256k1.lean:127`) — bounded recovery, zero on failure
  - source: `Solidity.ecrecoverBytes` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:514`) — ecrecover interpretation over bytes
  - regression: `Solidity.Examples.Tactics.Recovery.recover_address` (Solidity.Examples.Tactics.Recovery, `Solidity/Examples/Tactics/Recovery.lean:16`) — concrete recovery vector
  - no existing anchor: admission, lowering, backend, evm, theorem
  - missing: General group-law and precompile-equivalence proofs are open. Proofs are concrete vectors only.
  - missing: The compiler refuses hash values (R10), so there is no backend/EVM stage. Signer authorization needs separate premises.

- **`erc7201Builtin`** (model/present)
  - source: `Solidity.ERC7201.root` (Solidity.ERC7201, `Solidity/ERC7201.lean:24`) — namespace formula
  - source: `Solidity.ERC7201.root_aligned` (Solidity.ERC7201, `Solidity/ERC7201.lean:31`) — low byte cleared for all ids
  - lowering: `Solidity.hoistERC7201With` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1668`) — runtime/literal erc7201 lowering
  - regression: `Solidity.Examples.Tactics.AbiFeaturesImport.namespace_property` (Solidity.Examples.Tactics.AbiFeaturesImport, `Solidity/Examples/Tactics/AbiFeaturesImport.lean:59`) — imported namespace property
  - no existing anchor: admission, backend, evm, theorem
  - missing: No backend/EVM stage: hash values are refused by the compiler (R10).
  - missing: The namespace integer is not linked to physical storage layout, which is intentionally out.

- **`keccakBuiltin`** (abstract/partial)
  - source: `Solidity.Keccak.keccak256` (Solidity.Keccak, `Solidity/Keccak.lean:96`) — executable Keccak-256
  - source: `Solidity.keccakBytes` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:473`) — hash over memory bytes
  - lowering: `Solidity.hoistHashWith` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1645`) — hash call hoisting
  - source: `Solidity.Heap.hash` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:530`) — heap hash interpretation
  - no existing anchor: admission, backend, evm, theorem
  - missing: The compiler refuses hash values (R10). KECCAK256 takes stack inputs, not memory (R35).
  - missing: Symbolic storage slots build in global keccak injectivity (R34), which the roadmap forbids.

- **`mulmodBuiltin`** (model/partial)
  - source: `Solidity.ModOp.wide` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:124`) — arbitrary-precision intermediate
  - source: `Solidity.Bridge.Arith.mulmod_zmod` (SolidityBridge.Arith.Modular, `Bridge/SolidityBridge/Arith/Modular.lean:32`) — mulmod equals ZMod product
  - regression: `Solidity.Corpus.TestSuite.addmodMulmod` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2390`) — addmod/mulmod corpus
  - no existing anchor: admission, lowering, backend, evm, theorem
  - missing: The compiler refuses modular values (R10). There is no backend or MULMOD opcode bridge.
  - missing: The Panic(0x12) distinction is erased (R37).

- **`requireBuiltin`** (model/partial)
  - source: `Solidity.TRun.require` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:833`) — failure reverts with rollback
  - lowering: `Solidity.RawStmt.requireWith` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:254`) — require with reason lowering
  - backend: `Solidity.Evm.Memory.requireValue_correct` (Solidity.Evm.MemoryStatements, `Solidity/Evm/MemoryStatements.lean:57`) — memory-path require correct
  - regression: `Solidity.Corpus.TestSuite.requireFalseLiteral` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:170`) — failing require reverts
  - no existing anchor: admission, evm, theorem
  - missing: The compiler erases Error(string)/custom-error encodings (R37). require with a custom error uses revertData, which is out (R07).
  - missing: No backend theorem that reason arguments are evaluated when the condition succeeds.

- **`revertBuiltin`** (model/partial)
  - source: `Solidity.RevPart` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:385`) — computed revert data parts
  - source: `Solidity.TRun.revertData` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:982`) — revert data semantics
  - lowering: `Solidity.revertErrParts` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1000`) — custom error encoding lowering
  - source: `Solidity.Semantics.errorSelector` (Solidity.RevertBytes, `Solidity/RevertBytes.lean:24`) — Error(string) selector
  - no existing anchor: admission, backend, evm, theorem
  - missing: revertData/catchData are outside the compiler (R07). Machine revert carries no bytes (R37).
  - missing: Custom errors whose identities share a name need a nominal signature adapter and are refused.

- **`ripemd160Builtin`** (abstract/partial)
  - source: `Solidity.Hashes.ripemd160` (Solidity.Hashes, `Solidity/Hashes.lean:178`) — executable RIPEMD-160
  - source: `Solidity.ripemd160Bytes` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:495`) — 20-byte result over memory
  - lowering: `Solidity.hoistHashWith` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1645`) — hash call hoisting
  - no existing anchor: admission, backend, evm, theorem
  - missing: The compiler refuses hash values (R10). There is no precompile bridge.
  - missing: The bytes20 result is right-aligned, unlike solc (R13).

- **`sha256Builtin`** (abstract/partial)
  - source: `Solidity.Hashes.sha256` (Solidity.Hashes, `Solidity/Hashes.lean:97`) — executable SHA-256
  - source: `Solidity.sha256Bytes` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:490`) — SHA-256 over memory bytes
  - lowering: `Solidity.hoistHashWith` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1645`) — hash call hoisting
  - no existing anchor: admission, backend, evm, theorem
  - missing: The compiler refuses hash values (R10). There is no precompile bridge or EVM stage.
  - missing: Proofs are concrete reductions only, with no precompile-equivalence theorem.

- **`stringConcat`** (model/partial)
  - lowering: `Solidity.Frontend.call` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1855`) — string.concat rendered
  - lowering: `Solidity.stringReason?` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1003`) — string-only argument check
  - lowering: `Solidity.abiEncode` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:202`) — fresh concatenated bytes
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: No distinct admission tag. Function-value arguments are refused.
  - missing: No backend/EVM coverage for dynamic string memory (R28, R31).

- **`wrapUnwrap`** (model/partial)
  - lowering: `Solidity.Frontend.call` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1855`) — wrap/unwrap rendered as underlying cast
  - lowering: `Solidity.Frontend.valueTypeExpr` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:775`) — UDVT expression typing
  - lowering: `Solidity.valueRows?` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:554`) — UDVT range rows
  - regression: `Solidity.Corpus.TestSuite.valueTypeWrapUnwrap` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2380`) — wrap/unwrap corpus case
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Admission gives no distinct tag (memberAccess only). Multi-argument wrap/unwrap is refused.
  - missing: UDVTs are erased to uint before the compiler (R13), with no nominal-check theorem. Nominal UDVT slices are refused.

#### calls

- **`callbackSemantics`** (abstract/partial)
  - source: `Solidity.Stmt.callsBack` (Solidity.Semantics.Callback, `Solidity/Semantics/Callback.lean:248`) — statements that may call back
  - source: `Solidity.ExecS` (Solidity.Semantics.Callback, `Solidity/Semantics/Callback.lean:493`) — callback execution relation with invariant
  - theorem: `Solidity.Main.callback_soundness` (Solidity.Theorems, `Solidity/Theorems.lean:226`) — callback-modality calculus soundness
  - theorem: `Solidity.Bridge.Adversary.exec_iff_trace` (SolidityBridge.Adversary, `Bridge/SolidityBridge/Adversary.lean:99`) — adversary LTS matches transfer reading
  - no existing anchor: admission, lowering, backend, evm
  - missing: Adversary boundary covers transfer only, not try, send or whole EVM accounts
  - missing: Callback catches and ownership-aware memory frames remain (calls-exceptions Left)
  - missing: Callee preserving the invariant is assumed, not proved

- **`creationTry`** (abstract/partial)
  - source: `Solidity.ContractWorld.World.tryCreate` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:357`) — creation-frame catch boundary
  - source: `Solidity.ContractWorld.World.tryCreate_argument_failure` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:371`) — argument failures outside catch
  - source: `Solidity.ContractWorld.Operation.tryCreate_caught` (Solidity.Semantics.ContractWorldCertificates, `Solidity/Semantics/ContractWorldCertificates.lean:149`) — caught creation certificate
  - admission: `Solidity.Frontend.elabSolcWorldFactory` (Solidity.Frontend.WorldImport, `Solidity/Frontend/WorldImport.lean:245`) — constant-result try-new fragment
  - no existing anchor: lowering, backend, evm, theorem
  - missing: Only bare catch with constant Boolean results; general typed catches and handler code unsupported
  - missing: Divergence/exhaustion not caught; no compiler/EVM stage

- **`emptyDataValueCall`** (abstract/partial)
  - lowering: `Solidity.Frontend.valueCall?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2113`) — matches only (bool ok,)=r.call{value:v}("")
  - lowering: `Solidity.elabValueCall` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:719`) — send full-gas / self receive try
  - source: `Solidity.TRun.send` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:757`) — bool result, ledger effect
  - theorem: `Solidity.sendStep_sound` (Solidity.Calculus.SoundControl, `Solidity/Calculus/SoundControl.lean:91`) — covers full-gas send
  - no existing anchor: admission, backend, evm
  - missing: Backend refuses send (R06); no EVM bridge
  - missing: Callbacks only via the ExecS callback modality, not real recipient execution (R33)

- **`extensionCalls`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — UsingForDirective tagged usingFor
  - lowering: `Solidity.Frontend.call` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1855`) — attached free function: receiver as first arg
  - regression: `Solidity.Corpus.TestSuite.libraryCallAndUsingFor` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2375`) — corpus regression
  - no existing anchor: source, backend, evm, theorem
  - missing: Receiver-bound-once is not proved; only internal/free attached functions lowered
  - missing: External-library extension calls need the ContractWorld library abstraction (not integrated)

- **`externalLibraryCalls`** (abstract/partial)
  - admission: `Solidity.Frontend.WorldLinked.read` (Solidity.Frontend.WorldImport, `Solidity/Frontend/WorldImport.lean:310`) — solc_world_library fragment reader
  - source: `Solidity.ContractWorld.World.libraryCall` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:334`) — linked run over caller storage
  - source: `Solidity.ContractWorld.Operation.libraryCall_certificate` (Solidity.Semantics.ContractWorldCertificates, `Solidity/Semantics/ContractWorldCertificates.lean:96`) — library-call operation certificate
  - no existing anchor: lowering, backend, evm, theorem
  - missing: Only one storage root with a literal field assignment; general args and aggregate returns unsupported
  - missing: Pure/view library calls and nested external execution refused; no backend/EVM

- **`externalSelfCalls`** (model/partial)
  - lowering: `Solidity.trySelfBody` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:659`) — self callee inlined in own frame
  - lowering: `Solidity.selfReturnAbiCompatible` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1731`) — self-return ABI kind check
  - source: `Solidity.TRun.tryCall` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:911`) — self flag: sender=this, value 0
  - regression: `Solidity.Examples.Tactics.TryCatch.selfCall_noCallback` (Solidity.Examples.Tactics.TryCatch, `Solidity/Examples/Tactics/TryCatch.lean:289`) — self-call example proof
  - no existing anchor: admission, backend, evm, theorem
  - missing: Self-call frames fix msg.value to 0; value-carrying self-calls not modelled
  - missing: Only callees declared before the caller; no backend/EVM support (R07)

- **`externalTypedCalls`** (abstract/partial)
  - lowering: `Solidity.extCallStmt` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1742`) — bare call as try that reverts on failure
  - source: `Solidity.ExtCall` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:305`) — addr, fn, args; no value field
  - source: `Solidity.TRun.tryCall` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:911`) — oracle-table outcomes
  - theorem: `Solidity.Stmt.sound_tryCall` (Solidity.Calculus.SoundCalls, `Solidity/Calculus/SoundCalls.lean:1373`) — sound for every table outcome
  - no existing anchor: admission, backend, evm
  - missing: Admission tags all FunctionCalls as internalCalls; no external-call classification
  - missing: Arbitrary callee code not run; no compiler/EVM support (R07, R33)
  - missing: External aggregate return decoding and static-call world semantics remain

- **`functionValues`** (model/partial)
  - lowering: `Solidity.fnTag` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:114`) — tag encoding of internal function values
  - lowering: `Solidity.fnDispatch` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:355`) — dispatch; unset value gives Panic(0x51)
  - lowering: `Solidity.extDispatch` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:456`) — external function value: address/selector dispatch
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: No source-level function type; identity rules rest on the tag encoding with no theorem
  - missing: Reference-valued function types and functions declared after the caller refused
  - missing: No backend or EVM support

- **`internalCalls`** (model/partial)
  - lowering: `Solidity.elabCall` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:539`) — resolved internal call to Stmt.call
  - source: `Solidity.TRun.call` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:844`) — fresh frame; returns via CallRet
  - backend: `Solidity.Evm.callVal_sim` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:517`) — inlined value-arg call simulation
  - theorem: `Solidity.Premise.sound_callVal` (Solidity.Calculus.SoundCalls, `Solidity/Calculus/SoundCalls.lean:448`) — internal call rule sound
  - no existing anchor: admission, evm
  - missing: Calls inlined; only value args and none/val returns (R09); callReceiver refused
  - missing: No runtime call frames or stack-limit behaviour on Machine (R27)

- **`newContract`** (abstract/partial)
  - admission: `Solidity.Frontend.WorldCreation.read` (Solidity.Frontend.WorldImport, `Solidity/Frontend/WorldImport.lean:155`) — solc_world_factory fragment reader
  - source: `Solidity.ContractWorld.World.create` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:203`) — alloc, ctor run, payment, install
  - source: `Solidity.ContractWorld.World.create_ok` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:293`) — successful creation characterised
  - theorem: `Solidity.ContractWorld.World.create_post_of_spec` (Solidity.Calculus.ContractWorld, `Solidity/Calculus/ContractWorld.lean:34`) — Spec proof to creation postcondition
  - no existing anchor: lowering, backend, evm
  - missing: General source new C with dynamic args, ABI/memory transfer and callbacks not integrated into Stmt
  - missing: Creator chooses address; CREATE nonce / CREATE2 not modelled
  - missing: No backend/EVM stage

- **`recursiveCalls`** (model/partial)
  - source: `Solidity.recUnroll` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:531`) — unrolled to recDepth; bottom exhausted
  - source: `Solidity.Stmt.run_callRec` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:1357`) — callRec runs as call
  - theorem: `Solidity.RecContract.unroll` (Solidity.Calculus.Recursion, `Solidity/Calculus/Recursion.lean:172`) — recursive contract by unrolling
  - theorem: `Solidity.sound_recursiveCallUnfold` (Solidity.Calculus.SoundControl, `Solidity/Calculus/SoundControl.lean:462`) — unfold rule sound
  - no existing anchor: admission, lowering, backend, evm
  - missing: Compiler refuses callRec (R08); exhausted never appears in compiler theorems (R39)
  - missing: Fixed 1024 fuel is not unbounded recursion and not gas exhaustion (R08/R27)
  - missing: Imports refuse recursive inlined composite calls (Frontend.reach)

- **`sendTransfer`** (abstract/partial)
  - source: `Solidity.TRun.transfer` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:751`) — transfer reverts on refusal
  - theorem: `Solidity.sendStep_sound` (Solidity.Calculus.SoundControl, `Solidity/Calculus/SoundControl.lean:91`) — send rule: both outcomes
  - backend: `Solidity.Evm.transfer_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:892`) — transfer compiled; refusal asymmetry
  - theorem: `Solidity.Bridge.Adversary.call_step_sound` (SolidityBridge.Adversary, `Bridge/SolidityBridge/Adversary.lean:199`) — adversarial callee at transfer
  - no existing anchor: admission, lowering, evm
  - missing: send not compiled (R06); payment asymmetry disjunct (R32)
  - missing: Recipient code not run; oracle acceptance only (R33)
  - missing: Bare r.send(a); not read

- **`valueOption`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — FunctionCallOptions value tagged valueOption
  - lowering: `Solidity.elabValueCall` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:719`) — call{value:v}("") to send/self receive try
  - source: `Solidity.State.canPay` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:164`) — funding + oracle acceptance
  - source: `Solidity.State.pay` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:172`) — ledger update on success
  - no existing anchor: backend, evm, theorem
  - missing: ExtCall has no value field, so typed a.f{value:v}() is unsupported
  - missing: Backend refuses send/value calls (R06)
  - missing: Self-call frames fix value to 0

#### declarations

- **`constants`** (model/partial)
  - lowering: `Solidity.Frontend.constVal` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:985`) — evaluates constant initializers
  - lowering: `Solidity.RawExpr.foldConst` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:474`) — folds constants in sol{}
  - regression: `Solidity.Corpus.TestSuite.constantInlined` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2355`) — constant inlined by identity
  - regression: `Solidity.Corpus.TestSuite.contractQualifiedConstantAndEnum` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2360`) — qualified constant resolved
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Unsupported constant forms (non-foldable, bytes/string) give diagnostics
  - missing: No theorem that folding preserves contextual width

- **`constructors`** (model/partial)
  - lowering: `Solidity.elabCtor` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:766`) — runs initializers then constructor body
  - lowering: `Solidity.Frontend.renderInitializers` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:869`) — state initializers in declaration order
  - theorem: `Solidity.Problem.deploy_of_valid` (Solidity.Calculus.Deploy, `Solidity/Calculus/Deploy.lean:60`) — deployment obligation soundness
  - regression: `Solidity.Examples.Tactics.ContractWorld.failed_constructor_payment_rollback` (Solidity.Examples.Tactics.ContractWorld, `Solidity/Examples/Tactics/ContractWorld.lean:157`) — failed constructor rolls back payment
  - no existing anchor: source, admission, backend, evm
  - missing: No compiled deployment or creation code: compiler theorems exclude constructors (R04)
  - missing: Unsupported initializers leave a refused constructor row
  - missing: Pipeline-specific init ordering is an integration dependency

- **`contracts`** (model/partial)
  - lowering: `Solidity.Frontend.readContract` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:946`) — solc ContractDefinition into intrinsic Contract
  - source: `Solidity.Contract` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:404`) — intrinsic contract: roots, funs, ctor, inits, errors
  - source: `Solidity.State.deploy` (Solidity.Semantics.Deploy, `Solidity/Semantics/Deploy.lean:20`) — deployment state
  - regression: `Solidity.Examples.Tactics.Contracts.callAddOne` (Solidity.Examples.Tactics.Contracts, `Solidity/Examples/Tactics/Contracts.lean:52`) — contract function call obligation
  - no existing anchor: admission, backend, evm, theorem
  - missing: Backend theorems cover Prog only: no contract, dispatch, ABI or transaction (R04)
  - missing: No bytecode-level claim (R05)
  - missing: Abstract vs deployable is checked only at import; abstract .interfaceId refused

- **`enumDeclarations`** (model/partial)
  - source: `Solidity.enumRows` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:548`) — enum ordinal rows
  - lowering: `Solidity.enumLit?` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:50`) — enum member to uint ordinal
  - regression: `IRLocal_checked` (tests.upstream.EnumBounds, `tests/upstream/EnumBounds.lean:30`) — enum conversion bounds checked (viaIR)
  - regression: `Solidity.Examples.Tactics.CallExceptions.exact_enum` (Solidity.Examples.Tactics.CallExceptions, `Solidity/Examples/Tactics/CallExceptions.lean:102`) — exact enum range result
  - no existing anchor: admission, backend, evm, theorem
  - missing: Enums erased to uint (R13); nominal enums Left
  - missing: Composite ABI inputs with enums refused until recursive cardinality checks
  - missing: Enum conversions need identity-safe enum model names

- **`errorDeclarations`** (model/partial)
  - lowering: `Solidity.Frontend.selectErrorDeclarations` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:918`) — selects errors by declaration ID
  - lowering: `Solidity.revertErrParts` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1000`) — encodes custom error revert data
  - regression: `Solidity.Examples.Tactics.SourceUnitsImport.qualified_errors` (Solidity.Examples.Tactics.SourceUnitsImport, `Solidity/Examples/Tactics/SourceUnitsImport.lean:105`) — qualified error signatures kept
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: revert with data out of backend (R07 revertData)
  - missing: Conflicting/nominal errors sharing a short name refused
  - missing: Error ABI with enums gated (errorAbiHasEnum)

- **`eventDeclarations`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — EventDefinition/EmitStatement classified
  - lowering: `Solidity.Frontend.stmt1` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2292`) — emit checked against resolved event
  - regression: `Solidity.Examples.Tactics.CallExceptions.event_argument_panics` (Solidity.Examples.Tactics.CallExceptions, `Solidity/Examples/Tactics/CallExceptions.lean:49`) — event argument evaluation can panic
  - no existing anchor: source, backend, evm, theorem
  - missing: Logs dropped: no log observation (by design)
  - missing: Indexed/anonymous metadata not kept in the intrinsic model

- **`fallbackFunction`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — fallback kind maps to fallbackFunction
  - source: `Solidity.SourceCallable` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:301`) — fallback callable role
  - lowering: `Solidity.Frontend.tagOf` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:135`) — fallback has no transaction obligation
  - no existing anchor: backend, evm, theorem
  - missing: Byte-oriented fallback(bytes) needs raw calldata/returndata (excluded)
  - missing: Inherited fallback dispatch refused; no world registration
  - missing: No theorem on fallback execution

- **`freeFunctions`** (model/partial)
  - source: `Solidity.SourceLocalVisibility` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:281`) — freeFn visibility without receiver
  - lowering: `Solidity.Frontend.call` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1855`) — resolves free/imported functions by ID
  - regression: `Solidity.Corpus.TestSuite.fileLevelConstantEnumAndFunction` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2365`) — file-level function call proved
  - no existing anchor: admission, backend, evm, theorem
  - missing: Same inline-call backend limits as functions (R08/R09)
  - missing: Namespace-qualified calls need module-alias adapters (sourceUnits gaps)

- **`functions`** (model/partial)
  - source: `Solidity.FunDecl` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:345`) — params, named returns, modifiers, payable
  - lowering: `Solidity.Frontend.SolcFun.member` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:753`) — solc function into model member
  - backend: `Solidity.Evm.call_family` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:857`) — inlined internal calls compile correctly
  - regression: `Solidity.Corpus.TestSuite.overloadedInternalCall` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2275`) — overload resolution by solc identity
  - no existing anchor: admission, evm, theorem
  - missing: Backend: value arguments only, return shapes none/val only (R09)
  - missing: Recursive calls out (callRec, R08); source unrolled to depth 1024
  - missing: No external entry/ABI dispatch in compiler theorems (R04)

- **`immutables`** (model/partial)
  - lowering: `Solidity.Frontend.renderInitializers` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:869`) — folds literal immutables, others keep root
  - lowering: `Solidity.Frontend.readContract` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:946`) — refuses unwritten or early-read immutables
  - source: `Solidity.Contract.deployT` (Solidity.Semantics.Deploy, `Solidity/Semantics/Deploy.lean:28`) — deployment writes roots
  - no existing anchor: admission, backend, evm, theorem
  - missing: A logical root does not forbid later writes; no write-once theorem
  - missing: Initializer reaching an uninitialised immutable refused
  - missing: No runtime-code embedding: no deployment backend (R04)

- **`imports`** (model/partial)
  - admission: `Solidity.Frontend.Source.checkTree` (Solidity.Frontend.SourceUnits, `Solidity/Frontend/SourceUnits.lean:31`) — validates resolved import path/source-ID pairs
  - lowering: `Solidity.Frontend.errorAliasScope?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1294`) — resolves import alias scope for errors
  - lowering: `Solidity.Frontend.errorNamespace` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1279`) — module/contract namespace of a declaration
  - regression: `Solidity.Examples.Tactics.SourceUnitsImport.aliased_errors` (Solidity.Examples.Tactics.SourceUnitsImport, `Solidity/Examples/Tactics/SourceUnitsImport.lean:124`) — aliased imported errors keep signature
  - no existing anchor: source, backend, theorem
  - missing: Remapping and resolution are delegated to solc; no Lean model
  - missing: Module-valued expressions outside the checked discard shape refused
  - missing: Conflicting short-named custom errors across imports refused

- **`inheritance`** (model/partial)
  - lowering: `Solidity.Frontend.mergeC3` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:738`) — C3 merge for linearization
  - lowering: `Solidity.Frontend.contractLineage` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:767`) — uses solc linearizedBaseContracts
  - regression: `Solidity.Examples.Tactics.Inheritance.diamond_initialization` (Solidity.Examples.Tactics.Inheritance, `Solidity/Examples/Tactics/Inheritance.lean:21`) — diamond base init order
  - regression: `Solidity.Examples.Tactics.Inheritance.base_constructors` (Solidity.Examples.Tactics.Inheritance, `Solidity/Examples/Tactics/Inheritance.lean:49`) — base constructors run once
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Inherited receive/fallback/modifier payment dispatch refused
  - missing: Mixed-ABI-coder legacy units with inheritance refused
  - missing: Virtual dispatch resolved statically at import; no backend dispatch (R04)

- **`interfaces`** (model/partial)
  - lowering: `Solidity.Frontend.declarationMetadata` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1089`) — interface metadata (own external selectors)
  - regression: `Solidity.Examples.Tactics.DeclarationMetadata.ownInterface` (Solidity.Examples.Tactics.DeclarationMetadata, `Solidity/Examples/Tactics/DeclarationMetadata.lean:23`) — interfaceId excludes inherited members
  - regression: `Solidity.Examples.Tactics.PublicGetters.interfaceOverride` (Solidity.Examples.Tactics.PublicGetters, `Solidity/Examples/Tactics/PublicGetters.lean:28`) — getter overriding interface function
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: External calls through interfaces are outside the backend fragment (R07 tryCall)
  - missing: No theorem that interface members have no bodies or that inherited members are kept

- **`libraries`** (model/partial)
  - lowering: `Solidity.Frontend.elabSolcWorldLibrary` (Solidity.Frontend.WorldImport, `Solidity/Frontend/WorldImport.lean:405`) — imports linked library into contract world
  - source: `Solidity.ContractWorld.World.libraryCall` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:334`) — linked library call with caller storage
  - source: `Solidity.ContractWorld.Operation.libraryCall_certificate` (Solidity.Semantics.ContractWorldCertificates, `Solidity/Semantics/ContractWorldCertificates.lean:96`) — library call certificate
  - regression: `Solidity.Corpus.TestSuite.libraryCallAndUsingFor` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2375`) — inlined internal library call proved
  - no existing anchor: admission, backend, evm, theorem
  - missing: ContractWorld library execution has no compiler/EVM bridge (R04)
  - missing: Receiver-style library calls (callReceiver) out of backend (R09)
  - missing: Direct library calls and `new Library` rejected (examples library_direct_call_rejected/library_new_rejected)

- **`modifierPlaceholder`** (model/partial)
  - lowering: `Solidity.RawStmt.fillHole` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:552`) — substitutes function body at each _
  - lowering: `Solidity.RawStmt.hasHole` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:547`) — requires a placeholder
  - regression: `Solidity.Corpus.TestSuite.modifierSkippedPlaceholder` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2435`) — placeholder that is not run
  - regression: `Solidity.Tests.ModifierFrameProofs.multi_ir` (tests.upstream.ModifierFrameProofs, `tests/upstream/ModifierFrameProofs.lean:23`) — repeated placeholder frames (viaIR)
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: The no-placeholder-in-unchecked rule is solc's alone
  - missing: Multiple placeholders duplicate inlined code; no correctness theorem for it

- **`modifiers`** (model/partial)
  - source: `Solidity.ModApp` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:268`) — modifier application: params, args, body
  - lowering: `Solidity.wrapMods` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:648`) — inlines modifiers, first listed outermost
  - lowering: `Solidity.modifierFrame` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:613`) — separate per-application frames (viaIR)
  - regression: `Solidity.Corpus.TestSuite.modifierFirstListedOutermost` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2290`) — modifier nesting order proved
  - no existing anchor: admission, backend, evm, theorem
  - missing: Receive modifiers refused
  - missing: Inlined bodies with loops/calls hit backend limits (R01/R08/R09)
  - missing: No general theorem that wrapMods preserves semantics

- **`operatorAliases`** (model/partial)
  - lowering: `Solidity.Frontend.operatorAlias?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:792`) — resolves UDVT operator to pure free function
  - regression: `Solidity.Examples.Tactics.OperatorAliasesImport.legacy_numeric` (Solidity.Examples.Tactics.OperatorAliasesImport, `Solidity/Examples/Tactics/OperatorAliasesImport.lean:39`) — aliased numeric ops (legacy)
  - regression: `Solidity.Examples.Tactics.OperatorAliasesImport.viaIR_order` (Solidity.Examples.Tactics.OperatorAliasesImport, `Solidity/Examples/Tactics/OperatorAliasesImport.lean:133`) — evaluation order (viaIR)
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Aggregate/UDVT-field shapes and general dispatch Left
  - missing: Failure order outside argument lists unchanged

- **`overrideDeclarations`** (model/partial)
  - lowering: `Solidity.Frontend.overrideAliases` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:724`) — maps overridden declarations to their selected body
  - source: `Solidity.SourceSelection` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:291`) — selected vs retained base bodies
  - lowering: `Solidity.Frontend.isSuperMember` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1368`) — super calls reach retained base body
  - no existing anchor: admission, backend, evm, theorem
  - missing: Override validity is solc's; no Lean check
  - missing: Renamed inherited external function values refused (model-name hashing)
  - missing: No theorem on selected implementation

- **`publicGetters`** (model/partial)
  - lowering: `Solidity.Frontend.publicGetterPlan` (Solidity.Frontend.SolcJson.Getters, `Solidity/Frontend/SolcJson/Getters.lean:269`) — synthesizes getter params/results
  - lowering: `Solidity.Frontend.publicGetterIdentity` (Solidity.Frontend.SolcJson.Getters, `Solidity/Frontend/SolcJson/Getters.lean:299`) — getter ABI identity
  - regression: `Solidity.Examples.Tactics.PublicGetters.scalar_exec` (Solidity.Examples.Tactics.PublicGetters, `Solidity/Examples/Tactics/PublicGetters.lean:288`) — scalar getter execution
  - regression: `Solidity.Examples.Tactics.PublicGetters.storedGetterSelector` (Solidity.Examples.Tactics.PublicGetters, `Solidity/Examples/Tactics/PublicGetters.lean:137`) — getter selector stored
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Enum-valued, contract/function, bytes/string, nested aggregate results refused
  - missing: Reference-valued getters need world return interface
  - missing: Getters run via external self calls, outside backend (R07)

- **`receiveFunction`** (model/partial)
  - lowering: `Solidity.Frontend.tagOf` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:135`) — receive/fallback classified as internal entries
  - source: `Solidity.SourceCallable` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:301`) — receive callable role
  - lowering: `Solidity.receiveSelfBody` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:692`) — self-payment runs receive body
  - regression: `Solidity.Examples.Tactics.SelfCall.receiveRuns` (Solidity.Examples.Tactics.SelfCall, `Solidity/Examples/Tactics/SelfCall.lean:185`) — receive body runs on self-payment
  - no existing anchor: admission, backend, evm, theorem
  - missing: Inherited receive and receive modifiers refused
  - missing: No transaction entry/dispatch in backend (R04); send/value calls out (R06)
  - missing: Recipient code not run by the machine oracle (R33)

- **`sourceUnits`** (model/partial)
  - admission: `Solidity.Frontend.Source.readCompilationUnit` (Solidity.Frontend.SourceUnits, `Solidity/Frontend/SourceUnits.lean:76`) — reads multi-source compilation unit
  - admission: `Solidity.Frontend.Source.checkTree` (Solidity.Frontend.SourceUnits, `Solidity/Frontend/SourceUnits.lean:31`) — checks source IDs and import pairs
  - admission: `Solidity.Frontend.Source.SourceFile` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:107`) — per-file SHA and pragma metadata
  - regression: `Solidity.Examples.Tactics.SourceUnitsImport.normal_legacy` (Solidity.Examples.Tactics.SourceUnitsImport, `Solidity/Examples/Tactics/SourceUnitsImport.lean:44`) — multi-unit import executes (legacy)
  - no existing anchor: source, lowering, backend, evm, theorem
  - missing: Schema 2 requires multiple units; one-source self-import provenance unfinished
  - missing: Schema-2 static compiler-code artifacts unfinished
  - missing: File-local spec namespace adapter missing

- **`stateMutability`** (model/partial)
  - source: `Solidity.SourceMutability` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:295`) — nonpayable/pure/view/payable
  - source: `Solidity.Mutability` (Solidity.AST, `Solidity/AST.lean:1241`) — intrinsic mutability
  - source: `Solidity.nonpayable_of_within'` (Solidity.Semantics.RunFrame, `Solidity/Semantics/RunFrame.lean:208`) — nonpayable payment guard
  - evm: `Solidity.Evm.External.callvalue_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:114`) — CALLVALUE agrees with upstream
  - no existing anchor: admission, lowering, backend, theorem
  - missing: Mutability erased in function types (declarations-metadata Left)
  - missing: Payment asymmetry: pays and revert disjunct; bridge needs pays=false (R32)
  - missing: view/pure are not statically checked in Lean

- **`stateVariables`** (model/partial)
  - source: `Solidity.Contract` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:404`) — typed storage roots with okDeep defaults
  - backend: `Solidity.Evm.rootSlot` (Solidity.Evm.Layout, `Solidity/Evm/Layout.lean:78`) — root slot layout
  - backend: `Solidity.Evm.initStorage_repr` (Solidity.Evm.Repr, `Solidity/Evm/Repr.lean:1016`) — zero-initialised storage is represented
  - backend: `Solidity.Evm.compile_storage` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:1197`) — compiled storage effects correct
  - no existing anchor: admission, lowering, evm, theorem
  - missing: Logical slot layout, not solc slots/packing (T21 no_injective_slot_encoding)
  - missing: Mapping keys uint only (R14); dynamic copies (R17)
  - missing: Initializers run only via the source constructor, not compiled

- **`structDeclarations`** (model/partial)
  - lowering: `Solidity.Frontend.readStructs` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:520`) — imports struct members in order
  - source: `Solidity.TypeGraph.Schema.no_inline_cycle` (Solidity.TypeGraph, `Solidity/TypeGraph.lean:143`) — no inline recursive struct cycle
  - backend: `Solidity.Evm.size_struct` (Solidity.Evm.Layout, `Solidity/Evm/Layout.lean:130`) — storage struct layout size
  - backend: `Solidity.Evm.Memory.readField_correct` (Solidity.Evm.MemoryStruct, `Solidity/Evm/MemoryStruct.lean:75`) — memory field read correct
  - no existing anchor: admission, evm, theorem
  - missing: Recursive struct shapes are ordinary-model exclusions
  - missing: Reference-member struct construction/defaults absent (R28); limited copies (R20)
  - missing: UDVT struct fields and aggregate shapes Left

- **`usingFor`** (model/partial)
  - lowering: `Solidity.Frontend.call` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1855`) — attached calls bind receiver once
  - regression: `Solidity.Corpus.TestSuite.libraryCallAndUsingFor` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2375`) — using-for call proved
  - regression: `Solidity.Corpus.TestSuite.fileLevelStructThroughLibrary` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2370`) — file struct through library
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Broader using-for (global, type-specific) Left
  - missing: Receiver-style calls out of backend (R09 callReceiver)
  - missing: Ambiguous same-scope overloads rejected

- **`valueTypeDeclarations`** (model/partial)
  - lowering: `Solidity.Frontend.valueTypeExpr` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:775`) — UDVT wrap/unwrap lowering
  - source: `Solidity.valueRows?` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:554`) — underlying width/sign rows
  - regression: `Solidity.Corpus.TestSuite.valueTypeWrapUnwrap` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2380`) — wrap/unwrap proved
  - no existing anchor: admission, backend, evm, theorem
  - missing: Nominal identity erased below lowering; no type-preservation theorem
  - missing: UDVT fields and aggregate shapes Left; UDVT compound assignment rejected

- **`visibility`** (model/partial)
  - source: `Solidity.SourceAbiVisibility` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:286`) — public vs external
  - source: `Solidity.SourceFunction.externalEntry` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:333`) — selected ABI entries only
  - lowering: `Solidity.Frontend.tagOf` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:135`) — visibility decides obligation tag
  - no existing anchor: admission, backend, evm, theorem
  - missing: Access enforcement is solc's; no Lean check
  - missing: No external dispatch in backend (R04)
  - missing: Remaining visibility distinctions listed as Left in declarations-metadata.md

#### environment

- **`addressBalance`** (abstract/partial)
  - source: `Solidity.State.envVal` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:155`) — address(this).balance from selfBalance
  - source: `Solidity.ContractWorld.World.balance` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:72`) — arbitrary-address balance at world API
  - backend: `Solidity.Evm.simpleIn` (Solidity.Evm.Compile, `Solidity/Evm/Compile.lean:104`) — compiler refuses selfBalance read (R11)
  - evm: `Solidity.Evm.External.selfbalance_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:72`) — SELFBALANCE agrees with EvmYul
  - no existing anchor: admission, lowering, theorem
  - missing: address(this).balance not compiled (R11, selfBalance_out)
  - missing: Arbitrary-address balances not in source expressions; world API only
  - missing: Compiler theorems assume balance = bal self and balance < W

- **`blockTimestamp`** (abstract/partial)
  - admission: `Solidity.Frontend.Admission.magicMember` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:27`) — block.timestamp tagged
  - source: `Solidity.State.envVal` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:155`) — reads tx.timestamp
  - source: `Solidity.ContractWorld.World.atTime` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:75`) — world timestamp setter
  - evm: `Solidity.Evm.External.timestamp_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:80`) — TIMESTAMP agrees with EvmYul
  - no existing anchor: lowering, backend, theorem
  - missing: No monotonicity/accuracy premises exist; timestamp is an unconstrained word
  - missing: compile_storage fixes timestamp to 0 at fresh start (T6)

- **`msgSender`** (abstract/partial)
  - admission: `Solidity.Frontend.Admission.magicMember` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:27`) — msg.sender tagged msgSender
  - source: `Solidity.State.envVal` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:155`) — reads tx.msgSender
  - backend: `Solidity.Evm.Sim.env` (Solidity.Evm.Sim, `Solidity/Evm/Sim.lean:1119`) — env word simulation (CALLER)
  - evm: `Solidity.Evm.External.caller_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:102`) — CALLER agrees with EvmYul
  - no existing anchor: lowering, theorem
  - missing: compile_storage fixes caller to 0 at the fresh start state (T6)
  - missing: Addresses are 256-bit words, not 160-bit truncated (R27)

- **`msgValue`** (abstract/partial)
  - source: `Solidity.State.transactionEntry` (Solidity.Semantics.State, `Solidity/Semantics/State.lean:155`) — transaction entry state
  - source: `Solidity.ContractWorld.Context.value` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:97`) — per-frame value in world
  - backend: `Solidity.Evm.Sim.env` (Solidity.Evm.Sim, `Solidity/Evm/Sim.lean:1119`) — CALLVALUE word simulation
  - evm: `Solidity.Evm.External.callvalue_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:114`) — CALLVALUE agrees with EvmYul
  - no existing anchor: admission, lowering, theorem
  - missing: Self-call frames set value to 0; value-carrying self/callback frames unmodelled
  - missing: Payable entry check and ledger assumptions only at the ContractWorld API

- **`thisAddress`** (abstract/partial)
  - admission: `Solidity.Frontend.Admission.builtinFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:87`) — this tagged thisAddress
  - source: `Solidity.TTx` (Solidity.Semantics.State, `Solidity/Semantics/State.lean:105`) — selfAddress field
  - source: `Solidity.ContractWorld.Address` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:28`) — 160-bit bounded addresses in world
  - evm: `Solidity.Evm.External.address_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:90`) — ADDRESS agrees with EvmYul
  - no existing anchor: lowering, backend, theorem
  - missing: Contract value vs external dispatch only via the selector encoding (extDispatch)
  - missing: Machine addresses not truncated to 160 bits (R27)

#### expressions

- **`arithmetic`** (model/partial)
  - source: `Solidity.BinOp.evalNum` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:74`) — checked/wrapping/signed div-mod semantics
  - backend: `Solidity.Evm.val_sim` (Solidity.Evm.Expr, `Solidity/Evm/Expr.lean:255`) — compiled expression simulation
  - source: `Solidity.Bridge.Arith.uint_checked_all_widths` (SolidityBridge.Arith.NarrowChecked, `Bridge/SolidityBridge/Arith/NarrowChecked.lean:274`) — checked uint ops all widths
  - theorem: `Solidity.Main.compiler_correct` (Solidity.Theorems, `Solidity/Theorems.lean:269`) — public compiler correctness
  - no existing anchor: admission, lowering, evm
  - missing: Signed `**` is refused by the source (R12). Narrow widths reach the compiler as uint, so correctness rests on lowering (R13).
  - missing: Target is the word-level macro Machine, not EVM bytecode (R05). Panic codes are erased (R37).

- **`assignment`** (model/partial)
  - lowering: `Solidity.hoistAssign` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:127`) — rhs/lhs capture scheduling
  - source: `Solidity.TRun.assign` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:674`) — typed assignment semantics
  - backend: `Solidity.Evm.assign_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:191`) — storage assignment simulation
  - regression: `Solidity.Corpus.TestSuite.storageAssignmentValueRhsBeforeIndex` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:300`) — rhs before index order
  - no existing anchor: admission, evm, theorem
  - missing: Storage-to-storage copies are compiled only for static types (R17). Memory→storage and fixed copies are out (R19).
  - missing: Memory-path copies are limited to primitive-member storage structs (R20).

- **`bitwise`** (model/partial)
  - source: `Solidity.Semantics.uintBitwise` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:39`) — finite-width bitwise semantics
  - backend: `Solidity.Evm.binInFrag` (Solidity.Evm.Layout, `Solidity/Evm/Layout.lean:412`) — & | ^ compiled only at uint
  - source: `Solidity.Bridge.Arith.int_band_all_widths` (SolidityBridge.Arith.NarrowBitwise, `Bridge/SolidityBridge/Arith/NarrowBitwise.lean:33`) — signed AND all widths
  - evm: `Solidity.Evm.External.and_step` (SolidityBridge.ExternalEvm, `Bridge/SolidityBridge/ExternalEvm.lean:98`) — AND agrees with reference EVM
  - no existing anchor: admission, lowering, theorem
  - missing: The compiler refuses signed &,|,^ although the source accepts them (R12).
  - missing: bytesN is right-aligned, unlike solc (R13), so bytesN-vs-integer typing is not preserved at the backend.

- **`callOptions`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — splits gas/salt/value options
  - lowering: `Solidity.Frontend.valueCall?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2113`) — R.call{value:V}("") recognized
  - source: `Solidity.TRun.send` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:757`) — value transfer semantics
  - no existing anchor: backend, evm, theorem
  - missing: The compiler refuses send and value calls (R06).
  - missing: Only the empty-calldata {value:} call shape is lowered. Value on general external calls is not modelled.
  - missing: Recipient code is not run, and acceptance is an oracle (R33).

- **`comparisons`** (model/partial)
  - source: `Solidity.BinOp.evalBool` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:102`) — typed comparison semantics
  - backend: `Solidity.Evm.scmp_tail` (Solidity.Evm.Signed, `Solidity/Evm/Signed.lean:160`) — signed compare code tail
  - source: `Solidity.Bridge.Arith.int_lt_all_widths` (SolidityBridge.Arith.Comparison, `Bridge/SolidityBridge/Arith/Comparison.lean:77`) — signed < all widths
  - evm: `Solidity.Evm.External.slt_step` (SolidityBridge.ExternalEvm.SignedOps, `Bridge/SolidityBridge/ExternalEvm/SignedOps.lean:42`) — SLT agrees with reference EVM
  - no existing anchor: admission, lowering, theorem
  - missing: Comparisons of address/bytesN/enum/function values rest on uint lowering (R13), with no nominal legality theorem.

- **`compoundAssignment`** (model/partial)
  - source: `Solidity.compoundT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:225`) — old value read, declared width
  - lowering: `Solidity.elabOpTarget` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:775`) — target captured once
  - backend: `Solidity.Evm.opStore_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:364`) — storage op-assign simulation
  - backend: `Solidity.Evm.Memory.compoundAssign_eq_write` (Solidity.Evm.MemoryCompound, `Solidity/Evm/MemoryCompound.lean:75`) — memory compound as write
  - no existing anchor: admission, evm, theorem
  - missing: Intrinsic opAssign covers only + - * / % (BinOp.hasCompoundAssign). &=, |=, <<=, >>= have no intrinsic form.
  - missing: pushOpAssign (arr.push() += 1) is refused (R18). Compound storage updates inside memory programs are refused (R29).

- **`conditional`** (model/partial)
  - source: `Solidity.Val` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:77`) — Val.ternary evaluates one arm
  - lowering: `Solidity.mobileTy` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1298`) — inferred mobile type of arms
  - backend: `Solidity.Evm.Memory.conditionalValue_correct` (Solidity.Evm.MemoryExpr, `Solidity/Evm/MemoryExpr.lean:167`) — conditional code correct
  - regression: `Solidity.Corpus.TestSuite.mappingPointerTernary` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:1560`) — reference-valued arms
  - no existing anchor: admission, evm, theorem
  - missing: Reference-valued ternary arms are not compiled (Val.ternary is primitive-only, memory reference paths R28).
  - missing: Side-effecting arms rely on hoisting to if/else. There is no backend theorem for that lowering.

- **`deleteExpression`** (model/partial)
  - source: `Solidity.TRun.clearT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:796`) — typed reset of target
  - backend: `Solidity.Evm.delete_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:867`) — storage delete simulation
  - backend: `Solidity.Evm.Memory.deleteStruct_correct` (Solidity.Evm.MemoryStructDefault, `Solidity/Evm/MemoryStructDefault.lean:155`) — memory struct delete correct
  - regression: `Solidity.Corpus.TestSuite.testDeleteKeepsMappingElementEntries` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:1320`) — mappings survive delete
  - no existing anchor: admission, lowering, evm, theorem
  - missing: Core loops that delete or shrink are refused (R21). Storage delete inside memory programs is refused (R29).
  - missing: Delete of reference-element memory arrays is outside the memory path (R28).

- **`explicitConversions`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — typeConversion tagged explicitConversions
  - lowering: `Solidity.Frontend.sourceCast` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:292`) — renders solc casts
  - lowering: `Solidity.castCapture` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1979`) — truncation/sign-extension capture
  - lowering: `Solidity.Bridge.Arith.castCapture_typed` (SolidityBridge.Arith.Lowering, `Bridge/SolidityBridge/Arith/Lowering.lean:87`) — cast lowering typed/correct
  - no existing anchor: source, backend, evm, theorem
  - missing: Enum conversions without validated native declaration identity are refused.
  - missing: bytesN alignment differs from solc (R13). Addresses are not truncated to 160 bits (R27).

- **`functionCalls`** (model/partial)
  - lowering: `Solidity.hoistCallArgs` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:212`) — arguments evaluated once, left to right
  - source: `Solidity.TRun.call` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:844`) — fresh call frame semantics
  - backend: `Solidity.Evm.compileStmt` (Solidity.Evm.Compile, `Solidity/Evm/Compile.lean:433`) — inline-call compilation
  - regression: `Solidity.Corpus.TestSuite.internalCallInExpression` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2150`) — call in expression proved
  - no existing anchor: admission, evm, theorem
  - missing: Calls compile inline with value arguments only, and receiver calls are out (R09). Recursion is out (R08).
  - missing: External calls/try (R07) and whole-contract dispatch (R04) have no backend theorem.

- **`implicitConversions`** (model/partial)
  - lowering: `Solidity.Frontend.tyOf` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:444`) — reads solc resolved types
  - lowering: `Solidity.intTyOf` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1310`) — operand width inference
  - lowering: `Solidity.widenBytes` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1610`) — fixed-bytes widening
  - source: `Solidity.Bridge.Arith.Widths.unsigned_widen` (SolidityBridge.Arith.Widths, `Bridge/SolidityBridge/Arith/Widths.lean:580`) — unsigned widening preserved
  - no existing anchor: admission, backend, evm, theorem
  - missing: No theorem that elaborated widths equal solc's resolved type before enclosing operations. Correctness rests on lowering (R13).
  - missing: Implicit fixed-byte narrowing in encodeCall and aggregate contextual coercions (hex arrays) are refused.

- **`increments`** (model/partial)
  - source: `Solidity.OpLoc.bumpT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:430`) — old/new value bump at lvalue
  - lowering: `Solidity.elabIncTarget` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:802`) — target captured once
  - backend: `Solidity.Evm.bumpStore_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:447`) — storage increment simulation
  - backend: `Solidity.Evm.Memory.incrementMemory_eq_compound` (Solidity.Evm.MemoryCompound, `Solidity/Evm/MemoryCompound.lean:117`) — memory increment as compound write
  - no existing anchor: admission, evm, theorem
  - missing: arr.push()++ (pushIncDec) and x = arr.push() forms are refused by the core compiler (R18).
  - missing: Mixed storage/memory programs are refused (R29). Loops with pushes are refused (R21).

- **`indexAccess`** (model/partial)
  - source: `Solidity.IndexTy` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:767`) — mapping/array index typing
  - source: `Solidity.Loc.resolveT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:271`) — index resolution with bounds failure
  - backend: `Solidity.Evm.Memory.readArray_correct` (Solidity.Evm.Memory, `Solidity/Evm/Memory.lean:102`) — memory array index read correct
  - regression: `Solidity.Corpus.TestSuite.storageIndexArrayReadOutOfBoundsReverts` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:70`) — out-of-bounds read reverts
  - no existing anchor: admission, lowering, evm, theorem
  - missing: Compiler mapping keys are uint only (R14). Hashed string/bytes keys are refused through R10.
  - missing: Memory reads on the core path are refused (R10 readMem). Bytes indexing relies on uint lowering (R13).

- **`inlineArrays`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — isInlineArray TupleExpression tagged inlineArrays
  - lowering: `Solidity.inlineArrayTy` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:149`) — infers fixed memory array type independent of target
  - lowering: `Solidity.inlineExprTy` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:86`) — mobile/common element type inference
  - regression: `Solidity.Examples.Tactics.AggregatesImport.literals_valid` (Solidity.Examples.Tactics.AggregatesImport, `Solidity/Examples/Tactics/AggregatesImport.lean:51`) — imported inline-array literals validated
  - no existing anchor: source, backend, evm, theorem
  - missing: Enum/nominal element identities are refused ('enum array literal without its resolved declaration identity'). Recursive shapes are partial.
  - missing: Fixed memory arrays and reference-element arrays are outside the memory compiler (R28), so there is no backend/EVM coverage.

- **`memberAccess`** (model/partial)
  - admission: `Solidity.Frontend.Admission.magicMember` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:27`) — classifies block/msg/tx/abi/address/type members
  - lowering: `Solidity.extMember?` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:893`) — external member r.g classification
  - source: `Solidity.Heap.field` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:220`) — memory struct field read
  - backend: `Solidity.Evm.Memory.readField_correct` (Solidity.Evm.MemoryStruct, `Solidity/Evm/MemoryStruct.lean:75`) — memory field read code correct
  - no existing anchor: evm, theorem
  - missing: bytes.concat/string.concat/wrap/unwrap get no distinct admission tag (memberAccess only).
  - missing: Members of pushed elements (x.push().f) other than assignments are refused. Extension methods are partial.
  - missing: Address members (code, codehash, balance) have no backend: selfBalance refused (R11).

- **`metaTypeExpression`** (model/partial)
  - admission: `Solidity.Frontend.Admission.builtinFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:87`) — type builtin tagged metaTypeExpression
  - lowering: `Solidity.Frontend.typeBound?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1148`) — integer type(T).max/min folded
  - lowering: `Solidity.typeBoundExpr` (Solidity.Syntax.Grammar, `Solidity/Syntax/Grammar.lean:576`) — only max/min modelled
  - regression: `Solidity.Corpus.TestSuite.typeBounds` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2385`) — type bounds proved
  - no existing anchor: source, backend, evm, theorem
  - missing: Contract/interface metatype members (creationCode, runtimeCode, interfaceId, name) get separate tags and are not modelled.
  - missing: Enum type(E).min/max is partial (enumLit?). There is no backend stage beyond constants.

- **`namedArguments`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — names on FunctionCall tagged
  - lowering: `Solidity.Frontend.isNamedCall` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2103`) — detects named calls
  - lowering: `Solidity.RawExpr.orderNamed` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:380`) — binds by formal name
  - regression: `Solidity.Corpus.TestSuite.namedArgumentsBindByName` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2415`) — name binding proved
  - no existing anchor: source, backend, evm, theorem
  - missing: Named arguments to callees whose parameters the import does not know are refused.
  - missing: No theorem that the reordered evaluation matches the actual compiler (legacy vs viaIR) order.

- **`names`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — Identifier/IdentifierPath nodes tagged identifiers+names
  - lowering: `Solidity.Frontend.mergeC3` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:738`) — C3 order picks retained base implementations
  - source: `Solidity.Loc` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:56`) — typed state roots vs locals resolved intrinsically
  - backend: `Solidity.Evm.loc_sim` (Solidity.Evm.Expr, `Solidity/Evm/Expr.lean:106`) — compiled storage-location simulation
  - no existing anchor: evm, theorem
  - missing: Type members and using-for extension methods are only partly resolved (operatorAlias?, base/super members refuse some cases).
  - missing: Compiler theorems are per-Prog with no contract or dispatch (R04), so contract-level name resolution has no backend proof.

- **`newMemory`** (model/partial)
  - source: `Solidity.newArrT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:242`) — fresh defaulted array allocation
  - lowering: `Solidity.elabNewTy` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1194`) — new T\[\](n) typing
  - backend: `Solidity.Evm.Memory.newArray_correct` (Solidity.Evm.MemoryAllocSource, `Solidity/Evm/MemoryAllocSource.lean:122`) — allocation code correct
  - backend: `Solidity.Evm.Memory.compile_correct` (Solidity.Evm.MemoryCompile, `Solidity/Evm/MemoryCompile.lean:1257`) — memory compiler GrowingResult
  - no existing anchor: admission, evm, theorem
  - missing: Memory capacity is a premise, and the generated code has no capacity check or Panic(0x41) (R25).
  - missing: Nested/reference-element arrays (new uint\[\]\[\](n)) are outside the memory path (R28). Memory loops are out (R22).

- **`parentheses`** (model/partial)
  - lowering: `Solidity.Frontend.unparen` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1217`) — strips grouping from solc nodes
  - lowering: `Solidity.Frontend.operand` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1851`) — re-parenthesises operator operands when rendering
  - regression: `Solidity.Corpus.TestSuite.parenthesizedRightOperand` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:1805`) — grouping preserved in proof corpus
  - regression: `Solidity.Corpus.TestSuite.parenthesizedCondition` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:1815`) — parenthesised condition corpus case
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: No theorem that unparen/operand rendering preserves evaluation order. Correctness is checked only syntactically.
  - missing: Telling a parenthesised single value apart from a 1-tuple depends on the solc AST alone.

- **`rangeAccess`** (model/partial)
  - lowering: `Solidity.sliceViewOf?` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:1025`) — calldata slice view construction
  - lowering: `Solidity.sliceElementCopy` (Solidity.Syntax.Elab.SliceCopy, `Solidity/Syntax/Elab/SliceCopy.lean:13`) — slice element copies
  - regression: `Solidity.Examples.Tactics.AggregateSlices.successful_run` (Solidity.Examples.Tactics.AggregateSlices, `Solidity/Examples/Tactics/AggregateSlices.lean:67`) — successful slice run
  - regression: `Solidity.Examples.Tactics.SliceReferenceCopies.legacy.invalidRange_run` (Solidity.Examples.Tactics.SliceReferenceCopies, `Solidity/Examples/Tactics/SliceReferenceCopies.lean:153`) — invalid endpoints fail
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Slices of nominal UDVT/enum elements are refused (need declaration identity and range premises).
  - missing: No backend/EVM stage: calldata copies (R20) and ABI entry (R04) are outside the compiler theorems.

- **`shifts`** (model/partial)
  - source: `Solidity.BinOp.evalNum` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:74`) — shift semantics, left type preserved
  - source: `Solidity.Bridge.Arith.int_shr_all_widths` (SolidityBridge.Arith.NarrowShifts, `Bridge/SolidityBridge/Arith/NarrowShifts.lean:15`) — sign-extending SAR all widths
  - evm: `Solidity.Evm.External.shr_step` (SolidityBridge.ExternalEvm.WordOps, `Bridge/SolidityBridge/ExternalEvm/WordOps.lean:82`) — SHR agrees with reference EVM
  - regression: `Solidity.Corpus.TestSuite.testShiftRightNegativeRoundsDown` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2600`) — negative >> rounds down
  - no existing anchor: admission, lowering, backend, theorem
  - missing: The compiler refuses signed `>>` (R12). The source refuses signed `<<`.
  - missing: `>>>` is tagged unsignedRightShift and is not modelled.

- **`shortCircuit`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — &&/|| tagged shortCircuit
  - source: `Solidity.BinOp.shortT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:218`) — lazy second operand
  - theorem: `Solidity.BinOp.shortT_none` (Solidity.Calculus.SoundLocal, `Solidity/Calculus/SoundLocal.lean:49`) — calculus soundness lemma for short-circuit
  - regression: `Solidity.Corpus.TestSuite.logicalAndShortCircuitRhs` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:285`) — RHS skipped when not needed
  - no existing anchor: lowering, backend, evm
  - missing: No dedicated backend/EVM lemma for the lazy RHS was found. The backend relies on generic val_sim.
  - missing: RHS effects in the compiled path are limited to the core fragment (no calls or hashes, R09/R10).

- **`structConstruction`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — structConstructorCall tagged
  - lowering: `Solidity.Frontend.call` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1855`) — struct constructor rendered by declaration
  - lowering: `Solidity.expandStmt` (Solidity.Syntax.Grammar, `Solidity/Syntax/Grammar.lean:686`) — T memory t = T(a,b) desugaring
  - backend: `Solidity.Evm.Memory.allocateStructCode` (Solidity.Evm.MemoryStructGrow, `Solidity/Evm/MemoryStructGrow.lean:131`) — memory struct allocation code
  - no existing anchor: source, evm, theorem
  - missing: Reference-member struct construction is outside the memory compiler (R28).
  - missing: Struct constructors in loop conditions are refused. Evaluation order follows the selected compiler order only through EvalOrder lowering, with no theorem.

- **`tupleExpressions`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — non-inline TupleExpression tagged tupleExpressions
  - lowering: `Solidity.Frontend.explicitTupleAssignment` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2199`) — tuple assignment leaves with empty targets
  - lowering: `Solidity.elabTuple` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:884`) — elaborates tuple assignment/declaration
  - regression: `Solidity.Corpus.TestSuite.tupleAssignmentRotates` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2185`) — commit-order rotation proved
  - no existing anchor: source, backend, evm, theorem
  - missing: Tuple/reference returns of internal calls are outside the compiler (R09: CallRetIn only .none/.val).
  - missing: Mixed storage tuple calls outside their validated declaration context are refused by the importer.

- **`unaryArithmetic`** (model/partial)
  - source: `Solidity.UnOp.evalT` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:139`) — neg/not/bnot semantics
  - backend: `Solidity.Evm.Memory.unaryValue_correct` (Solidity.Evm.MemoryExpr, `Solidity/Evm/MemoryExpr.lean:115`) — unary code correct (memory path)
  - source: `Solidity.Bridge.Arith.int_neg_checked_all_widths` (SolidityBridge.Arith.NarrowChecked, `Bridge/SolidityBridge/Arith/NarrowChecked.lean:305`) — checked min-int negation, all widths
  - evm: `Solidity.Evm.External.not_step` (SolidityBridge.ExternalEvm.WordOps, `Bridge/SolidityBridge/ExternalEvm/WordOps.lean:47`) — NOT agrees with reference EVM
  - no existing anchor: admission, lowering, theorem
  - missing: The source refuses signed `~` (R12). `~` on bytesN is not told apart from uint (R13).

#### lexical

- **`addressLiterals`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — number literal typed address maps to addressLiterals
  - source: `Solidity.addressRows` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:544`) — address width rows (160-bit)
  - regression: `Solidity.Examples.Tactics.SourceLiteralsImport.address_context_initial` (Solidity.Examples.Tactics.SourceLiteralsImport, `Solidity/Examples/Tactics/SourceLiteralsImport.lean:14`) — address literal context preserved
  - regression: `Solidity.Corpus.TestSuite.returnDefaultAddressIsZero` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2230`) — address default is zero
  - no existing anchor: lowering, backend, evm, theorem
  - missing: Checksum and length checks are solc's alone; no Lean check
  - missing: address reaches backend as uint (R13); no proved 160-bit bound at the compiler

- **`booleanLiterals`** (model/partial)
  - lowering: `Solidity.Frontend.expr` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1579`) — renders bool Literal nodes
  - backend: `Solidity.Evm.compileVal` (Solidity.Evm.Compile, `Solidity/Evm/Compile.lean:351`) — compiles bool values as words
  - evm: `Solidity.Evm.External.decode_bool` (SolidityBridge.ExternalEvm.WordOps, `Bridge/SolidityBridge/ExternalEvm/WordOps.lean:6`) — bool word decoding agrees with EVM
  - regression: `Solidity.Corpus.TestSuite.requireTrueLiteral` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:165`) — require(true) obligation proved
  - no existing anchor: source, admission, theorem
  - missing: No stated theorem that numeric-to-bool coercion is impossible (rests on typing)

- **`comments`** (model/partial)
  - admission: `Solidity.Frontend.scanSpecifications` (Solidity.Frontend.Import, `Solidity/Frontend/Import.lean:521`) — scans NatSpec spec annotations by lexical binders
  - lowering: `Solidity.Frontend.specCommentTokens` (Solidity.Frontend.Import, `Solidity/Frontend/Import.lean:292`) — tokenizes spec comments; ordinary comments stay data
  - lowering: `Solidity.Frontend.docText` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:21`) — reads documentation nodes for clauses
  - regression: `Solidity.Examples.Tactics.SourceIdentifiersImport.escaped_spec_valid` (Solidity.Examples.Tactics.SourceIdentifiersImport, `Solidity/Examples/Tactics/SourceIdentifiersImport.lean:21`) — spec with escaped identifiers is valid
  - no existing anchor: source, theorem
  - missing: Multi-source specifications with global/nominal namespaces, non-contract owners or loopSpec refused (compilationUnitSpecifications)
  - missing: No end-to-end proof that comments carry no meaning or that spans are kept

- **`etherUnits`** (model/present)
  - source: `Solidity.unitFactor?` (Solidity.Syntax.Grammar, `Solidity/Syntax/Grammar.lean:416`) — wei/gwei/ether factors
  - lowering: `Solidity.Frontend.constVal` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:985`) — multiplies subdenomination before range check
  - regression: `Solidity.Corpus.TestSuite.numberLiteralForms` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:1585`) — 1 gwei and other literal forms proved
  - no existing anchor: admission, backend, evm, theorem
  - missing: No theorem that the folded factor matches solc for every unit and rational case

- **`hexLiterals`** (model/partial)
  - lowering: `Solidity.Frontend.validHexBytes` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1426`) — checks hex digits of solc hexValue
  - source: `Solidity.hexBytes?` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:608`) — decodes hex literal into bytes
  - lowering: `Solidity.Frontend.abiHexLiteral?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1487`) — hex literals as ABI call payloads
  - regression: `Solidity.Examples.Tactics.AbiHexCall.exact_hex_valid` (Solidity.Examples.Tactics.AbiHexCall, `Solidity/Examples/Tactics/AbiHexCall.lean:108`) — exact hex payload property holds
  - no existing anchor: admission, backend, evm, theorem
  - missing: A hex literal without solc bytes is refused (Body.lean:1390)
  - missing: Byte-memory backend absent: word-addressed memory (R31), no hashes (R10)

- **`identifiers`** (model/partial)
  - admission: `Solidity.Frontend.Admission.scan` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:425`) — admission walk; declarations keyed by compiler IDs
  - lowering: `Solidity.Frontend.identText` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:22`) — quotes raw source names, including $ names and keywords
  - lowering: `Solidity.freshenStmt` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:1252`) — renames locals so shadowed names stay apart
  - regression: `Solidity.Examples.Tactics.SourceIdentifiersImport.shadow_execution` (Solidity.Examples.Tactics.SourceIdentifiersImport, `Solidity/Examples/Tactics/SourceIdentifiersImport.lean:12`) — imported shadowing runs correctly
  - no existing anchor: source, backend, theorem
  - missing: No general theorem that lowering keeps declaration identity or scope; only regressions
  - missing: Qualified names across modules rely on import adapters with no proof (see sourceUnits)

- **`numericLiterals`** (model/partial)
  - lowering: `Solidity.Frontend.parseRational` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:930`) — exact rational parse of solc literal
  - lowering: `Solidity.Frontend.constVal` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:985`) — folds rational constant expressions before typing
  - backend: `Solidity.Evm.val_sim` (Solidity.Evm.Expr, `Solidity/Evm/Expr.lean:255`) — compiled values, literals included, simulate source
  - evm: `Solidity.Evm.External.push_agrees` (SolidityBridge.ExternalEvm.Dispatch, `Bridge/SolidityBridge/ExternalEvm/Dispatch.lean:195`) — PUSH constant agrees with upstream EVM
  - no existing anchor: source, admission, theorem
  - missing: Contextual literal promotion and nested numeric positions not done (numeric-operators.md Left)
  - missing: Narrow widths reach compiler as uint (R13); width correctness rests on unproved lowering
  - missing: No theorem that folding matches solc's arbitrary-precision semantics

- **`pragmaAbicoder`** (model/partial)
  - admission: `Solidity.Frontend.Source.AbiCoder` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:36`) — ABI coder selection recorded
  - admission: `Solidity.Frontend.Source.Pragmas` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:57`) — per-source pragma record incl. abicoder
  - admission: `Solidity.Frontend.Source.ScopeScan.within` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:300`) — admitted features lie in selected profile
  - no existing anchor: source, lowering, backend, evm, theorem
  - missing: Legacy ABI-v1 decoding is an implementation diagnostic
  - missing: Legacy-pipeline unit with mixed ABI coders plus inheritance refused (compilationUnitAbiModes)
  - missing: No ABI decode reaches backend: no dispatch or ABI (R04)

- **`pragmaOther`** (model/partial)
  - admission: `Solidity.Frontend.Source.validateSettings` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:170`) — rejects unknown settings/modes
  - admission: `Solidity.Frontend.Source.Gate` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:48`) — admission gate kinds
  - admission: `Solidity.Frontend.Source.Pipeline` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:42`) — legacy vs viaIR pipeline recorded
  - lowering: `Solidity.EvalOrder.viaIR` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:400`) — viaIR operand order kept in contract
  - no existing anchor: source, theorem
  - missing: Experimental/unknown modes only refused, not modeled
  - missing: Manual evalOrder override on modern imports refused

- **`pragmaVersion`** (model/partial)
  - admission: `Solidity.Frontend.Source.readPragmas` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:64`) — reads and checks per-source pragma records
  - admission: `Solidity.Frontend.Source.parseCompiler` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:155`) — pins the compiler version
  - admission: `Solidity.Frontend.Source.Provenance` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:118`) — records compiler/settings provenance
  - admission: `Solidity.Frontend.Admission.pragmaFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:108`) — classifies PragmaDirective
  - no existing anchor: source, theorem
  - missing: Provenance does not authenticate handwritten JSON (source-admission Decisions)
  - missing: Historical four-field fixtures load with admissionChecked=false
  - missing: No theorem linking the version range to the semantics used

- **`stringLiterals`** (model/partial)
  - lowering: `Solidity.Frontend.byteLiteralText` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1432`) — renders exact string/unicode/hex bytes from solc
  - lowering: `Solidity.strLit` (Solidity.Syntax.Grammar, `Solidity/Syntax/Grammar.lean:436`) — sol{} string literal expansion
  - source: `Solidity.litBytes` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:1293`) — intrinsic byte literal
  - regression: `Solidity.Examples.Tactics.ComputedRevert.unicode_hex_reason_exact` (Solidity.Examples.Tactics.ComputedRevert, `Solidity/Examples/Tactics/ComputedRevert.lean:159`) — exact revert-reason bytes from literals
  - no existing anchor: admission, backend, evm, theorem
  - missing: bytes/string values excluded from core backend (R10 hashes, R17 dynamic copies)
  - missing: Direct string conversions refused (declarations-metadata.md)
  - missing: No proof of escape decoding or adjacent-literal concatenation; solc's value is trusted

- **`timeUnits`** (model/partial)
  - source: `Solidity.unitFactor?` (Solidity.Syntax.Grammar, `Solidity/Syntax/Grammar.lean:416`) — seconds..weeks factors
  - lowering: `Solidity.Frontend.constVal` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:985`) — folds time subdenomination
  - regression: `Solidity.Corpus.TestSuite.numberLiteralForms` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:1585`) — 2 days folded and proved
  - no existing anchor: admission, backend, evm, theorem
  - missing: Only literal factor folding; no general folding theorem

- **`unicodeLiterals`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — unicodeString literal maps to unicodeLiterals
  - lowering: `Solidity.Frontend.byteLiteralText` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1432`) — unicode literal keeps solc-validated UTF-8 bytes
  - regression: `Solidity.Examples.Tactics.AbiFeatures.utf8_namespace` (Solidity.Examples.Tactics.AbiFeatures, `Solidity/Examples/Tactics/AbiFeatures.lean:35`) — UTF-8 namespace bytes exact
  - no existing anchor: source, backend, evm, theorem
  - missing: UTF-8 validity is checked only by solc and the input helper; no Lean check or proof
  - missing: No backend or EVM path for dynamic byte values (R10/R17)

#### metadata

- **`creationCode`** (model/partial)
  - admission: `Solidity.Frontend.Source.readCompilerCode` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:361`) — reads bound, linked code artifacts with provenance
  - admission: `Solidity.Frontend.Source.ScopeScan.requireCompilerCode` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:288`) — requires matching artifact
  - lowering: `Solidity.Frontend.staticCompilerBytes?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1260`) — static creationCode bytes
  - lowering: `Solidity.Frontend.staticCompilerLength_agrees` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1254`) — folded length matches emitted bytes
  - no existing anchor: source, backend, evm, theorem
  - missing: Deployed account code, unresolved linking, oversized materialization unsupported
  - missing: Schema-2 artifact inputs unfinished; no compiler-correctness link (R05)

- **`errorEventSelector`** (model/present)
  - lowering: `Solidity.Frontend.declarationMetadata` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1089`) — error bytes4 / event bytes32; anonymous refused
  - regression: `Solidity.Examples.Tactics.DeclarationMetadata.errorSelectors` (Solidity.Examples.Tactics.DeclarationMetadata, `Solidity/Examples/Tactics/DeclarationMetadata.lean:27`) — error selectors
  - regression: `Solidity.Examples.Tactics.DeclarationMetadata.eventSelector` (Solidity.Examples.Tactics.DeclarationMetadata, `Solidity/Examples/Tactics/DeclarationMetadata.lean:31`) — event selector
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Selectors come from solc ABI metadata, not recomputed in Lean
  - missing: bytes32 hash values excluded from backend (R10)

- **`functionAddress`** (model/partial)
  - lowering: `Solidity.Frontend.storedFunctionMemberType?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:322`) — .address typed address
  - regression: `Solidity.Examples.Tactics.FunctionTypes.addressOfValue` (Solidity.Examples.Tactics.FunctionTypes, `Solidity/Examples/Tactics/FunctionTypes.lean:228`) — address of function value
  - regression: `Solidity.Examples.Tactics.SourceAdmissionImport.boundSelf_iff` (Solidity.Examples.Tactics.SourceAdmissionImport, `Solidity/Examples/Tactics/SourceAdmissionImport.lean:248`) — bound self receiver projection
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Effectful C(receiver()).f.address refused
  - missing: Not all declaration contexts validated

- **`functionSelector`** (model/partial)
  - lowering: `Solidity.fnSelector?` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1108`) — selector of external function value
  - lowering: `Solidity.Frontend.declarationSelector` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1061`) — static declaration selectors fold
  - lowering: `Solidity.Frontend.storedFunctionMemberType?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:322`) — .selector typed bytes4
  - regression: `Solidity.Examples.Tactics.FunctionTypes.selectorOfValue` (Solidity.Examples.Tactics.FunctionTypes, `Solidity/Examples/Tactics/FunctionTypes.lean:236`) — selector of function value
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Effectful stored-member receivers refused (read twice)
  - missing: Not all declaration contexts validated; no uniqueness (by design)

- **`interfaceId`** (model/present)
  - lowering: `Solidity.Frontend.declarationMetadata` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1089`) — XOR of own external selectors
  - source: `Solidity.Keccak.selector` (Solidity.Keccak, `Solidity/Keccak.lean:109`) — 4-byte selector
  - regression: `Solidity.Examples.Tactics.DeclarationMetadata.ownInterface` (Solidity.Examples.Tactics.DeclarationMetadata, `Solidity/Examples/Tactics/DeclarationMetadata.lean:23`) — interfaceId value
  - no existing anchor: admission, backend, evm, theorem
  - missing: Abstract-contract interfaceId refused
  - missing: No general XOR theorem

- **`runtimeCode`** (model/partial)
  - admission: `Solidity.Frontend.Source.readCompilerCode` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:361`) — runtime artifact with provenance
  - lowering: `Solidity.Frontend.staticCompilerBytes?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1260`) — static runtimeCode bytes
  - lowering: `Solidity.Frontend.staticCompilerLength_agrees` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1254`) — length agreement
  - no existing anchor: source, backend, evm, theorem
  - missing: Same gaps as creationCode; immutables are not reflected in runtime bytes
  - missing: No link between the artifact and the verified machine (R05)

- **`typeBounds`** (model/partial)
  - lowering: `Solidity.Frontend.typeBound?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1148`) — type(T).min/max incl. signed minimum
  - source: `Solidity.typeBoundExpr` (Solidity.Syntax.Grammar, `Solidity/Syntax/Grammar.lean:576`) — sol{} type bounds
  - regression: `Solidity.Corpus.TestSuite.typeBounds` (Solidity.Corpus.TestSuite, `Solidity/Corpus/TestSuite.lean:2385`) — type bounds proved
  - no existing anchor: admission, backend, evm, theorem
  - missing: Enum min/max cardinality not shown in typeBound? (integers only)
  - missing: No general theorem on bounds

- **`typeName`** (model/present)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — type(C).name maps to typeName
  - lowering: `Solidity.Frontend.declarationMetadata` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1089`) — folds name to UTF-8 literal
  - no existing anchor: source, backend, evm, theorem
  - missing: No dedicated theorem; resulting bytes hit bytes/string backend limits (R10/R17)

#### semantics

- **`abiEntryValidation`** (abstract/partial)
  - source: `Solidity.Binders.decodeT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:489`) — typed decoding of returned words
  - source: `Solidity.PrimTy.ofWord?` (Solidity.Semantics.Value, `Solidity/Semantics/Value.lean:89`) — range-checked word-to-value conversion
  - lowering: `Solidity.abiDecodeWith` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1503`) — ABI decoding lowered to typed reads
  - admission: `Solidity.Frontend.obligation` (Solidity.Frontend.Problems, `Solidity/Frontend/Problems.lean:140`) — entry premises from ABI decoder ranges
  - no existing anchor: backend, evm, theorem
  - missing: Compiler theorems have no ABI or dispatch (R04)
  - missing: Legacy ABI-v1 decoding refused; enum composite inputs refused

- **`checkedArithmetic`** (model/partial)
  - lowering: `Solidity.Prog.checkOF` (Solidity.Syntax.Checked, `Solidity/Syntax/Checked.lean:379`) — inserts overflow guards per intermediate op
  - source: `Solidity.Checked.add_uint_exact` (Solidity.Syntax.CheckedExact, `Solidity/Syntax/CheckedExact.lean:22`) — checked uint addition guard exact
  - theorem: `Solidity.Bridge.Arith.narrowCheck_full` (SolidityBridge.Arith.Lowering, `Bridge/SolidityBridge/Arith/Lowering.lean:176`) — narrow-width checked lowering correct
  - theorem: `Solidity.Main.compiler_checked` (Solidity.Theorems, `Solidity/Theorems.lean:297`) — compiler correctness for checked programs
  - no existing anchor: admission, backend, evm
  - missing: Overflow is plain .revert, not Panic 0x11 (solc-alignment)
  - missing: Signed bitwise/arith >> refused by compiler (R12)

- **`constructorLifetime`** (abstract/partial)
  - source: `Solidity.Contract.deployT` (Solidity.Semantics.Deploy, `Solidity/Semantics/Deploy.lean:28`) — typed constructor deployment
  - source: `Solidity.Lifetime.Reachable` (Solidity.Semantics.Lifetime, `Solidity/Semantics/Lifetime.lean:162`) — constructor-reachable states
  - theorem: `Solidity.Lifetime.post_of_deploy_box` (Solidity.Calculus.Lifetime, `Solidity/Calculus/Lifetime.lean:69`) — deploy obligations give reachable invariants
  - theorem: `Solidity.Problem.deploy_of_valid` (Solidity.Calculus.Deploy, `Solidity/Calculus/Deploy.lean:60`) — valid deploy problem implies deployment property
  - no existing anchor: admission, lowering, backend, evm
  - missing: Compiler theorems quantify over arbitrary represented states, no constructor (R04)
  - missing: Unsupported state initializers keep a refused constructor row

- **`defaultInitialization`** (model/partial)
  - source: `Solidity.SVal.defaultOf` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:233`) — type-directed storage defaults
  - source: `Solidity.Heap.allocDefault` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:389`) — default memory objects
  - backend: `Solidity.Evm.initStorage_repr` (Solidity.Evm.Repr, `Solidity/Evm/Repr.lean:1016`) — zero storage represents defaults
  - admission: `Solidity.Frontend.defaultLiteral` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1053`) — default literals for imported declarations
  - no existing anchor: lowering, evm, theorem
  - missing: Unset storage pointers are dead/unreadable, not modelled (R16)
  - missing: Reference-member struct defaults absent on memory path (R28)

- **`evaluationOrder`** (model/partial)
  - lowering: `Solidity.EvalOrder` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:392`) — selected compiler pipeline order
  - admission: `Solidity.Frontend.Source.Pipeline` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:42`) — legacy/via-IR pipeline recorded from settings
  - lowering: `Solidity.RawExpr.orderNamed` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:380`) — named-argument evaluation order
  - lowering: `Solidity.wrapMods` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:648`) — modifier placeholder frames (legacy order)
  - no existing anchor: source, backend, evm, theorem
  - missing: Via-IR modifier re-initialisation at each _; not followed (solc-alignment)
  - missing: Reference sources not right-hand-side first remains a known divergence

- **`exactConstants`** (model/partial)
  - admission: `Solidity.Frontend.Q` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:888`) — exact rational constant values
  - admission: `Solidity.Frontend.constVal` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:985`) — constant folding at import
  - lowering: `Solidity.RawExpr.constRat?` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:457`) — exact rational folding in the elaborator
  - lowering: `Solidity.mobileTy` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1298`) — mobile literal type selection
  - no existing anchor: source, backend, evm, theorem
  - missing: Rational remainder, signed bit ops, arithmetic >> on literals refused
  - missing: No theorem relating folding to solc's rational semantics

- **`featureDetection`** (model/partial)
  - admission: `Solidity.Frontend.Admission.scan` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:425`) — whole-AST feature scan
  - admission: `Solidity.Frontend.Admission.declarationClosure` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:403`) — features from reachable declarations
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — per-node feature table, unknown nodes rejected
  - admission: `Solidity.Frontend.Admission.builtinFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:87`) — features of builtin uses
  - no existing anchor: source, theorem
  - missing: No theorem that scan covers initializers/modifiers/inherited bodies/specs
  - missing: Payment dispatch via inherited receive/fallback still refused

- **`nonpayableEntry`** (model/partial)
  - source: `Solidity.ContractWorld.World.enter` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:134`) — nonpayable/static entry refuses nonzero value
  - admission: `Solidity.Frontend.obligation` (Solidity.Frontend.Problems, `Solidity/Frontend/Problems.lean:140`) — msg.value = 0 premise for nonpayable
  - source: `Solidity.nonpayable_of_within'` (Solidity.Semantics.RunFrame, `Solidity/Semantics/RunFrame.lean:208`) — frame lemma for nonpayable mutability
  - evm: `Solidity.Evm.External.callvalue_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:114`) — CALLVALUE agrees with external EVM
  - no existing anchor: lowering, backend, theorem
  - missing: No compiled dispatcher callvalue check (R04)
  - missing: Single-contract Prog runs treat value refusal only as a premise

- **`panicCodes`** (model/partial)
  - source: `Solidity.Semantics.encodePanic` (Solidity.RevertBytes, `Solidity/RevertBytes.lean:54`) — Panic(uint256) payload encoding
  - source: `Solidity.TRun.selfPanicCode` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:896`) — panic code data in self-call frames
  - theorem: `Solidity.Semantics.decodeError_encodePanic` (Solidity.Calculus.SoundCatch, `Solidity/Calculus/SoundCatch.lean:28`) — panic payload decoding round-trips
  - source: `Solidity.Prog.run_noPanic` (Solidity.Semantics.NoPanic, `Solidity/Semantics/NoPanic.lean:544`) — assert-free programs never panic
  - no existing anchor: admission, lowering, backend, evm
  - missing: Outside self frames, 0x11/0x12/0x31/0x32 collapse to .revert (solc-alignment)
  - missing: Compiler erases panic: failing assert is a plain revert (R37)
  - missing: 0x41 array/memory panics absent (R24/R25)

- **`referenceCopyRules`** (model/partial)
  - source: `Solidity.FixedCopy` (Solidity.AST, `Solidity/AST.lean:90`) — fixed-array copy compatibility evidence
  - lowering: `Solidity.checkStorageCopy` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:511`) — checks allowed storage copy location pairs
  - source: `Solidity.MVal.copyMToSt` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:446`) — memory-to-storage deep copy
  - theorem: `Solidity.assignFromMemStep_sound` (Solidity.Calculus.SoundStore, `Solidity/Calculus/SoundStore.lean:360`) — memory-to-storage assignment rule sound
  - no existing anchor: admission, backend, evm
  - missing: Byte-width widening in snapshot copies refused (aggregates.md)
  - missing: Compiler excludes copyMem/fixedCopy/fixedCopyMem (R19/R20)

- **`revertPayloads`** (model/partial)
  - source: `Solidity.TRun.revertData` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:982`) — revert with computed byte data
  - source: `Solidity.Semantics.encodeError` (Solidity.RevertBytes, `Solidity/RevertBytes.lean:50`) — Error(string) payload encoding
  - lowering: `Solidity.revertErrParts` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1000`) — custom-error argument encoding
  - theorem: `Solidity.Stmt.sound_catchData` (Solidity.Calculus.SoundCatch, `Solidity/Calculus/SoundCatch.lean:278`) — catch-with-data rule sound
  - no existing anchor: admission, backend, evm
  - missing: revertData/catchData excluded from compiler (R07); Out.revert carries no bytes (R37)
  - missing: Computed-data proofs limited by current modalities

- **`rollback`** (model/partial)
  - source: `Solidity.TRun.tryCall` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:911`) — try/catch frame boundary with rollback
  - source: `Solidity.ContractWorld.atomic_failure` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:387`) — failed operation restores the world
  - source: `Solidity.Transient.Program.attempt_rollback` (Solidity.Semantics.Transient, `Solidity/Semantics/Transient.lean:204`) — caught failure rolls back transient cells
  - source: `Solidity.ContractWorld.World.transact_failure` (Solidity.Semantics.TransientWorld, `Solidity/Semantics/TransientWorld.lean:65`) — transaction failure rolls back fully
  - no existing anchor: admission, lowering, backend, evm, theorem
  - missing: No compiled try/catch, so no EVM-level rollback theorem (R07)
  - missing: Rollback of returndata/outputs not observed (R41)

- **`staticCallRestriction`** (abstract/partial)
  - source: `Solidity.ContractWorld.Context.isStatic` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:103`) — static call context flag
  - source: `Solidity.Transient.Program.static_preserves` (Solidity.Semantics.Transient, `Solidity/Semantics/Transient.lean:222`) — static frames preserve transient state
  - lowering: `Solidity.roStmt` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:696`) — view/pure write checking in elaborator
  - no existing anchor: admission, backend, evm, theorem
  - missing: No transitive static enforcement for arbitrary external callees
  - missing: Static-context payments/writes not in compiler (external calls excluded, R07)

- **`termination`** (model/partial)
  - source: `Solidity.Stmt.loop_terminates_of_wellFounded` (Solidity.Semantics.Termination, `Solidity/Semantics/Termination.lean:82`) — loop termination from well-founded measure
  - source: `Solidity.Prog.runF_approx` (Solidity.Semantics.RunFuel, `Solidity/Semantics/RunFuel.lean:449`) — fuel evaluator approximates semantic run
  - backend: `Solidity.Evm.compile_terminates_iff` (SolidityBridge.Evm, `Bridge/SolidityBridge/Evm.lean:171`) — compiled code terminates iff source does
  - theorem: `Solidity.TLoop.run_correct_of_wellFounded_on` (SolidityBridge.LoopFixpoint, `Bridge/SolidityBridge/LoopFixpoint.lean:65`) — loop fixpoint correctness under well-foundedness
  - no existing anchor: admission, lowering, evm
  - missing: Divergence matched classically to .fault; no gas-indexed prefixes (R38)
  - missing: Recursion depth fixed fuel 1024 (R08); exhausted never in compiler theorem (R39)

- **`typeValidation`** (model/partial)
  - admission: `Solidity.Frontend.Source.validateSettings` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:170`) — pinned compiler/settings validation
  - admission: `Solidity.Frontend.Source.read` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:204`) — reads validated compiler output with provenance
  - admission: `Solidity.Frontend.Source.checkTree` (Solidity.Frontend.SourceUnits, `Solidity/Frontend/SourceUnits.lean:31`) — checks compilation unit tree shape
  - admission: `Solidity.Frontend.Source.ScopeScan.certify` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:314`) — certifies scan against compiler code
  - no existing anchor: source, theorem
  - missing: Provenance records solc analysis but does not authenticate it (source-admission.md)
  - missing: No theorem that admission implies layout side conditions (R15/R16)

- **`uncheckedArithmetic`** (model/partial)
  - source: `Solidity.OFMode` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:138`) — lexical checked/unchecked mode
  - lowering: `Solidity.Prog.ignoreOF` (Solidity.Syntax.Checked, `Solidity/Syntax/Checked.lean:382`) — unchecked blocks skip overflow guards
  - lowering: `Solidity.uncheckStmts` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:707`) — lowers unchecked statement blocks
  - theorem: `Solidity.Bridge.Arith.narrowWrap_uint` (SolidityBridge.Arith.Lowering, `Bridge/SolidityBridge/Arith/Lowering.lean:74`) — narrow wrapping lowering correct
  - no existing anchor: admission, backend, evm
  - missing: Signed unchecked lowered via uint casts; signed bitwise not compiled (R12)
  - missing: No theorem that callees keep their own lexical mode

- **`worldAssumptions`** (abstract/partial)
  - theorem: `Solidity.Bridge.Adversary.holdsC_iff_all_callees` (SolidityBridge.Adversary, `Bridge/SolidityBridge/Adversary.lean:250`) — properties hold for all callee interpretations
  - theorem: `Solidity.Main.callback_soundness` (Solidity.Theorems, `Solidity/Theorems.lean:226`) — soundness under explicit callback invariant
  - source: `Solidity.ContractWorld.reachable_invariant` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:452`) — multi-contract world invariant over reachable states
  - no existing anchor: admission, lowering, backend, evm
  - missing: Not approved: the premise must be replaced by the callee semantics of D02/D12, not discharged as stated
  - missing: Compiler world is balances only; recipient code not run (R33)
  - missing: msg.sender != this premise not imposed (solc-alignment)

#### statements

- **`blocks`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — Block node tagged .blocks
  - source: `Solidity.TRun.block` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:957`) — block scope; locals dropped on exit
  - backend: `Solidity.Evm.block_sim` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:174`) — core compiler block simulation
  - theorem: `Solidity.sound_block` (Solidity.Calculus.SoundControl, `Solidity/Calculus/SoundControl.lean:456`) — calculus block rule sound
  - no existing anchor: lowering, evm
  - missing: Blocks that mix core and memory constructs compile on neither path (R01/R02)
  - missing: No lowering-correctness theorem for the solc-JSON to sol text step (Frontend.block) or for shadowing renames
  - missing: EVM side is the word-level Machine only, not bytecode (R05)

- **`breakStatement`** (model/present)
  - lowering: `Solidity.Abrupt` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:341`) — brk/cnt/ret abrupt kinds
  - lowering: `Solidity.LoopFlags` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:352`) — fresh per-loop break flag
  - theorem: `Solidity.breakTest_loopBreak` (Solidity.Calculus.SoundLoops, `Solidity/Calculus/SoundLoops.lean:250`) — break-flag condition test
  - theorem: `Solidity.Premise.sound_whileInvBoxB` (Solidity.Calculus.SoundLoops, `Solidity/Calculus/SoundLoops.lean:264`) — invariant rule for break-lowered loops
  - no existing anchor: source, admission, backend, evm
  - missing: No theorem that the flag encoding exits only the innermost loop and skips its condition/post
  - missing: No native break at source, backend or EVM; exactness rests on lowering

- **`canonicalRethrow`** (abstract/partial)
  - lowering: `Solidity.Frontend.memoryRethrow?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2237`) — only whole-buffer revert(add(p,32),mload(p))
  - source: `Solidity.RevPart` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:385`) — RevPart.mem raw buffer payload
  - source: `Solidity.RevPart.evalT_mem` (Solidity.Semantics.RevertMemory, `Solidity/Semantics/RevertMemory.lean:17`) — memory payload evaluation
  - source: `Solidity.TRun.catchBytes_self_data` (Solidity.Semantics.RevertMemory, `Solidity/Semantics/RevertMemory.lean:67`) — bytes transported to catch
  - no existing anchor: admission, backend, evm, theorem
  - missing: Backend/EVM refuse revertData; raw bytes unobservable (R07/R37)
  - missing: Machine memory is word-addressed, so the byte-level revert(ptr,len) is not modelled (R31)

- **`catchClauses`** (model/partial)
  - source: `Solidity.TRun.catchData` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:1054`) — catch binds reason/raw bytes
  - source: `Solidity.CatchKind.decode` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:1029`) — Error(string) decode vs raw
  - theorem: `Solidity.Stmt.sound_catchData` (Solidity.Calculus.SoundCatch, `Solidity/Calculus/SoundCatch.lean:278`) — catch-data rule soundness
  - source: `Solidity.TRun.catchData_self_data` (Solidity.Semantics.RevertMemory, `Solidity/Semantics/RevertMemory.lean:83`) — self-call bytes reach typed catch
  - no existing anchor: admission, lowering, backend, evm
  - missing: Non-self catch data comes from the oracle table; malformed-payload dispatch only for Error/Panic/raw kinds
  - missing: Typed custom-error catches unsupported; compiler refuses catchData (R07)

- **`continueStatement`** (model/partial)
  - lowering: `Solidity.Abrupt` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:341`) — cnt flag kind
  - lowering: `Solidity.lowerLoop` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:483`) — continue guards rest; for-post kept
  - theorem: `Solidity.Stmt.sound_loop` (Solidity.Calculus.SoundLoops, `Solidity/Calculus/SoundLoops.lean:555`) — applies after lowering
  - no existing anchor: source, admission, backend, evm
  - missing: No proof continue reaches the right post/condition for for and do-while
  - missing: Effectful while conditions are re-run as head statements; that routing is unverified

- **`doWhileStatement`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — DoWhileStatement tagged
  - lowering: `Solidity.lowerLoop` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:483`) — do-while to while via a first flag
  - source: `Solidity.Stmt.run_loop` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:1361`) — semantics only via the lowered loop
  - theorem: `Solidity.Stmt.sound_loop` (Solidity.Calculus.SoundLoops, `Solidity/Calculus/SoundLoops.lean:555`) — lowered loop rule
  - no existing anchor: backend, evm
  - missing: Stmt has no native do-while; body-first execution and continue-to-condition rest on the unproved lowering
  - missing: Inherits R21/R22/R38 loop restrictions

- **`emitStatement`** (model/partial)
  - lowering: `Solidity.Frontend.stmt1` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2292`) — resolved positional emit; named args refused
  - lowering: `Solidity.eagerArgsWith` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:2114`) — operands evaluated in order, log dropped
  - regression: `Solidity.Examples.Tactics.CallExceptions.event_argument_panics` (Solidity.Examples.Tactics.CallExceptions, `Solidity/Examples/Tactics/CallExceptions.lean:49`) — erased event argument still panics
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: Logs not observable anywhere (no LOG at source or Machine); erasure valid only for log-blind properties
  - missing: Named event arguments and qualified event names refused
  - missing: No general erasure-soundness theorem

- **`expressionStatements`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — ExpressionStatement tagged
  - lowering: `Solidity.Frontend.stmt1` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2292`) — ExpressionStatement printed; prefix captures hoisted
  - lowering: `Solidity.elabStmt1With` (Solidity.Syntax.Elab.Arms, `Solidity/Syntax/Elab/Arms.lean:1629`) — statement elaboration incl. discarded calls
  - backend: `Solidity.Evm.stmt_sim` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:985`) — per-statement simulation for admitted forms
  - no existing anchor: source, evm, theorem
  - missing: Bare `r.send(a);` with result discarded is not read (RawStmt.send docstring)
  - missing: No theorem that hoisting keeps every effect/failure of a discarded value
  - missing: Call or memory effects in expression statements often fall outside the compiler fragment (R09, R29)

- **`forStatement`** (model/partial)
  - lowering: `Solidity.Frontend.loopSpec` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2660`) — ForStatement with loop spec import
  - lowering: `Solidity.lowerLoop` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:483`) — for to while; continue runs post
  - backend: `Solidity.Evm.loop_sim` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:296`) — after lowering, compiled as core loop
  - theorem: `Solidity.Stmt.sound_loop` (Solidity.Calculus.SoundLoops, `Solidity/Calculus/SoundLoops.lean:555`) — applies to lowered while
  - no existing anchor: source, admission, evm
  - missing: No proof that omitted clauses, init scope and continue-through-post survive lowerLoop
  - missing: Same R21/R22 restrictions: memory or paying for-loops (e.g. transfer in body) not compiled

- **`ifStatement`** (model/present)
  - lowering: `Solidity.Frontend.stmt1` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2292`) — IfStatement to sol ite
  - source: `Solidity.TRun.ite` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:827`) — evaluates condition once, runs one branch
  - backend: `Solidity.Evm.ite_sim` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:127`) — branch simulation
  - theorem: `Solidity.iteStep_sound` (Solidity.Calculus.SoundControl, `Solidity/Calculus/SoundControl.lean:333`) — if rule soundness
  - no existing anchor: admission, evm
  - missing: Branches are joined with fragment meet; a fragile alias is forgotten after pop/delete in a branch (R36)
  - missing: EVM link uses structured relative jumps, not absolute bytecode jumps (R23)

- **`returnStatement`** (model/partial)
  - lowering: `Solidity.lowerReturns` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:287`) — early returns inlined into guarded code
  - lowering: `Solidity.wrapMods` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:648`) — modifier continuation around body
  - source: `Solidity.CallRet.leaveT` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:552`) — returned values copied to the caller frame
  - backend: `Solidity.Evm.CallRetIn` (Solidity.Evm.Compile, `Solidity/Evm/Compile.lean:153`) — only none/val return shapes compile
  - no existing anchor: admission, evm, theorem
  - missing: Tuple/reference returns not compiled (R09); no return values or returndata observed at EVM (R41)
  - missing: No theorem for lowerReturns/wrapMods frame isolation

- **`revertStatement`** (model/partial)
  - lowering: `Solidity.revertErrParts` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:1000`) — custom error selector/word parts
  - source: `Solidity.TRun.revertData` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:982`) — revert with byte payload
  - theorem: `Solidity.sound_revertData` (Solidity.Calculus.SoundArms, `Solidity/Calculus/SoundArms.lean:1369`) — revertData rule soundness
  - regression: `Solidity.Examples.Tactics.CallExceptions.revert_argument_panics` (Solidity.Examples.Tactics.CallExceptions, `Solidity/Examples/Tactics/CallExceptions.lean:44`) — operands evaluated before revert
  - no existing anchor: admission, backend, evm
  - missing: Revert data erased at backend: Out.revert has no bytes; revertData refused (R07, R37)
  - missing: Exact bytes retained only in self frames or with retainFailureData; otherwise a plain revert

- **`tryStatement`** (abstract/partial)
  - lowering: `Solidity.Frontend.stmt1` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2292`) — TryStatement import
  - source: `Solidity.TRun.tryCall` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:911`) — outcome table; self frame variant
  - theorem: `Solidity.Stmt.sound_tryCall` (Solidity.Calculus.SoundCalls, `Solidity/Calculus/SoundCalls.lean:1373`) — try rule soundness
  - backend: `Solidity.Evm.inFrag_tryCall` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:945`) — compiler refuses tryCall (R07)
  - no existing anchor: admission, evm
  - missing: Backend and EVM refuse try entirely (R07)
  - missing: Typed contract creation try only through ContractWorld factory fragments, not Stmt
  - missing: Callback catches and external aggregate return decoding remain (calls-exceptions Left)

- **`uncheckedBlock`** (model/partial)
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — UncheckedBlock tagged uncheckedBlock/uncheckedArithmetic
  - lowering: `Solidity.uncheckStmts` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:707`) — + - * ** to wrapping ops; callees stay checked
  - backend: `Solidity.Evm.binInFrag` (Solidity.Evm.Layout, `Solidity/Evm/Layout.lean:412`) — addW/subW/mulW/powW compiled at uint only
  - regression: `Solidity.Examples.Tactics.Checked.uncheckedWrap` (Solidity.Examples.Tactics.Checked, `Solidity/Examples/Tactics/Checked.lean:75`) — regression example only
  - no existing anchor: source, evm, theorem
  - missing: No general theorem that uncheckStmts keeps division/index checks and leaves callees checked
  - missing: Signed unchecked goes through uint wrapping and casts; signed bitwise ops refused by compiler (R12)

- **`variableDeclarations`** (model/partial)
  - lowering: `Solidity.Frontend.declText` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2209`) — solc VariableDeclaration to sol text
  - source: `Solidity.TRun.declLocal` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:687`) — declLocal with default/initializer
  - backend: `Solidity.Evm.declLocal_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:229`) — core local declaration simulation
  - theorem: `Solidity.sound_localValueDeclInitDrop` (Solidity.Calculus.SoundControl, `Solidity/Calculus/SoundControl.lean:424`) — declaration-with-initializer rule sound
  - no existing anchor: admission, evm
  - missing: Unset storage aliases are dead and unreadable (R16); reference-element/nested memory declarations off the memory path (R28)
  - missing: Tuple declarations (elabTuple) and memory declarations do not compile on the core path (declMem => none)
  - missing: No proof that declaration identity/initializer capture order survives import lowering

- **`whileStatement`** (model/partial)
  - lowering: `Solidity.lowerLoop` (Solidity.Syntax.Elab.Lower, `Solidity/Syntax/Elab/Lower.lean:483`) — break/continue/return to flags, to RawStmt.loop
  - source: `Solidity.TRun.loop` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:951`) — classical while run, divergence possible
  - backend: `Solidity.Evm.loop_sim` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:296`) — loop simulation; divergence maps to fault
  - theorem: `Solidity.Stmt.sound_loop` (Solidity.Calculus.SoundLoops, `Solidity/Calculus/SoundLoops.lean:555`) — loop rule soundness (invariant/variant)
  - no existing anchor: admission, evm
  - missing: Loop bodies that push, pay, pop or change fragment flags are rejected (R21); no loops on memory path (R22)
  - missing: Divergence is matched classically against machine fault; no gas-bounded prefix theorem (R38)
  - missing: No correctness theorem for the lowerLoop flag encoding

#### storage

- **`arrayLength`** (model/partial)
  - source: `Solidity.Storage.len` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:908`) — exact storage array length
  - source: `Solidity.Heap.len` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:242`) — memory array length
  - backend: `Solidity.Evm.Sto.len_eq` (Solidity.Evm.StorageLemmas, `Solidity/Evm/StorageLemmas.lean:188`) — compiled length read agrees
  - admission: `Solidity.Frontend.solcArrayLength?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:342`) — static lengths from solc metadata
  - no existing anchor: lowering, evm, theorem
  - missing: Length bound 2^256 instead of 2^64 (R24)
  - missing: Calldata .length only through lowered slice views

- **`arrayPop`** (model/partial)
  - source: `Solidity.Storage.pop` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:961`) — fail on empty, shorten, clear element
  - backend: `Solidity.Evm.pop_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:826`) — compiled pop simulates the source
  - theorem: `Solidity.popStep_sound` (Solidity.Calculus.SoundStore, `Solidity/Calculus/SoundStore.lean:566`) — calculus pop rule sound
  - no existing anchor: admission, lowering, evm
  - missing: Empty pop is .revert, not Panic 0x31 (solc-alignment)
  - missing: pop inside loops refused (R21); aliases dropped after pop (R36)

- **`arrayPush`** (model/partial)
  - source: `Solidity.Storage.push` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:923`) — grow length and initialize the new element
  - backend: `Solidity.Evm.push_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:641`) — compiled push simulates the source
  - theorem: `Solidity.pushStep_sound` (Solidity.Calculus.SoundStore, `Solidity/Calculus/SoundStore.lean:504`) — calculus push rule sound
  - no existing anchor: admission, lowering, evm
  - missing: Compiler admits push() only of primitives, push(v) of static elems (R18)
  - missing: Pushes of dynamic/memory values and pushes inside loops refused (R18/R21)
  - missing: push of a struct over a recycled slot drops shadow data (solc-alignment)

- **`arrayPushReference`** (model/partial)
  - source: `Solidity.Storage.pushPlace` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:934`) — append default and return its storage place
  - source: `Solidity.Storage.push_of_pushPlace` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:955`) — pushPlace agrees with push
  - theorem: `Solidity.sound_pushReferenceCapture` (Solidity.Calculus.SoundStore, `Solidity/Calculus/SoundStore.lean:452`) — calculus rule for pushed reference capture sound
  - no existing anchor: admission, lowering, backend, evm
  - missing: x = arr.push(), arr.push() += 1, T storage p = arr.push() refused by compiler (R18)

- **`danglingReferences`** (model/partial)
  - source: `Solidity.SVal.findLive` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:122`) — live-element lookup versus shadow slots
  - theorem: `Solidity.dangling_slot_reachable` (Solidity.Typing.Constructibility, `Solidity/Typing/Constructibility.lean:1280`) — dangling post-pop slot state is reachable
  - backend: `Solidity.Evm.Frag.dropFragile` (Solidity.Evm.Compile, `Solidity/Evm/Compile.lean:87`) — compiler forgets fragile aliases at shrink
  - no existing anchor: admission, lowering, evm
  - missing: Compiler rejects alias use after pop/delete rather than modelling it (R36)
  - missing: Scope decision Q2 on dangling behaviour open (g04 section 6)

- **`deleteMappingTails`** (model/partial)
  - source: `Solidity.Storage.delete` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:972`) — delete keeps mapping entries in place
  - source: `Solidity.Storage.CleanTail` (Solidity.Typing.CleanTail, `Solidity/Typing/CleanTail.lean:74`) — explicit clean-tail predicate on storage
  - theorem: `Solidity.Prog.run_cleanTail` (Solidity.Typing.CleanTailRun, `Solidity/Typing/CleanTailRun.lean:1777`) — runs preserve clean tails
  - no existing anchor: admission, lowering, backend, evm
  - missing: Compiled delete covered only for its fragment; pop/delete in loops refused (R21)
  - missing: Dirty-tail semantics only via the clean/arbitrary tail mode, no compiler link

- **`logicalStorageBase`** (model/partial)
  - admission: `Solidity.Frontend.Admission.validateNode` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:264`) — validates StorageLayoutSpecifier base expressions
  - admission: `Solidity.Frontend.Admission.nodeFeatures` (Solidity.Frontend.SolcJson.Admission, `Solidity/Frontend/SolcJson/Admission.lean:116`) — maps layout specifier to logicalStorageBase feature
  - source: `Solidity.Storage.RegionRoot.persistent_write` (Solidity.Semantics.Storage.Anon, `Solidity/Semantics/Storage/Anon.lean:425`) — persistent writes leave the transient region
  - source: `Solidity.ERC7201.root_aligned` (Solidity.ERC7201, `Solidity/ERC7201.lean:31`) — ERC-7201 namespace root alignment
  - no existing anchor: lowering, backend, evm, theorem
  - missing: Base has no numeric slot effect; raw slots, offsets, packing excluded
  - missing: No compiler theorem relating a base to EVM slot numbers (R34)

- **`memoryAliasing`** (model/partial)
  - source: `Solidity.State.copyStToM` (Solidity.Semantics.State, `Solidity/Semantics/State.lean:173`) — storage-to-memory creates fresh objects
  - source: `Solidity.MVal.copyAt` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:419`) — memory copy boundaries
  - theorem: `Solidity.rebindMemStep_sound` (Solidity.Calculus.SoundMem, `Solidity/Calculus/SoundMem.lean:56`) — memory rebinding rule sound
  - backend: `Solidity.Evm.Memory.copiedStruct_fresh` (Solidity.Evm.MemoryStructCopy, `Solidity/Evm/MemoryStructCopy.lean:122`) — compiled struct copy allocates fresh object
  - no existing anchor: admission, lowering, evm
  - missing: Deep memory→memory and storage-array→memory copies not compiled (R20)
  - missing: Overlapping heap objects excluded by StateRepr premises (R30)
  - missing: External ABI boundary copies unmodelled at compiler level (R04)

- **`storageAliasing`** (model/partial)
  - source: `Solidity.TRun.rebind` (Solidity.Semantics.Run, `Solidity/Semantics/Run.lean:680`) — rebinding a storage reference, distinct from writes
  - source: `Solidity.SVal.findM_saveM_diverges` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:1078`) — writes to diverging paths do not interfere
  - backend: `Solidity.Evm.bindFl` (Solidity.Evm.Compile, `Solidity/Evm/Compile.lean:162`) — alias liveness flags in the compiler
  - no existing anchor: admission, lowering, evm, theorem
  - missing: Storage reference arguments to internal calls refused (R09)
  - missing: Aliases through array indices forgotten after pop/delete (R36)

- **`storageCopy`** (model/partial)
  - source: `Solidity.SVal.overlay` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:498`) — deep copy keeping mapping members in place
  - backend: `Solidity.Evm.copy_sim` (Solidity.Evm.Stmt, `Solidity/Evm/Stmt.lean:593`) — compiled static storage copy simulates source
  - theorem: `Solidity.copyStep_sound` (Solidity.Calculus.SoundStore, `Solidity/Calculus/SoundStore.lean:91`) — calculus copy rule sound
  - source: `Solidity.TypeGraph.Value.overlay_tail` (Solidity.Semantics.RecursiveStorage.Copy, `Solidity/Semantics/RecursiveStorage/Copy.lean:148`) — graph copy tail cleanup
  - no existing anchor: admission, lowering, evm
  - missing: Compiler copies only static types; dynamic arrays/bytes/string refused (R17)
  - missing: Memory→storage and fixed-array copies excluded from core path (R19)

- **`transientState`** (model/partial)
  - source: `Solidity.Storage.RegionRoot.disjoint` (Solidity.Semantics.Storage.Anon, `Solidity/Semantics/Storage/Anon.lean:417`) — persistent/transient roots disjoint
  - source: `Solidity.Transient.Program.attempt_rollback` (Solidity.Semantics.Transient, `Solidity/Semantics/Transient.lean:204`) — failure rolls back the transient product
  - source: `Solidity.ContractWorld.World.resetTransient_persistent` (Solidity.Semantics.TransientWorld, `Solidity/Semantics/TransientWorld.lean:107`) — transaction reset keeps persistent storage
  - admission: `Solidity.Frontend.elabSolcWorldFactory` (Solidity.Frontend.WorldImport, `Solidity/Frontend/WorldImport.lean:245`) — closed factory targets with transient roots
  - no existing anchor: lowering, backend, evm, theorem
  - missing: General source-world statement lowering and transient factory owners unsupported
  - missing: Physical transient layout, raw tload/tstore absent; no compiler support

#### types

- **`addressTypes`** (model/partial)
  - source: `Solidity.ContractWorld.Address` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:28`) — logical address domain in the contract world
  - source: `Solidity.ContractWorld.Address.ofWord?` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:31`) — partial conversion from words to addresses
  - lowering: `Solidity.addressRows` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:544`) — address/address payable erased to uint rows
  - evm: `Solidity.Evm.External.address_upstream` (SolidityBridge.ExternalEvm.Environment, `Bridge/SolidityBridge/ExternalEvm/Environment.lean:90`) — ADDRESS opcode agrees with the external EVM
  - no existing anchor: admission, backend, theorem
  - missing: The machine keeps addresses as 256-bit words, not 160-bit (R27)
  - missing: No proof that payable-conversion rules are validated before erasure

- **`boolType`** (model/partial)
  - source: `Solidity.PrimTy` (Solidity.AST, `Solidity/AST.lean:31`) — bool is a distinct primitive sort beside uint/int
  - source: `Solidity.BinOp.evalBool` (Solidity.Semantics.Ops, `Solidity/Semantics/Ops.lean:102`) — typed Boolean operator evaluation
  - backend: `Solidity.Evm.bword` (Solidity.Evm.Machine, `Solidity/Evm/Machine.lean:180`) — Boolean-to-word encoding on the abstract machine
  - evm: `Solidity.Evm.External.decode_bool` (SolidityBridge.ExternalEvm.WordOps, `Bridge/SolidityBridge/ExternalEvm/WordOps.lean:6`) — word decoding of Booleans agrees with the external EVM
  - no existing anchor: admission, lowering, theorem
  - missing: No end-to-end theorem tying ABI bool decoding (non-0/1 words) to a revert at entry
  - missing: Bool storage packing is not modelled: words are symbolic slots (R34)

- **`calldataLocation`** (model/partial)
  - lowering: `Solidity.calldataCheck` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:743`) — enforces immutability of calldata parameters
  - lowering: `Solidity.SliceView` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:882`) — typed calldata slice views with bounds
  - lowering: `Solidity.FunDecl.calldataParams` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:660`) — identifies calldata parameters
  - lowering: `Solidity.RawExpr.calldataPlace` (Solidity.Syntax.Elab.Context, `Solidity/Syntax/Elab/Context.lean:918`) — calldata place resolution
  - no existing anchor: source, admission, backend, evm, theorem
  - missing: No intrinsic calldata location in Scoped/State; views are lowered away
  - missing: Calldata→memory copies out of memory compiler (R20)
  - missing: Reference-element slices, writable whole-calldata copies left (aggregates.md)

- **`dynamicArrays`** (model/partial)
  - source: `Solidity.Storage.checkIndex` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:902`) — bounds check against live length
  - source: `Solidity.Heap.len` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:242`) — memory array length
  - backend: `Solidity.Evm.Sto.checkIndex_dyn` (Solidity.Evm.StorageLemmas, `Solidity/Evm/StorageLemmas.lean:170`) — compiled dynamic bounds check agrees
  - backend: `Solidity.Evm.Memory.readArray_correct` (Solidity.Evm.Memory, `Solidity/Evm/Memory.lean:102`) — memory array read correctness
  - no existing anchor: admission, lowering, evm, theorem
  - missing: Lengths bounded by 2^256 not 2^64, no Panic 0x41 (R24)
  - missing: Reference-element memory arrays outside the memory compiler (R28)
  - missing: No loops on the memory path (R22)

- **`dynamicBytesType`** (model/partial)
  - lowering: `Solidity.dynBytesTy` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:541`) — bytes/string mapped to a byte-element array
  - source: `Solidity.bytesR` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:379`) — intrinsic byte-array reference type
  - source: `Solidity.TRun.litBytesT_alloc` (Solidity.Semantics.AllocBytes, `Solidity/Semantics/AllocBytes.lean:254`) — byte-literal allocation run lemma
  - lowering: `Solidity.dynamicBytesExpr` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1016`) — elaborates dynamic bytes expressions
  - no existing anchor: admission, backend, evm, theorem
  - missing: Storage copies of dynamic bytes are refused by the compiler (R17)
  - missing: No byte-addressed memory or calldata representation (R31)
  - missing: Packed short/long storage encoding not modelled

- **`enumTypes`** (model/partial)
  - lowering: `Solidity.enumRows` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:548`) — enum members as bounded uint rows
  - lowering: `Solidity.enumCapture` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:2016`) — conversion range check, Panic 0x21 data in self frames
  - admission: `Solidity.Frontend.resolveSpecEnums` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:681`) — enum values resolved in specifications
  - no existing anchor: source, backend, evm, theorem
  - missing: Composite ABI inputs containing enums remain refused (source-admission.md)
  - missing: Outside self-call frames enum failure is plain revert, not Panic 0x21

- **`externalFunctionTypes`** (abstract/partial)
  - admission: `Solidity.Frontend.externalFunctionType` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:301`) — imports external function types
  - lowering: `Solidity.fnExternalValue` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:77`) — address plus selector external function values
  - source: `Solidity.ExtCall` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:305`) — explicit typed external-call relation
  - theorem: `Solidity.Main.callback_soundness` (Solidity.Theorems, `Solidity/Theorems.lean:226`) — calculus sound for external calls under invariant
  - no existing anchor: backend, evm
  - missing: tryCall/external calls excluded from the compiler (R07)
  - missing: External calls with reference arguments left (aggregates.md)

- **`fixedArrays`** (model/partial)
  - source: `Solidity.FixedCopy` (Solidity.AST, `Solidity/AST.lean:90`) — fixed-to-dynamic/fixed copy compatibility evidence
  - admission: `Solidity.Frontend.staticCompilerLength_agrees` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:1254`) — constant length evaluation agrees with solc metadata
  - backend: `Solidity.Evm.size_fixed` (Solidity.Evm.Layout, `Solidity/Evm/Layout.lean:145`) — fixed-array layout size
  - backend: `Solidity.Evm.Sto.checkIndex_fixed` (Solidity.Evm.StorageLemmas, `Solidity/Evm/StorageLemmas.lean:179`) — compiled fixed bounds check agrees
  - no existing anchor: lowering, evm, theorem
  - missing: fixedCopy sources excluded from the core compiler (R19)
  - missing: No fixed memory arrays in the memory compiler (R28)

- **`fixedBytesTypes`** (model/partial)
  - lowering: `Solidity.bytesTy?` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:533`) — bytesN recognized and erased to a uint width
  - lowering: `Solidity.valueRows?` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:554`) — primitive-shape rows for value-like types
  - admission: `Solidity.Frontend.tyOf` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:444`) — solc type strings mapped to model types
  - no existing anchor: source, backend, evm, theorem
  - missing: bytesN is right-aligned, unlike solc's left alignment (R13, semantic-gaps)
  - missing: No semantics or theorem for bytesN indexing, padding or bitwise ops at bytesN

- **`fixedPoint`** (model/missing) — full fixed-point support beyond pinned solc, in scope by decision; the manifest still scopes it `upstream`
  - no existing anchor: source, admission, lowering, backend, evm, theorem
  - missing: no lexer, type, semantics, lowering or compiler support (decision D07)
  - missing: until the manifest scope changes, admission must still refuse it as `upstream`
  - missing: no reference semantics beyond solc 0.8.38's acceptance boundary
  - missing: manifest scope is still `upstream`

- **`integerTypes`** (model/partial)
  - admission: `Solidity.Frontend.narrowShape` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:486`) — imports nested narrow-width shapes from solc types
  - lowering: `Solidity.narrowTy?` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:498`) — narrow widths carried by the elaborator, erased to uint/int
  - theorem: `Solidity.Bridge.Arith.narrowCheck_full` (SolidityBridge.Arith.Lowering, `Bridge/SolidityBridge/Arith/Lowering.lean:176`) — checked narrow-width guard lowering is correct
  - evm: `Solidity.Evm.External.slt_step` (SolidityBridge.ExternalEvm.SignedOps, `Bridge/SolidityBridge/ExternalEvm/SignedOps.lean:42`) — signed comparison agrees with the external EVM
  - no existing anchor: source, backend
  - missing: PrimTy has only uint/int: width correctness rests entirely on lowering (R13)
  - missing: The compiler refuses signed &,|,^,>> (binInFrag, R12)

- **`internalFunctionTypes`** (model/partial)
  - lowering: `Solidity.fnTag` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:114`) — declaration-identity tags for function values
  - lowering: `Solidity.fnDispatch` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:355`) — finite dispatch table; unset value yields Panic 0x51
  - admission: `Solidity.Frontend.FiniteDispatch.inspect` (Solidity.Frontend.SolcJson.Contract, `Solidity/Frontend/SolcJson/Contract.lean:573`) — finite callee candidates for function values
  - admission: `Solidity.Frontend.storedFunctionMemberType?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:322`) — stored function member types
  - no existing anchor: source, backend, evm, theorem
  - missing: Effectful receivers of stored function members refused (source-admission.md)
  - missing: No compiler support: function values only reach Prog as inlined dispatch

- **`mappings`** (model/partial)
  - source: `Solidity.Ty.isMapping` (Solidity.AST, `Solidity/AST.lean:135`) — mapping reference type with primitive key
  - source: `Solidity.Semantics.tyHasMapping` (Solidity.AST, `Solidity/AST.lean:761`) — guards mapping-carrying copies as undefined
  - admission: `Solidity.Frontend.publicGetterPlan` (Solidity.Frontend.SolcJson.Getters, `Solidity/Frontend/SolcJson/Getters.lean:269`) — named getter components for mapping state
  - backend: `Solidity.Evm.size_mapping` (Solidity.Evm.Layout, `Solidity/Evm/Layout.lean:142`) — mapping layout occupies one root slot
  - no existing anchor: lowering, evm, theorem
  - missing: Compiler admits only uint keys; bool/int keys refused (R14)
  - missing: Slots are symbolic terms with built-in keccak injectivity (R34)

- **`memoryLocation`** (model/partial)
  - source: `Solidity.Heap.Keeps` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:154`) — heap extension preserves existing object identity
  - source: `Solidity.Heap.alloc` (Solidity.Semantics.Heap, `Solidity/Semantics/Heap.lean:144`) — fresh typed heap allocation
  - backend: `Solidity.Evm.Memory.compile_correct` (Solidity.Evm.MemoryCompile, `Solidity/Evm/MemoryCompile.lean:1257`) — memory-path compiler correctness
  - backend: `Solidity.Evm.Compiler.Compilation.correct` (Solidity.Evm.Compiler, `Solidity/Evm/Compiler.lean:562`) — unified compiler correctness, either path
  - no existing anchor: admission, lowering, evm, theorem
  - missing: Core and memory paths cannot mix in one program (R01/R02)
  - missing: Memory capacity is a premise; no 0x41 panic (R25)
  - missing: Word-addressed headerless memory, not EVM bytes (R31)

- **`recursiveTypes`** (model/missing)
  - source: `Solidity.TypeGraph.Schema.no_inline_cycle` (Solidity.TypeGraph, `Solidity/TypeGraph.lean:143`) — graph schema has no inline cycles
  - source: `Solidity.TypeGraph.Path.read_save` (Solidity.Semantics.RecursiveStorage.Paths, `Solidity/Semantics/RecursiveStorage/Paths.lean:107`) — graph storage read-after-write
  - source: `Solidity.TypeGraph.Legacy.KeyPath.observe_encode` (Solidity.Semantics.RecursiveStorage.Legacy, `Solidity/Semantics/RecursiveStorage/Legacy.lean:158`) — legacy layout encoding observationally faithful
  - source: `Solidity.TypeGraph.CopyPermit.no_mapping` (Solidity.Semantics.RecursiveStorage.Admission, `Solidity/Semantics/RecursiveStorage/Admission.lean:48`) — copy permits exclude mappings
  - no existing anchor: admission, lowering, backend, evm, theorem
  - missing: solc_import, scoped syntax, State, heap and calculus reject recursive structs
  - missing: Graph foundation not connected to the ordinary pipeline or compiler

- **`storageLocation`** (model/partial)
  - source: `Solidity.SRef` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:824`) — typed logical storage paths, no slot numbers
  - source: `Solidity.Storage.find_save_same` (Solidity.Semantics.Storage.Ops, `Solidity/Semantics/Storage/Ops.lean:1300`) — read-after-write along a logical path
  - backend: `Solidity.Evm.save_repr` (Solidity.Evm.Repr, `Solidity/Evm/Repr.lean:444`) — compiled storage write preserves representation
  - theorem: `Solidity.assignStep_sound` (Solidity.Calculus.SoundStore, `Solidity/Calculus/SoundStore.lean:237`) — calculus storage assignment rule sound
  - no existing anchor: admission, lowering, evm
  - missing: Storage reference parameters/arguments refused by the compiler (R09)
  - missing: Slot representation symbolic, not numeric (R34)

- **`stringType`** (model/partial)
  - lowering: `Solidity.stringReason?` (Solidity.Syntax.Elab.Values, `Solidity/Syntax/Elab/Values.lean:1003`) — refuses string indexing/length with a reason
  - lowering: `Solidity.dynBytesTy` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:541`) — string shares the byte-array representation
  - admission: `Solidity.Frontend.sourceType` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:279`) — imports string-typed source declarations
  - no existing anchor: source, backend, evm, theorem
  - missing: string storage copies refused by the compiler (R17, string\[\] example)
  - missing: string-keyed mappings route through hashing refused at valIn (R10/R14)

- **`structTypes`** (model/partial)
  - source: `Solidity.Semantics.structDef_rank_lt` (Solidity.AST, `Solidity/AST.lean:735`) — struct graph well-founded via rank, non-recursive
  - admission: `Solidity.Frontend.readStructs` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:520`) — imports struct declarations with identity
  - lowering: `Solidity.Contract.root_okDeep` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:468`) — contract root types deeply valid
  - backend: `Solidity.Evm.offsetIn_disjoint` (Solidity.Evm.Layout, `Solidity/Evm/Layout.lean:172`) — struct field layout offsets disjoint
  - no existing anchor: evm, theorem
  - missing: Reference-member struct construction/defaults absent from memory path (R28)
  - missing: Memory→storage struct copies excluded from core compiler (R19/R20)

- **`tupleTypes`** (model/partial)
  - admission: `Solidity.Frontend.explicitTupleAssignment` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:2199`) — imports simultaneous tuple assignment
  - lowering: `Solidity.elabTuple` (Solidity.Syntax.Elab.Stmt, `Solidity/Syntax/Elab/Stmt.lean:884`) — tuple capture order lowered to sequential stores
  - source: `Solidity.CallRet` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:269`) — multi-value call return binders
  - backend: `Solidity.Evm.CallRetIn` (Solidity.Evm.Compile, `Solidity/Evm/Compile.lean:153`) — compiler admits only none/val return shapes
  - no existing anchor: evm, theorem
  - missing: Tuple/reference returns refused by compiler (R09)
  - missing: Multiple nonlocal/effectful/duplicate tuple targets refused (aggregates.md)
  - missing: Heterogeneous reference-return tuples left

- **`valueTypes`** (model/partial)
  - admission: `Solidity.Frontend.valueTypeSupported` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:769`) — UDVT admission after solc nominal checks
  - admission: `Solidity.Frontend.operatorAlias?` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:792`) — resolves user-defined operators before erasure
  - lowering: `Solidity.Frontend.valueTypeExpr` (Solidity.Frontend.SolcJson.Body, `Solidity/Frontend/SolcJson/Body.lean:775`) — wrap/unwrap erased to primitive shape
  - no existing anchor: source, backend, evm, theorem
  - missing: Nominal UDVT element identities in aggregates left (aggregates.md)
  - missing: No theorem that erasure preserves the primitive width

### Named combinations

| combination | in-profile IDs | excluded IDs | R |
|---|---|---|---|
| `f{value:v,gas:g}(…)` | callOptions, valueOption | gasOption | R06 |
| `new C{salt:s,value:v}(…)` | callOptions, newContract, valueOption | create2Salt |  |
| byte-oriented `fallback(bytes calldata) returns (bytes memory)` | fallbackFunction | rawCalldata, rawReturndata |  |
| `emit E(args)` under a log-observing property | emitStatement, eventDeclarations | eventLog |  |
| `assembly { revert(add(d,32), mload(d)) }` vs any other assembly | canonicalRethrow | inlineAssembly | R07, R37 |
| `(bool ok,) = a.call{value:v}("")` vs `a.call(data)` | emptyDataValueCall, callOptions, valueOption | lowLevelCall, rawReturndata | R06 |
| literal `layout at` base vs physical layout | logicalStorageBase | storageLayout | R34 |
| `T transient x` vs physical transient slots | transientState | transientLayout |  |
| loops/recursion vs gas/stack exhaustion | termination, recursiveCalls | machineResources | R08, R27, R38, R39 |
| `send`/`transfer` vs exact stipend | sendTransfer | gasOption, machineResources | R32, R33 |
| `type(C).creationCode`/`runtimeCode` vs `address.code` | creationCode, runtimeCode | addressCode, addressCodehash |  |
| `block.timestamp` vs other `block.*`/`tx.*` members and hashes | blockTimestamp | blockCoinbase, blockDifficulty, blockPrevrandao, blockNumber, blockGaslimit, blockChainid, blockBasefee, blockBlobbasefee, blockSlotnum, txOrigin, txGasprice, blockhashBuiltin, blobhashBuiltin |  |
| `msg.sender`/`msg.value` vs `msg.data`/`msg.sig` | msgSender, msgValue | rawCalldata |  |
| `msg.data[4:]` (slice of raw calldata) | rangeAccess, calldataLocation | rawCalldata |  |
| `catch (bytes memory d)` vs raw low-level return bytes | catchClauses, revertPayloads | rawReturndata | R07, R37 |
| `view` external call vs low-level `staticcall` | staticCallRestriction, externalTypedCalls | lowLevelStaticcall |  |
| linked library call vs `delegatecall` | externalLibraryCalls | delegatecall |  |
| mixed core/memory programs | memoryLocation, storageLocation, whileStatement, internalCalls, sendTransfer, assertBuiltin | — | R01, R02, R03, R29 |
| whole contracts: dispatch, ABI entry, deployment and sessions | contracts, functions, abiEntryValidation, constructors | — | R04, R05, R40, R41 |
| loops whose bodies push, pop, delete or pay | whileStatement, forStatement, arrayPush, arrayPop, deleteExpression, sendTransfer | — | R21, R22, R24 |
| recursion with memory frames and reference results | recursiveCalls, memoryLocation, returnStatement, internalFunctionTypes | — | R08, R09, R26, R30 |
| storage aliases across pop/delete and pushes | storageAliasing, danglingReferences, arrayPop, arrayPushReference, deleteExpression | — | R16, R18, R36 |
| runtime-length storage copies with nested mappings | storageCopy, dynamicArrays, stringType, mappings, deleteMappingTails | — | R15, R17 |
| cross-location copies of nested aggregates | referenceCopyRules, memoryLocation, calldataLocation, storageLocation, structTypes, fixedArrays | — | R19, R20, R28, R30, R31 |
| hashed mapping keys and dynamic-array bases under the per-run hash premise | mappings, keccakBuiltin, stringType, dynamicBytesType, dynamicArrays | — | R10, R14, R15, R34, R35 |
| checked/unchecked arithmetic at every width, sign and operator | checkedArithmetic, uncheckedArithmetic, integerTypes, bitwise, shifts, compoundAssignment, panicCodes | — | R12, R13 |
| modular and hash builtins on the core path | addmodBuiltin, mulmodBuiltin, keccakBuiltin, sha256Builtin, ripemd160Builtin | — | R10 |
| own balance and payments | addressBalance, sendTransfer, msgValue, nonpayableEntry | — | R11, R32, R33 |
| try/catch over custom errors, panics and revert payloads | tryStatement, catchClauses, errorDeclarations, revertPayloads, panicCodes | — | R07, R37 |
| transient state through self-calls, callbacks and rollback | transientState, externalSelfCalls, callbackSemantics, rollback | — |  |
| divergence and finite-prefix correspondence | termination, whileStatement, recursiveCalls | — | R38, R39, R40 |
| memory allocation with capacity and `Panic(0x41)` | newMemory, dynamicArrays, panicCodes | — | R24, R25 |
| calls with storage/memory reference arguments and tuple returns | internalCalls, storageLocation, memoryLocation, tupleTypes, extensionCalls | — | R09 |
| modifiers with repeated placeholders, early returns and constructors | modifiers, modifierPlaceholder, returnStatement, constructors, inheritance | — |  |
| executable bytecode for every lowered program | contracts, functions, arithmetic, whileStatement | — | R05 |
| recursive type graphs across storage paths, copies and ABI | recursiveTypes, structTypes, mappings, dynamicArrays, storageCopy, abiEncode | — |  |
| fixed-point values in arithmetic, storage, ABI and conversions | fixedPoint, explicitConversions, storageLocation, abiEncode, abiDecode | — |  |
| structured control realized as EVM jumps | whileStatement, ifStatement, breakStatement | — | R23 |
| abstract machine vs pinned EVM resources | termination, addressTypes | — | R27 |
| getters and ABI of nested aggregates | publicGetters, mappings, structTypes, abiEncode, abiDecode | — |  |
| payable creation and failed-constructor rollback | newContract, creationTry, valueOption, constructorLifetime, rollback | — |  |

- **`f{value:v,gas:g}(…)`**
  - missing: refuse exactly the `gas` part while `{value:}` on typed calls is admitted; `ExtCall` has no value field
- **`new C{salt:s,value:v}(…)`**
  - missing: salted creation refused while `new C{value:}` is admitted; no compiled creation at all
- **byte-oriented `fallback(bytes calldata) returns (bytes memory)`**
  - missing: the parameterless fallback is admitted, the byte-oriented form refused, by a checked classification
- **`emit E(args)` under a log-observing property**
  - missing: no erasure-soundness theorem: argument effects kept, logs dropped, log-observing specs refused
- **`assembly { revert(add(d,32), mload(d)) }` vs any other assembly**
  - missing: the 20 Yul symbols of the idiom have no checked parser
  - missing: byte-level `revert(ptr, len)` needs byte memory (R31)
- **`(bool ok,) = a.call{value:v}("")` vs `a.call(data)`**
  - missing: empty-data value call is not compiled (R06); arbitrary data must be refused exactly
- **literal `layout at` base vs physical layout**
  - missing: no theorem relating a logical base to the internal representation
- **`T transient x` vs physical transient slots**
  - missing: no compiled transient state; TLOAD/TSTORE bridge absent
- **loops/recursion vs gas/stack exhaustion**
  - source: `Solidity.recDepth` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:539`) — fixed source recursion depth
  - missing: resource exhaustion must be an allowed failure (D09), not an observation; no resource-indexed theorem
- **`send`/`transfer` vs exact stipend**
  - missing: stipend-dependent recipient behaviour is over-approximated (D15, D18); `send` not compiled
- **`type(C).creationCode`/`runtimeCode` vs `address.code`**
  - missing: the artifact-table parameter (D06) is not in the contracts; no code observation of deployed accounts
- **`block.timestamp` vs other `block.*`/`tx.*` members and hashes**
  - missing: refusal is by solc member names; the checked frontend must classify each member
- **`msg.sender`/`msg.value` vs `msg.data`/`msg.sig`**
  - missing: exact member classification by the checked frontend
- **`msg.data[4:]` (slice of raw calldata)**
  - missing: typed calldata slices admitted, slices of raw calldata refused, by checked classification
- **`catch (bytes memory d)` vs raw low-level return bytes**
  - missing: caught revert bytes are not compiled (R07); returndata of other calls refused
- **`view` external call vs low-level `staticcall`**
  - missing: no static-context enforcement for arbitrary callees
- **linked library call vs `delegatecall`**
  - missing: the library call is itself a DELEGATECALL in the bytecode: the bridge must admit exactly the compiler-emitted linked form
- **mixed core/memory programs**
  - backend: `Solidity.Evm.Compiler.Compilation.correct` (Solidity.Evm.Compiler, `Solidity/Evm/Compiler.lean:562`) — unified entry, one path per program
  - missing: one compiler per whole program; a core prefix cannot feed a memory suffix
- **whole contracts: dispatch, ABI entry, deployment and sessions**
  - missing: the compiler theorems relate one program from a represented state; no contract-level statement
- **loops whose bodies push, pop, delete or pay**
  - backend: `Solidity.Evm.Examples.loop_push_rejected` (Solidity.Evm.Examples, `Solidity/Evm/Examples.lean:390`) — kernel-checked rejection of a pushing loop
  - missing: core loop bodies must not push/pay/shrink; no loops on the memory path
- **recursion with memory frames and reference results**
  - missing: inline calls, value arguments only, fixed source depth; frames in memory per D10
- **storage aliases across pop/delete and pushes**
  - backend: `Solidity.Evm.Examples.rejected` (Solidity.Evm.Examples, `Solidity/Evm/Examples.lean:354`) — kernel-checked rejections incl. dangling alias
  - missing: fragile aliases forgotten at a shrink; `T storage p = arr.push()` refused
- **runtime-length storage copies with nested mappings**
  - missing: copies only for static types; tail clearing and mapping preservation unproved for runtime lengths
- **cross-location copies of nested aggregates**
  - missing: memory path: primitive-member storage struct → memory only
- **hashed mapping keys and dynamic-array bases under the per-run hash premise**
  - missing: uint keys only; symbolic slots with global injectivity; KECCAK256 from the stack
- **checked/unchecked arithmetic at every width, sign and operator**
  - missing: signed bitwise/arithmetic `>>` refused by the compiler; width rests on lowering
- **modular and hash builtins on the core path**
  - missing: `valIn` refuses `modular` and `hash` values
- **own balance and payments**
  - backend: `Solidity.Evm.compile_net` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:1157`) — net payments on machine success
  - missing: `address(this).balance` refused; payment asymmetry; recipient code not run
- **try/catch over custom errors, panics and revert payloads**
  - missing: `tryCall`/`revertData`/`catchData` out of the compiler; revert bytes erased
- **transient state through self-calls, callbacks and rollback**
  - source: `Solidity.ContractWorld.World.resetTransient_persistent` (Solidity.Semantics.TransientWorld, `Solidity/Semantics/TransientWorld.lean:107`) — transaction reset keeps persistent storage
  - missing: no compiled transient state; sharing across frames needs compiled self-calls and callbacks (a deferred final check)
- **divergence and finite-prefix correspondence**
  - backend: `Solidity.Evm.compile_terminates_iff` (SolidityBridge.Evm, `Bridge/SolidityBridge/Evm.lean:171`) — successful trace iff source success (pays = false)
  - missing: divergence matched classically to `.fault`; the Bridge LTS relates successful boundaries only
- **memory allocation with capacity and `Panic(0x41)`**
  - missing: capacity is a theorem premise; no `0x41` panic at `2^64` lengths or memory exhaustion
- **calls with storage/memory reference arguments and tuple returns**
  - missing: value arguments and `.none`/`.val` returns only; `callReceiver` refused
- **modifiers with repeated placeholders, early returns and constructors**
  - missing: no theorem for `wrapMods`/`lowerReturns`; via-IR re-initialisation at each `_` not followed
- **executable bytecode for every lowered program**
  - missing: the target is the word-level `Machine` with macro instructions; no instruction selection, assembler or byte encoding
- **recursive type graphs across storage paths, copies and ABI**
  - missing: the graph foundation (`TypeGraph`, `RecursiveStorage`) is not connected to import, `State` or the compiler; recursive ABI shapes are refused
- **fixed-point values in arithmetic, storage, ABI and conversions**
  - missing: no fixed-point support at any stage (D07)
- **structured control realized as EVM jumps**
  - missing: structured `LOOP` and relative jumps; `checked_exp_helper` unrolled 255 times
- **abstract machine vs pinned EVM resources**
  - missing: no gas, no stack limit, 256-bit addresses, `CALL` without forwarded gas
- **getters and ABI of nested aggregates**
  - missing: enum/bytes/nested aggregate getter results refused; no ABI in the compiler theorems
- **payable creation and failed-constructor rollback**
  - missing: creation through ContractWorld fragments only; no compiled initcode

### Ledger-symbol combinations

Upstream symbols mapped to in-profile and non-profile rows (the scope table's `combination-*`).

- **AddressTypeMembers**, combination-excluded (1): `call`
- **astClasses**, combination-excluded (3): `FunctionCallOptions`, `InlineAssembly`, `StorageLayoutSpecifier`
- **astClasses**, combination-upstream (3): `Literal`, `ModifierDefinition`, `PlaceholderStatement`
- **compilerTokens**, combination-excluded (16): `Abstract`, `Anonymous`, `Assembly`, `Comma`, `Contract`, `Event`, `External`, `Fallback`, `Indexed`, `LBrace`, `LParen`, `RBrace`, `RParen`, `Returns`, `Semicolon`, `Virtual`
- **compilerTokens**, combination-upstream (9): `Assign`, `AssignAdd`, `AssignBitAnd`, `AssignBitOr`, `AssignBitXor`, `AssignDiv`, `AssignMod`, `AssignMul`, `AssignSub`
- **expressionAlternatives**, combination-excluded (2): `FunctionCallOptions`, `NewExpr`
- **expressionAlternatives**, combination-upstream (1): `ShiftOperation`
- **functionKinds**, combination-excluded (3): `BareCall`, `Creation`, `Event`
- **functionKinds**, combination-upstream (1): `SetValue`
- **globalNames**, combination-excluded (2): `block`, `msg`
- **lexerRules**, combination-excluded (27): `Abstract`, `Anonymous`, `Assembly`, `AssemblyLBrace`, `At`, `Comma`, `Contract`, `Event`, `External`, `Fallback`, `Indexed`, `LBrace`, `LParen`, `Layout`, `RBrace`, `RParen`, `Returns`, `Semicolon`, `Virtual`, `YulComma`, `YulDecimalNumber`, `YulEVMBuiltin`, `YulIdentifier`, `YulLParen`, `YulRBrace`, `YulRParen`, `YulWS`
- **lexerRules**, combination-upstream (10): `Assign`, `AssignAdd`, `AssignBitAnd`, `AssignBitOr`, `AssignBitXor`, `AssignDiv`, `AssignMod`, `AssignMul`, `AssignSub`, `SubDenomination`
- **nativeMemberOwners**, combination-excluded (1): `AddressType`
- **nativeMemberOwners**, combination-upstream (1): `FunctionType`
- **parserRules**, combination-excluded (12): `assemblyFlags`, `assemblyStatement`, `contractDefinition`, `eventDefinition`, `eventParameter`, `fallbackFunctionDefinition`, `yulBlock`, `yulExpression`, `yulFunctionCall`, `yulLiteral`, `yulPath`, `yulStatement`
- **parserRules**, combination-upstream (3): `assignOp`, `literalWithSubDenomination`, `modifierDefinition`
- **yulBuiltins**, combination-excluded (3): `add`, `mload`, `revert`

### Restrictions

| R | rows |
|---|---|
| R01 | `modifiers`, `memoryLocation`, `blocks`, `assertBuiltin`, mixed core/memory programs |
| R02 | `memoryLocation`, `blocks`, mixed core/memory programs |
| R03 | mixed core/memory programs |
| R04 | `pragmaAbicoder`, `contracts`, `libraries`, `inheritance`, `functions`, `constructors`, `receiveFunction`, `visibility`, `immutables`, `names`, `rangeAccess`, `functionCalls`, `abiEncode`, `abiEncodePacked`, `abiEncodeWithSelector`, `abiEncodeWithSignature`, `abiEncodeCall`, `abiDecode`, `memoryAliasing`, `abiEntryValidation`, `constructorLifetime`, `nonpayableEntry`, whole contracts: dispatch, ABI entry, deployment and sessions |
| R05 | `contracts`, `arithmetic`, `blocks`, `creationCode`, `runtimeCode`, whole contracts: dispatch, ABI entry, deployment and sessions, executable bytecode for every lowered program |
| R06 | `receiveFunction`, `callOptions`, `valueOption`, `sendTransfer`, `emptyDataValueCall`, `f{value:v,gas:g}(…)`, `(bool ok,) = a.call{value:v}("")` vs `a.call(data)` |
| R07 | `interfaces`, `publicGetters`, `errorDeclarations`, `externalFunctionTypes`, `functionCalls`, `tryStatement`, `catchClauses`, `revertStatement`, `canonicalRethrow`, `requireBuiltin`, `revertBuiltin`, `externalTypedCalls`, `externalSelfCalls`, `revertPayloads`, `rollback`, `staticCallRestriction`, `assembly { revert(add(d,32), mload(d)) }` vs any other assembly, `catch (bytes memory d)` vs raw low-level return bytes, try/catch over custom errors, panics and revert payloads |
| R08 | `functions`, `freeFunctions`, `modifiers`, `functionCalls`, `recursiveCalls`, `termination`, loops/recursion vs gas/stack exhaustion, recursion with memory frames and reference results |
| R09 | `libraries`, `functions`, `freeFunctions`, `modifiers`, `usingFor`, `tupleTypes`, `storageLocation`, `tupleExpressions`, `shortCircuit`, `functionCalls`, `expressionStatements`, `returnStatement`, `internalCalls`, `storageAliasing`, recursion with memory frames and reference results, calls with storage/memory reference arguments and tuple returns |
| R10 | `stringLiterals`, `unicodeLiterals`, `hexLiterals`, `stringType`, `indexAccess`, `shortCircuit`, `addmodBuiltin`, `mulmodBuiltin`, `keccakBuiltin`, `sha256Builtin`, `ripemd160Builtin`, `ecrecoverBuiltin`, `erc7201Builtin`, `bytesConcat`, `typeName`, `errorEventSelector`, hashed mapping keys and dynamic-array bases under the per-run hash premise, modular and hash builtins on the core path |
| R11 | `memberAccess`, `addressBalance`, own balance and payments |
| R12 | `integerTypes`, `unaryArithmetic`, `arithmetic`, `bitwise`, `shifts`, `uncheckedBlock`, `checkedArithmetic`, `uncheckedArithmetic`, checked/unchecked arithmetic at every width, sign and operator |
| R13 | `numericLiterals`, `addressLiterals`, `enumDeclarations`, `integerTypes`, `fixedBytesTypes`, `indexAccess`, `unaryArithmetic`, `arithmetic`, `bitwise`, `comparisons`, `explicitConversions`, `implicitConversions`, `ripemd160Builtin`, `wrapUnwrap`, checked/unchecked arithmetic at every width, sign and operator |
| R14 | `stateVariables`, `stringType`, `mappings`, `indexAccess`, hashed mapping keys and dynamic-array bases under the per-run hash premise |
| R15 | `typeValidation`, runtime-length storage copies with nested mappings, hashed mapping keys and dynamic-array bases under the per-run hash premise |
| R16 | `variableDeclarations`, `defaultInitialization`, `typeValidation`, storage aliases across pop/delete and pushes |
| R17 | `stringLiterals`, `unicodeLiterals`, `stateVariables`, `dynamicBytesType`, `stringType`, `assignment`, `typeName`, `storageCopy`, runtime-length storage copies with nested mappings |
| R18 | `increments`, `compoundAssignment`, `arrayPush`, `arrayPushReference`, storage aliases across pop/delete and pushes |
| R19 | `fixedArrays`, `structTypes`, `assignment`, `storageCopy`, `referenceCopyRules`, cross-location copies of nested aggregates |
| R20 | `structDeclarations`, `structTypes`, `calldataLocation`, `rangeAccess`, `assignment`, `abiDecode`, `memoryAliasing`, `referenceCopyRules`, cross-location copies of nested aggregates |
| R21 | `increments`, `deleteExpression`, `whileStatement`, `forStatement`, `doWhileStatement`, `arrayPush`, `arrayPop`, `deleteMappingTails`, loops whose bodies push, pop, delete or pay |
| R22 | `dynamicArrays`, `newMemory`, `whileStatement`, `forStatement`, `doWhileStatement`, loops whose bodies push, pop, delete or pay |
| R23 | `ifStatement`, structured control realized as EVM jumps |
| R24 | `dynamicArrays`, `arrayLength`, `panicCodes`, loops whose bodies push, pop, delete or pay, memory allocation with capacity and `Panic(0x41)` |
| R25 | `memoryLocation`, `newMemory`, `panicCodes`, memory allocation with capacity and `Panic(0x41)` |
| R26 | recursion with memory frames and reference results |
| R27 | `addressTypes`, `explicitConversions`, `msgSender`, `thisAddress`, `internalCalls`, `recursiveCalls`, loops/recursion vs gas/stack exhaustion, abstract machine vs pinned EVM resources |
| R28 | `structDeclarations`, `dynamicArrays`, `fixedArrays`, `structTypes`, `inlineArrays`, `deleteExpression`, `conditional`, `structConstruction`, `newMemory`, `variableDeclarations`, `bytesConcat`, `stringConcat`, `defaultInitialization`, cross-location copies of nested aggregates |
| R29 | `increments`, `deleteExpression`, `compoundAssignment`, `expressionStatements`, `assertBuiltin`, mixed core/memory programs |
| R30 | `memoryAliasing`, recursion with memory frames and reference results, cross-location copies of nested aggregates |
| R31 | `hexLiterals`, `dynamicBytesType`, `memoryLocation`, `canonicalRethrow`, `bytesConcat`, `stringConcat`, cross-location copies of nested aggregates |
| R32 | `stateMutability`, `sendTransfer`, `send`/`transfer` vs exact stipend, own balance and payments |
| R33 | `receiveFunction`, `callOptions`, `externalTypedCalls`, `sendTransfer`, `emptyDataValueCall`, `worldAssumptions`, `send`/`transfer` vs exact stipend, own balance and payments |
| R34 | `boolType`, `mappings`, `storageLocation`, `keccakBuiltin`, `logicalStorageBase`, literal `layout at` base vs physical layout, hashed mapping keys and dynamic-array bases under the per-run hash premise |
| R35 | `keccakBuiltin`, hashed mapping keys and dynamic-array bases under the per-run hash premise |
| R36 | `ifStatement`, `arrayPop`, `storageAliasing`, `danglingReferences`, storage aliases across pop/delete and pushes |
| R37 | `arithmetic`, `revertStatement`, `canonicalRethrow`, `assertBuiltin`, `requireBuiltin`, `revertBuiltin`, `addmodBuiltin`, `mulmodBuiltin`, `panicCodes`, `revertPayloads`, `assembly { revert(add(d,32), mload(d)) }` vs any other assembly, `catch (bytes memory d)` vs raw low-level return bytes, try/catch over custom errors, panics and revert payloads |
| R38 | `whileStatement`, `doWhileStatement`, `termination`, loops/recursion vs gas/stack exhaustion, divergence and finite-prefix correspondence |
| R39 | `recursiveCalls`, `termination`, loops/recursion vs gas/stack exhaustion, divergence and finite-prefix correspondence |
| R40 | whole contracts: dispatch, ABI entry, deployment and sessions, divergence and finite-prefix correspondence |
| R41 | `returnStatement`, `rollback`, whole contracts: dispatch, ABI entry, deployment and sessions |

### Decision-driven obligations

| ID | obligation |
|---|---|
| D01 | Precise refusal of the 30 confirmed exclusions |
| D02 | Approved abstract premises: opaque hashes and `ecrecover` as fixed parameters, `msg`/`block`/`this`/balance as quantified inputs; replace `worldAssumptions` and the payment boolean; no-callback reading as a proved special case |
| D03 | Osaka fork pin for the pinned EVM semantics and the compiled bytecode |
| D04 | Public theorem over solc's two pipelines: the legacy and via-IR `EvalOrder` settings (the other six flag combinations are dropped) |
| D05 | Frozen profile solc 0.8.38; 0.8.34 fixtures only as SolKey compatibility checks |
| D06 | Artifact table: `creationCode`/`runtimeCode` read from the roadmap contracts' whole-input `Artifact` table, a source-semantics parameter |
| D07 | Full fixed-point types beyond pinned solc's acceptance boundary |
| D08 | Idealized source resources: unbounded fuel and recursion |
| D09 | Resource exhaustion as an allowed failure; code-size limits (EIP-170/3860) idealized |
| D10 | Memory frames for recursion: internal calls keep their frames in memory, depth bounded by gas only |
| D11 | Per-run hash premise and bound: the preimages hashed by an execution prefix do not collide, plus a random-oracle collision bound (about q²/2²⁵⁷) |
| D12 | History-dependent callee strategies with unbounded reentrancy; address 0 has no code |
| D13 | Observation: the full `Event` list with exact ABI and revert bytes, `Panic` codes included |
| D14 | `decode : EvmWorld → Option IntrinsicWorld` exported by the public theorem |
| D15 | Gas over-approximation: callee answers range over all outcomes regardless of forwarded gas |
| D16 | System boundary: the whole input, every contract and linked library, is compiled |
| D17 | Storage aliases after `pop`/`delete` in profile, with solc's logical slot behaviour |
| D18 | Payment acceptance: any outcome for untyped recipients, history-dependent; typed recipients run their own code |
| D19 | Frame failure semantics: any external call frame may fail with a revert its caller sees (1024 depth, forwarded-gas exhaustion in callbacks) |
| D20 | Transaction failure semantics: any transaction may revert from gas exhaustion and the session continues |
| D21 | Sender funds: `msg.value` bounded by the sender's ledger balance; unaffordable transactions never execute |
| D22 | Precompile addresses behave as their Osaka definitions, never as environment code |
| D23 | Forced ether: the environment may credit the system's balance between transactions and during environment frames; the ledger records the credits |
| D24 | Stipend payments to our own instances: a compiler-independent source cost rule decides which `receive`/fallback bodies fit 2300 gas; the compiler is proved to fit every admitted body |
| D25 | Shared compiler foundation: frozen slot, state and statement interfaces ahead of the backend proofs |

- **D01 Precise refusal of the 30 confirmed exclusions**
  - admission: `Solidity.Language.Feature.exclusion_complete` (Solidity.Language.FeatureInfo, `Solidity/Language/FeatureInfo.lean:1120`) — every excluded feature has a structured diagnostic
  - admission: `Solidity.Language.Unmodelled.excluded` (Solidity.Language.FeatureInfo, `Solidity/Language/FeatureInfo.lean:1094`) — every diagnostic denotes an excluded feature
  - admission: `Solidity.Frontend.Source.ScopeScan.within` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:300`) — a successful scan's feature list is within the profile
  - missing: refusal is decided on solc's JSON AST (`ScopeScan`), not by a checked parser against S00's grammar
  - missing: no theorem that `Admission.sound` rejects exactly the excluded IDs and their recorded combinations
  - missing: Controls for each excluded family (malformed/excluded source rejected) are not written
- **D02 Approved abstract premises: opaque hashes and `ecrecover` as fixed parameters, `msg`/`block`/`this`/balance as quantified inputs; replace `worldAssumptions` and the payment boolean; no-callback reading as a proved special case**
  - theorem: `Solidity.Main.noCallback_iff` (Solidity.Theorems, `Solidity/Theorems.lean:239`) — no-callback validity agrees for callback-free formulas
  - theorem: `Solidity.Bridge.Adversary.holdsC_iff_all_policies` (SolidityBridge.Adversary, `Bridge/SolidityBridge/Adversary.lean:146`) — callback modality equals quantification over adversary policies
  - missing: the payment-acceptance boolean (`Machine.accepts`, tied by `Sim.oracle`) is still a premise of the core theorem (R33)
  - missing: `noCallback_iff` proves agreement only for formulas without callbacks; the no-callback reading is not derived from the history-dependent callee semantics
  - missing: `this` from deployment and the own balance following the ledger are not stated in any contract
- **D03 Osaka fork pin for the pinned EVM semantics and the compiled bytecode**
  - missing: the vector scripts and the bridge are pinned to Cancun; the scripts must be re-pinned
  - missing: no `EvmSpec` instance names a fork; the EVM interface must fix Osaka
  - missing: reference-EVM versions unlocked
  - missing: the code-size idealization (D09) means the reference EVM used for vectors must be configured or patched to skip EIP-170/EIP-3860, or such vectors kept below the limits
- **D04 Public theorem over solc's two pipelines: the legacy and via-IR `EvalOrder` settings (the other six flag combinations are dropped)**
  - lowering: `Solidity.EvalOrder` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:392`) — the three evaluation-order flags
  - lowering: `Solidity.EvalOrder.viaIR` (Solidity.Syntax.Raw, `Solidity/Syntax/Raw.lean:400`) — the via-IR combination
  - missing: the public theorem's settings type must range over exactly the two pipelines and map each to its `EvalOrder` (`{}` for legacy, `EvalOrder.viaIR`); admission must refuse the other six flag combinations (manual `evalOrder` overrides)
  - missing: no source semantics parameterized by the pipeline independently of the elaborator
  - missing: lowering (`hoist`/`captureExpr`, `wrapMods`) has regressions but no theorem for either order
  - missing: each pipeline fixes its ABI coder: legacy with the pragma's coder (v1 or v2), via-IR with v2; legacy ABI-v1 decoding is today an implementation diagnostic (`pragmaAbicoder`)
- **D05 Frozen profile solc 0.8.38; 0.8.34 fixtures only as SolKey compatibility checks**
  - missing: CI downloads only solc 0.8.34; the frozen 0.8.38 pin must reach `Source.Provenance`
  - missing: the 0.8.34 fixture boundary is not recorded per fixture
- **D06 Artifact table: `creationCode`/`runtimeCode` read from the roadmap contracts' whole-input `Artifact` table, a source-semantics parameter**
  - theorem: `Solidity.Roadmap.Artifact` (Solidity.Roadmap.Contracts, `Solidity/Roadmap/Contracts.lean:621`) — whole-input table of code units
  - theorem: `Solidity.Roadmap.CodeUnit` (Solidity.Roadmap.Contracts, `Solidity/Roadmap/Contracts.lean:610`) — initcode, runtime and link sites
  - missing: `SourceSpec` does not yet take the `Artifact` table as a parameter (contract revision needed)
  - missing: the non-circularity whitelist must admit exactly this compiler-output parameter
  - missing: no compiled artifact exists for any contract: `type(C).creationCode` has no producer
- **D07 Full fixed-point types beyond pinned solc's acceptance boundary**
  - missing: the manifest row is `model`/`missing`; no implementation yet
  - missing: no reference semantics for fixed-point arithmetic/rounding/conversions beyond solc 0.8.38 (fixed-point-semantics)
  - missing: no lexer, type, lowering or compiler support at all
  - missing: the reference semantics must encode the second-round answers: exact product/quotient truncated toward zero, range-contained implicit conversions only, explicit out-of-range conversions wrap (constants are compile errors), `++`/`--` by 1, unary minus on `ufixed` panics `0x11` unless 0, integer/`bytesM` conversions by value/bit pattern
  - missing: shifts are rejected as solc's checker reaches an internal assertion: admission must refuse them
- **D08 Idealized source resources: unbounded fuel and recursion**
  - source: `Solidity.recDepth` (Solidity.Syntax.Scoped, `Solidity/Syntax/Scoped.lean:539`) — fixed 1024-frame unrolling to remove
  - source: `Solidity.Prog.runF_approx` (Solidity.Semantics.RunFuel, `Solidity/Semantics/RunFuel.lean:449`) — fuel approximation of the classical run
  - theorem: `Solidity.Roadmap.typedRunPrefixes` (Solidity.Roadmap.TypedRun, `Solidity/Roadmap/TypedRun.lean:30`) — intrinsic prefix family plug
  - missing: intrinsic recursion is unrolled to `recDepth = 1024` with an `exhausted` bottom (R08)
  - missing: `SourceSpec.Idealized` has no instance; `Prefixes.Consistent` of `Prog.runF` is unproved
- **D09 Resource exhaustion as an allowed failure; code-size limits (EIP-170/3860) idealized**
  - theorem: `Solidity.Roadmap.EvmSpec` (Solidity.Roadmap.Contracts, `Solidity/Roadmap/Contracts.lean:853`) — pinned EVM language with resources
  - theorem: `Solidity.Roadmap.Prefixes.Consistent` (Solidity.Roadmap.Contracts, `Solidity/Roadmap/Contracts.lean:132`) — consistency of resourced prefix families
  - missing: `EvmSpec` resources still list code size (contract revision needed to drop it)
  - missing: `Lang.Res` ends a session at gas exhaustion; the decision requires the session to continue
  - missing: machine `.fault` conflates divergence with malformed code (R38)
- **D10 Memory frames for recursion: internal calls keep their frames in memory, depth bounded by gas only**
  - backend: `Solidity.Evm.Memory.frameNeedProg` (Solidity.Evm.MemoryCompile, `Solidity/Evm/MemoryCompile.lean:54`) — peak frame need: a static frame, not a call stack
  - missing: internal calls are compiled inline (R09); there is no runtime frame
  - missing: the 1024-slot EVM stack is not separated from call depth: frames must live in memory so that only gas bounds recursion
  - missing: no frame-allocation resource bound (`need`) for recursive calls
- **D11 Per-run hash premise and bound: the preimages hashed by an execution prefix do not collide, plus a random-oracle collision bound (about q²/2²⁵⁷)**
  - evm: `Solidity.Evm.External.no_injective_slot_encoding` (SolidityBridge.ExternalEvm.Obstructions, `Bridge/SolidityBridge/ExternalEvm/Obstructions.lean:15`) — symbolic slots admit no injective encoding
  - backend: `Solidity.Evm.Slot` (Solidity.Evm.Machine, `Solidity/Evm/Machine.lean:99`) — symbolic slot terms (to replace)
  - missing: storage slots are symbolic terms that never collide (`Slot`, R34) — global injectivity in the type
  - missing: `PublicCorrectness` has no per-run premise yet (contract revision needed); the bound lemma is new
  - missing: the premise must quantify over the prefix's actual preimages, including mapping keys and dynamic-array bases
  - missing: the core has no probability library: the bound must be stated combinatorially, as a count over oracle functions in the idealized random-oracle model the decision names, not about keccak itself
  - missing: the premise extends to hashed regions: no region of length at most L based at a hashed slot overlaps another or a root region (bound about q²·L/2²⁵⁶); the region predicate and its counting bound are new
- **D12 History-dependent callee strategies with unbounded reentrancy; address 0 has no code**
  - theorem: `Solidity.Bridge.Adversary.holdsC_iff_all_callees` (SolidityBridge.Adversary, `Bridge/SolidityBridge/Adversary.lean:250`) — callback modality over all callees at a payment boundary
  - source: `Solidity.TTx` (Solidity.Semantics.State, `Solidity/Semantics/State.lean:105`) — static response table to generalize
  - missing: `TTx.ext` is a static response table: identical calls read the same entry
  - missing: the Bridge adversary covers a payment boundary only
  - missing: no transaction-level quantification over strategies in a contract
- **D13 Observation: the full `Event` list with exact ABI and revert bytes, `Panic` codes included**
  - theorem: `Solidity.Roadmap.Event` (Solidity.Roadmap.Contracts, `Solidity/Roadmap/Contracts.lean:378`) — shared observable events
  - theorem: `Solidity.Roadmap.Outcome` (Solidity.Roadmap.Contracts, `Solidity/Roadmap/Contracts.lean:367`) — outcomes with bytes
  - source: `Solidity.Prog.withPanics` (Solidity.Syntax.Checked, `Solidity/Syntax/Checked.lean:587`) — solc panic codes in callees
  - missing: revert data is erased in the compiler theorem (R37); `THalt` loses panic codes
  - missing: the call, creation and callee-answer events of the `Event` list have no producer: typed calls and creation are not compiled
  - missing: function results are not observed (R41)
- **D14 `decode : EvmWorld → Option IntrinsicWorld` exported by the public theorem**
  - backend: `Solidity.Evm.Sim` (Solidity.Evm.Sim, `Solidity/Evm/Sim.lean:574`) — core state relation (not a decoder)
  - backend: `Solidity.Evm.compile_storage` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:1197`) — live uint storage paths equal machine slots
  - missing: `PublicCorrectness` has no `decode` field (contract revision needed)
  - missing: the core relation `Sim` is a relation, not a computable decoder; memory `StateRepr` likewise
  - missing: decoding symbolic slots back from numeric EVM storage needs the D11 hash premise
- **D15 Gas over-approximation: callee answers range over all outcomes regardless of forwarded gas**
  - missing: `CALL` takes only address and value in the machine; forwarded gas is absent (R27)
- **D16 System boundary: the whole input, every contract and linked library, is compiled**
  - admission: `Solidity.Frontend.Source.validateSettings` (Solidity.Frontend.Source, `Solidity/Frontend/Source.lean:170`) — rejects `libraries` today
  - missing: `validateSettings` must admit exactly the empty link map; a pre-assigned map is refused and the session deploys and links every library itself
  - missing: no link-settings provenance
- **D17 Storage aliases after `pop`/`delete` in profile, with solc's logical slot behaviour**
  - backend: `Solidity.Evm.Examples.rejected` (Solidity.Evm.Examples, `Solidity/Evm/Examples.lean:354`) — kernel-checked rejection of a dangling alias
  - missing: fragile aliases are dropped at every shrink and later use is rejected (R36)
  - missing: source semantics of a dangling alias (logical slot reuse, not packing) is not defined
- **D18 Payment acceptance: any outcome for untyped recipients, history-dependent; typed recipients run their own code**
  - missing: acceptance is the oracle `Machine.accepts` (R33); recipient code is never run
  - missing: the payment disjunct (iii) of `compile_correct` is a stale weakening (R32); an interim restatement of T1/T12/T13/T15 without it and the payment relation are open
- **D19 Frame failure semantics: any external call frame may fail with a revert its caller sees (1024 depth, forwarded-gas exhaustion in callbacks)**
  - source: `Solidity.ContractWorld.Step` (Solidity.Semantics.ContractWorld, `Solidity/Semantics/ContractWorld.lean:431`) — multi-instance world steps with rollback
  - missing: the source semantics lets typed calls fail only through the response table
  - missing: no theorem relates a callee-side out-of-gas or depth failure to the caller's observed revert
- **D20 Transaction failure semantics: any transaction may revert from gas exhaustion and the session continues**
  - source: `Solidity.Lifetime.System` (Solidity.Semantics.Lifetime, `Solidity/Semantics/Lifetime.lean:87`) — deploy-then-call sessions, no exhaustion transition
  - missing: `Lang.Res` ends a session at gas exhaustion (contract revision needed)
  - missing: `Lifetime.System` and `ContractWorld.Step` have no exhaustion transition
- **D21 Sender funds: `msg.value` bounded by the sender's ledger balance; unaffordable transactions never execute**
  - backend: `Solidity.Evm.Sim.init` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:1181`) — fresh start state with zero caller/value
  - missing: the core start state fixes caller, value and timestamp to 0 (`compile_storage`, T6)
  - missing: no transaction validity predicate on the sender's balance
- **D22 Precompile addresses behave as their Osaka definitions, never as environment code**
  - missing: `sha256`/`ripemd160`/`ecrecover` are source builtins computed in Lean, not calls to addresses 1–3
  - missing: typed calls to a precompile address are environment calls in `ContractWorld`
- **D23 Forced ether: the environment may credit the system's balance between transactions and during environment frames; the ledger records the credits**
  - backend: `Solidity.Evm.compile_net` (Solidity.Evm.Correct, `Solidity/Evm/Correct.lean:1157`) — machine success gives net payments; no external credit
  - missing: the core `Sim`/ledger relation fixes balances between steps; credits by beneficiary rewards, foreign `SELFDESTRUCT` or withdrawals have no source transition
  - missing: the own balance must be allowed to grow in the source (`address(this).balance` reads)
- **D24 Stipend payments to our own instances: a compiler-independent source cost rule decides which `receive`/fallback bodies fit 2300 gas; the compiler is proved to fit every admitted body**
  - missing: no source cost rule exists; it must assume cold (EIP-2929) access costs and be independent of the compiler
  - missing: the compiler must be proved to fit every admitted body within the stipend, and to fail the payment for every body the rule rejects
  - missing: carve-out from 'Follow-up — nested-frame failures' for these payments only; gas stays unobserved
- **D25 Shared compiler foundation: frozen slot, state and statement interfaces ahead of the backend proofs**
  - missing: the foundation rows are in coverage-plan.md's manifest
  - missing: no frozen interface exists: `Slot`, `Sim`/`StateRepr` and `StmtOut` are concrete today

### Lemma-level dependencies

Dependencies between proof obligations found while building the ledger:

- Overload selection and constant typing need resolved declarations and signatures.
- Inheritance, override and using-for resolution need declaration identity across source units.
- Effectful expressions lower their scalar operands through the scalar lowering relation.
- Loop conditions, returns and modifier arguments are expressions, so statement lowering depends on expression lowering.
- Getters and signatures of aggregate parameters lower through aggregate lowering.
- ABI/calldata lowering of nested values uses the calldata aggregate relation.
- Linked libraries and function values reuse callable lowering.
- Expression code composes primitive operator code.
- Hash builtins share the per-run hash premise of the storage representation (D11).
- Runtime internal-call frames live in memory (D10).
- Local unwind and rollback across internal runtime frames depend on those frames.
- ABI decoding validates into the compiler's calldata representation.
- Catch dispatch decodes the exact failure classes and bytes.
- Initcode/runtime artifacts and link references are assembled by the assembler.
- `new C{value: v}` and try-new move funds through the payment relation.
- General loops are realized by a LOOP/backedge construction.
- The EVM storage bridge discharges the symbolic paths with the D11 hash premise.
- Frontend composition combines admission and source-unit lowering.
- The termination/divergence correspondence of loops and recursion depends on both.
- Whole-pipeline differential tests need the composed runtime pipeline.
- Transient state shared through self-calls and callbacks can only be checked once those calls are compiled.

<!-- END generated by scripts/roadmap-g03-ledger.py -->

## Limitations

- The module ledger is a planning estimate; inversions, parallel imports,
  shared writes and sizes are only as good as that estimate.
- Several checks are structural: the `evm` and `theorem` columns come from
  category defaults, the ledger-symbol rows are derived, and a `missing`
  list is checked for presence and shape, not for content.
- Existing-coverage anchors are listed in the script from the sources named
  under "Existing coverage", without a search of the Lean tree. The checker
  proves each declaration exists where cited, not that it is the strongest
  or only relevant one; the `missing` text summarizes the feature documents
  and the restriction audit rather than re-auditing every theorem.
- The ledger adds no Lean file, so it adds no theorem. The obligations it
  names are the roadmap contracts `Admission`/`CheckedFrontend`, `Lowering`,
  `Compilation`, `Execution`, `PublicCorrectness` and `SpecTransfer`
  (`Solidity/Roadmap/Contracts.lean`), with their premises as stated there,
  plus the decision rows D01–D25 (for example, the per-run hash premise D11
  and the `decode` export D14 are not yet in `PublicCorrectness`).
- Line numbers of cited declarations move when the cited files change; the
  ledger must be regenerated (`--write`) after such changes.

## Checker rules

The rules below are what `--check` and the generator enforce. Each names the
defect it excludes.

1. **Anchor staging.** An `evm` anchor is an EVM bridge: the `Bridge.Arith`
   lemmas, `observe_encode`, `compile_terminates_iff` and the Adversary LTS
   (10 anchors) are not. A `theorem` anchor is not a compiler or semantics
   lemma (25 anchors) and not a fixed-program regression (75 anchors); the
   latter form the `regression` stage, which counts for no stage. These
   rules stage 116 anchors differently from their source lists, and the
   summary counts follow the rules.
2. **Restrictions.** En-dash ranges in the restriction ledger are expanded.
   The `R` columns are derived from the missing cases.
3. **Decision rows.** D03, D04 and D11 record the reference-EVM
   configuration, the six combinations solc cannot produce, and the
   combinatorial form the random-oracle bound needs without a probability
   library.
4. **Row content.** `fixedPoint` has a combination row and the interim
   refusal note. A recursive-type combination exists. `worldAssumptions`
   states that its premise is not approved. `deleteMappingTails` does not
   cite `cleanTail_holds`.
5. **Generated text.** Markdown link brackets in generated notes are
   escaped, vendored Bridge modules are excluded from the import graph, and
   the anchor count includes combination and decision anchors.

Fixed readings: the `Event` list of the observation decision means Roadmap
events, not the excluded logs. `fixedPoint` is consistent with the manifest,
whose scope is unchanged.

## Assembly extension ledger

The separately kept [assembly ledger](../../tests/yul-composition/ledger.json)
adds pending constructor combinations and the inline-assembly obligations.
Its checked schema rejects missing edges and invented proof closure.
It supplements this generated ledger without rewriting it or reopening actual
admission. See [inline-assembly evidence and boundaries](inline-assembly-vy5.md).
