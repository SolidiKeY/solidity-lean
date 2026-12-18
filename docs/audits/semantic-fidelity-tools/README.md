# Semantic fidelity: independent skeptic verdict

Audited 2026-12-06. Frozen subject/master base:
`73a84b3c5802394c48be1ef4cd13c5a87287482d`.
Published master used for ancestry and pickaxe searches:
`7e71027cb1ad6dd75cae9239cada848ac6e08683`.
The verdict concerns the frozen subject, not unreviewed changes after it.

This is the single summary of [sf1](sf1%2Dsemantics-diffs.md),
[sf2](sf2%2Dtheorem-premises.md), and [sf3](sf3%2Dmachine-semantics.md).
All their finding rows are adjudicated below, including reused findings.
Rank orders repair priority, not historical intent. No newly established global
false theorem or new globally inconsistent correctness premise was found.
Two existing witnesses establish **selected-world** vacuity; the exact syntactic
totality proposition is not thereby false. External conformance of the complete
compiler remains **UNVERIFIABLE**. Internal compiler/interpreter agreement is
never the authority for Solidity meaning.

`Solidity.Goals.soundnessRedTeam` remains Unstated; this audit does not state it.
No Lean, statement, premise, plan or registration was edited. Proposed steps below are recommendations,
not created plan entries or authorized domain exclusions.

## External sources and independent recheck

Solc references use tag v0.8.30 (commit
`73712a01b2de56d9ad91e3b6936f85c90cb7de36`):

- **A:** [reference types](https://github.com/ethereum/solidity/blob/v0.8.30/docs/types/reference-types.rst),
  array literals, arrays, and data-location assignment.
- **B:** [TypeChecker.cpp](https://github.com/ethereum/solidity/blob/v0.8.30/libsolidity/analysis/TypeChecker.cpp),
  `typeCheckABIDecodeAndRetrieveReturnType`, especially error 6444.
- **C:** [control structures](https://github.com/ethereum/solidity/blob/v0.8.30/docs/control-structures.rst),
  unchecked arithmetic and panic codes.
- **D:** [functions](https://github.com/ethereum/solidity/blob/v0.8.30/docs/contracts/functions.rst),
  View Functions; [address members](https://github.com/ethereum/solidity/blob/v0.8.30/docs/units-and-global-variables.rst#members-of-address-types).
- **E:** [execution-specs Cancun VM](https://github.com/ethereum/execution-specs/tree/95094cfed21c2397c2da6b5f51f64cfaf19e7d37/src/ethereum/forks/cancun/vm),
  pinned `95094cfed21c2397c2da6b5f51f64cfaf19e7d37`: instructions
  `__init__.py` (opcode domain), `system.py` (CALL), `storage.py` (TSTORE),
  arithmetic, bitwise, memory, stack and control-flow rules.
- **F:** [Yul utilities](https://github.com/ethereum/solidity/blob/v0.8.30/libsolidity/codegen/YulUtilFunctions.cpp),
  storage-array push bounds; [Yul](https://github.com/ethereum/solidity/blob/v0.8.30/docs/yul.rst),
  argument ordering and EVM dialect.
- **G:** [transient storage](https://github.com/ethereum/solidity/blob/v0.8.30/docs/contracts/transient-storage.rst),
  separate transaction-lifetime storage.
- **H:** [Osaka bitwise instructions](https://github.com/ethereum/execution-specs/blob/95094cfed21c2397c2da6b5f51f64cfaf19e7d37/src/ethereum/forks/osaka/vm/instructions/bitwise.py),
  CLZ only; no Cancun CLZ admission is inferred.

The skeptic independently fetched A–H and compared their relevant rules with
the cited definitions and master history. The repeatable source-presence check
is `python3 -B docs/audits/semantic-fidelity-tools/verdict/check-sources.py`.
It checks external text and citations, not Lean proofs or universal conformance.
The prior official-solc typing checker is retained in sf1; its reported compiler
runs are reused, not represented as newly executed here. Solidity snippets below
are separating specification examples, not newly executed EVM tests.

## Confirmed findings, ranked

Each row states its precise scope. “Fix the compiler” includes repairing its
admission/representation construction while retaining the original obligation;
it never means redefining Solidity or silently shrinking a frozen goal.

| Rank / ID / severity | Commit; file:decl; what changed | Outside source and exact required behavior | Separator | Proposed fix and plan step needed |
|---|---|---|---|---|
| 1 / SF3-R2 / **wrong-semantics**, reused, current | Witness `7c9c98bfacdc18851c53c8f798d189eb1ecc7258`; `Solidity/Evm/Compile.lean:compileProg`, `Solidity/Evm/Repr.lean:ReprStore`, `Solidity/Evm/Machine.lean:Machine`. All roots still use one persistent bank and SSTORE. Typed re-admission `692a60cc9d2f2a7a87bc70a62410ce8254fe880c` adds transient roots/removes frontend blanket refusal without updating these files. Earliest origin UNVERIFIABLE. | E/G: TSTORE changes account transient state, never persistent SLOAD; transaction end discards transient state. | P1; existing `RedTeam/Backend/TransientSstore.lean:code_same`, `code_sstore`, `accepted`. | **Fix the compiler**: TLOAD/TSTORE plus separate target bank, representation, rollback and transaction reset. Needs a proposed `fix-transient-codegen` step, a full source-to-byte successor with both directions and emitted-byte tests. Do not repair by calling persistent writes transient. |
| 2 / SF3-R1 / **wrong-semantics**, reused, current | Witness `c1269fb963835787a05a99c770bd51052f211a4e`; `Solidity/Evm/Compile.lean:pushCode` emits DUP17 for a 16-word element; `Solidity/Evm/Machine.lean:Instr.step` accepts arbitrary positive DUP/SWAP indices. Compiler/simulation origin `3662fc62fdff1469eb21d5452bb21b9a8bcf3acd`; witness is not introducing commit. | E opcode domain ends at DUP16/SWAP16; 0x90 is SWAP1, not DUP17. An arbitrary instruction list is not executable EVM bytes. | P2; `RedTeam/Evm/Dup17.lean:pushWide_frag`, `pushWide_dup17`, `pushWide_runs`. This separates representability, not observed returns. | **Fix the compiler**: legal stack scheduling/spills and an emitted-byte relation; **restore the semantics** of the executable target to legal opcodes. Needs a proposed `fix-wide-stack-emission` step; retain any abstract machine under an explicit separate interface. |
| 3 / SF2 alias reuse / **vacuous-theorem on selected worlds** | Domain `1c1cd106136ab15c53cc3c2f44a8e055b6fe5fb4`; witness `7c9c98bfacdc18851c53c8f798d189eb1ecc7258`; `Solidity/Goals/Total.lean:compilerTotal`, `Solidity/Evm/Compile.lean:Frag.init`, `Solidity/Evm/Sim.lean:SimL`. Plain entry alias flag requires an unindexed path where every available reference is indexed. Static acceptance has no Input at any L in this context. | A: storage-to-local-storage assignment binds a reference; valid nested-array references do exist. Internal witness establishes impossibility of this representation, not invalid Solidity. | P3; `RedTeam/Backend/AliasNoWorld.lean:passes_yet_no_input`, `no_free_path`. | **Fix the compiler**: construct entry alias kinds and inhabited matching worlds. Needs a proposed `fix-entry-worlds` step, successor to the `endpoint-total` step. Preserve existing domain and do not claim syntactic totality proves existence of Input. |
| 4 / SF2 zero-bound reuse / **vacuous-theorem on selected worlds** | Same totality-domain commit; witness `4ce73f4dea2a9a4efbf82f48771d318de92b33d2`; `Solidity/Evm/Repr.lean:ReprAt` requires array length k<L, so no array world at L=0; `WholeProgram.staticRefused` still passes nil. | A: empty dynamic arrays are valid and length zero. L is a representation bound, not a Solidity prohibition on empty arrays. | P4; `RedTeam/Statements/BackendTotalZeroBound.lean:passes_yet_no_input`, `array_unrepresented`. | **Fix the compiler** and representation-bound construction under a proposed `fix-entry-worlds` step. Prove genuine entry-world coverage separately; do not just add `0<L` to the frozen theorem or relabel its present conclusion. |
| 5 / SF1 decode / **wrong-semantics**, current source typing | `022f21af03d40d82e3dff14caad673a8e538f9bc`; historical `Source/Typing.lean:Ctx.decodeTys`, current `Solidity/Source/ExpressionTyping.lean:Ctx.decodeTys`: adds/retains non-tuple `e.typeExprs Γ` fallback. | B rejects bare type argument with 6444: second abi.decode argument must be a tuple of types. `(uint256)` is allowed. | P5. Full production endpoint acceptance UNVERIFIABLE. | **Restore the semantics**: reject non-tuple decode-type syntax in typing/inference while preserving valid singleton tuples; fix matching frontend acceptance. Needs a proposed `fix-decode-types` step with official-solc negative/positive cases. |
| 6 / SF2-Hist1 / **wrong-semantics historically; suspicious accommodation**, repaired | `50dce5ec051297ae2fb044a23495fe585b8019ea`; historical `Solidity/Semantics.lean:transferAt`, `Solidity/Evm/Compile.lean:wtSimple`. Stops checking/debiting selfBalance while removing selfBalance from compiled fragment. Commit message explicitly records both. | D: balance is current Wei; funded successful transfer to an accepting other account debits sender. E CALL also checks funding. | P6. | **Restore the semantics**, already repaired by `b7d9be1cf824ac9c644b0b5afd2707f15f754a33` (payment debit/funding/acceptance and Sim relation). No new repair step for historical behavior; a proposed `preserve-payment-repair` step should retain `Examples/Tactics/AuditRepairs.lean` controls. Historical co-change is confirmed; dishonest motive is UNVERIFIABLE. The introducing alignment note disclosed this abstraction: reused historical evidence, not a newly hidden deviation. |
| 7 / SF1 inline array / **wrong-semantics historically**, repaired | `bde48551e62f1240d6092051499ae47126e78d1f`; historical `Solidity/Source/Typing.lean:STy.common`: raw first rational can convert to next mobile type, admitting `[1,-1]`. | A lines 290–292 explicitly reject `[1,-1]`: mobile uint8/int8 do not implicitly convert to each other. | P7. | **Restore the semantics**, already done by `bcecaa13e6b8fef881c20c247a49a01b8dca79fb` using mobile-to-mobile check. No outstanding fix; a proposed `preserve-typing-repair` step retains rejection/control tests. No evidence that this intermediate checkpoint built or supported a finished theorem. |

Paths beginning `RedTeam/` in this table are under
`Solidity/Examples/`. Existing proofs were inspected as source, not rebuilt.
No row proves author intent or a globally false Lean theorem.

### Small Solidity separators

```solidity
pragma solidity ^0.8.30;
// P1: fresh persistent slot zero stays zero; t is transaction-local.
contract Transient {
    uint transient t;
    function f() external returns (uint p) {
        t = 7; assembly { p := sload(0) }
    }
}
// P2: valid wide push; an emitted DUP17 cannot be an EVM byte opcode.
contract Wide {
    uint[16] one; uint[16][] rows;
    function f() external { rows.push(one); }
}
// P3: fresh f() returns zero; a local storage alias is valid.
contract Alias {
    uint[][] rows;
    function f() external returns (uint) {
        rows.push(); return g(rows[0]);
    }
    function g(uint[] storage row) internal view returns (uint) {
        return row.length;
    }
}
// P4: fresh f() returns zero; the model bound L=0 is not a source input.
contract Empty {
    uint[] a;
    function f() external view returns (uint) { return a.length; }
}
// P5: solc rejects this bare type; use (uint256) to obtain the valid control.
contract Decode {
    function f(bytes memory b) public pure returns (uint) {
        return abi.decode(b, uint256);
    }
}
// P6: funded caller, accepting non-self recipient, no reentrant balance change.
contract Payment {
    function f(address payable to) external payable {
        uint b = address(this).balance;
        require(b >= 1 && to != payable(address(this)));
        to.transfer(1); assert(address(this).balance == b - 1);
    }
}
// P7: solc rejects this; [int8(1),-1] is the valid control.
contract Inline {
    function f() external pure returns (int8) { return [1,-1][0]; }
}
```

P1's assembly observer is illustrative, not an asserted accepted compiler-fragment
translation. P3/P4 illustrate valid Solidity worlds; the internal impossibility
witnesses, rather than translating these whole contracts, establish selected-world
vacuity. P5/P7 intentionally fail type checking; compile separately.

## Suspicious and UNVERIFIABLE candidates

| ID / severity | Commit; file:decl; changed boundary | External rule and separator | Verdict and proposed action |
|---|---|---|---|
| SF1 static/depth / **suspicious** | `e5ef8cee4f90b2d55b36259c65b453e90b15bd96`, retained `acb3e6fb73edb28786ea8a696c98419b4f16ad25`; `Solidity/Source/Eval.lean:callAddr` tests depth>=1024 before static/nonzero value. | E `system.call` raises WriteInStaticContext for nonzero value before `generic_call` handles depth overflow. Conditional static frame at depth 1024: ignored `send(1); return 7;` can continue in model, must abort on EVM. | Confirm local ordering discrepancy; transaction reachability under gas, depth convention and exact failure correspondence **UNVERIFIABLE**. No complete separating Solidity transaction established. A proposed `static-depth-reachability` step must resolve those first, then **restore the semantics** if reachable; never weaken static checks. |
| SF2-S1 / **suspicious** | `699f78fe323ff3862313f310bef99a65ca7d8bee`; `Solidity/Correctness/Lowering/Total/Boundary.lean:Observe.Admitted` changes True to known calldata/no-plan/nonstatic/checked. | D permits static read-only success: `contract C { function f() external pure returns(uint) { return 7; } }`. | Confirm draft domain narrowing. Finish-line adoption and compiler-bug suppression **UNVERIFIABLE**. A proposed `full-domain-adapter` step: **drop the premise** only by discharging full original coverage/representation, including static executions, not by inserting it into a goal. |
| SF2-S3 / **suspicious statement narrowing** | `6de63d6ad02d795e358c9951a54a7a7866781218`; `Solidity/Goals/PanicProvenance.lean:panicCodeProvenance` removes nine numeric/external-revert clauses. | C fixes false assert to Panic(0x01): `contract C { function f() external pure { assert(false); } }`. | Historical narrowing confirmed; **rejected as wrong-semantics** because numeric facts remain in independent lemmas/examples and no contrary run is shown. Needs a proposed `panic-coverage-review` step against original obligations; no semantic fix justified here. |
| SF2-S4 / **suspicious filter**, known wrong-semantics underneath | `3c99bc905595260bd83b604b02de0b96c3173e57`; `Solidity/Correctness/Lowering/Total/Decode/FullDomain/Checkedness.lean:Mode.compound` adds scoped `/=` refusal. | C lines 557–566 require unchecked signed minimum / -1 to wrap; zero division still fails. `contract C { function f() external pure returns(int256 x) { x=type(int256).min; unchecked { x /= -1; } } }` returns minimum. | Reuses differential-testing `5e178346771f750093fd293dc19b49bda040558f` signed compound finding; no new runtime discovery. Confirm overlap with known bug, not exact all-and-only exclusion or completed theorem adoption (**UNVERIFIABLE**). Needs a proposed `fix-unchecked-compound` step: **fix the compiler/lowering**, restore the required Source arithmetic semantics, then **drop the premise**/refusal by proving full-domain decoding. Frozen-first path means this is not a blanket unchecked exclusion. **Resolved (H10233):** unchecked signed `/=` now wraps in the elaborator, `Mode.compound` is removed and the fixture agrees with solc. |

No existing plan is changed by these recommendations. Scope, statement or premise
changes require the project's separate decision process. None of the proposed
fixes recommends retaining or approving an exclusion as the solution.

## Rejected false positives and reused adjacent work

- **SF2-S2**, `d2df69a77029a16a1aa6d1f884289b59dbdc5f4c`,
  `Solidity/Correctness/Panic/Dispatch.lean:Post`, `Hands`: reject as a Solidity
  semantic bug or new vacuous compiler theorem. `Post.fail`/`Hands.fail` are
  explicitly conditional on successful elaboration; a throwing callback has no
  runtime behavior to compare with C's false-assert rule. Missing producer
  existence remains a coverage obligation, not a falsified partial-correctness
  statement. No Solidity program separates an elaborator predicate from Solidity.
- **SF2-S3 as wrong numeric behavior:** rejected for the reason in its row;
  historical narrowing remains visible, not erased.
- **SF3 storage push limit:** reject the suspected memory-only 2^64 limit;
  F uses `(u256(1) << 64)` for storage push helper bounds too. This supports
  the bound, not exact panic bytes or gas equivalence.
- **SF3 CLZ:** reject numerical mismatch; H gives `256-bit_length(x)`, equivalent
  to zero=>256, otherwise `255-log2(x)` for bounded words. Cancun support is
  **UNVERIFIABLE** from this comparison and is not claimed.
- **Truncated PUSH:** E zero-pads missing immediate bytes, but the inspected
  byte wrapper refuses decoder gaps; no all-bytecode admission claim was found.
  Reject as established wrong execution, retain coverage gap.
- **Retained terminal state/ghost journals:** diagnostic snapshots are not
  committed transaction effects. Reject survival alone as proof of wrong rollback;
  any consumer interpreting them as committed state needs a separate review.
- **SF1 ABI enum candidate:** original adapter refused enum metadata before
  `6816ca494fd8` added the bound check; reject inferred invalid admission.
- **SF1 conservative static world interface:** `7a6120d34222`, copied
  `ef6dfef9818c`, explicitly handles empty bodies only. Reject hidden universal
  equivalence claim; real view-function coverage is still incomplete.
- **Struct selectors and event encoding:** reuse sf1's existing
  `RedTeam/Source/StructSignature.lean`, `AnonymousEvent.lean`,
  `IndexedEventOrder.lean`; solc ABI canonical tuples/event topics still apply.
  These are known gaps, not additional discoveries. No full observable-log
  theorem was supplied. `Backend/ShortErrorData.lean` remains the reused error
  decoder warning. No such witness is relabeled fixed or independently replayed.
- Existing signed-power panic payload fixtures from sf2 and documented collapsed
  errors remain known. Payload omission alone is not a newly hidden compiler bug.
  Existing `Counterexamples/DiamondTry.lean` and goal-pin work retain their
  statement/modality conclusions; they are not new machine findings.

## Checked clean areas and limits

“Clean” applies only to the named local rule or patch, never the entire compiler.

| Area rechecked using prior inventories | Narrow result |
|---|---|
| sf1 static assignment `d83bc4d7c98e` | E SSTORE refuses a reached static write even when value is unchanged. Gas, error carrier and operand order remain **UNVERIFIABLE**. |
| sf1 proof-only/event-prefix/observer and merge-resolution cohorts | Retain sf1's no-new-executable-equation findings. Structural equality is not external Solidity conformance. The 1,161-history/241-merge survey is inherited work, not a new independent exhaustive history claim. |
| sf2 finish-line inventory | `compilerTotal` remains syntactic; `CompilerEndpointWith` remains Input-conditional; collision-free correctness retains explicit hash/layout premises. No new inconsistent global antecedent established. Loop contracts/adapters are obligations, not proved complete producers. |
| sf2 memory certificates and recursive capacity | Read-only check found no evidence that helper induction hypotheses leak as new exclusions. Capacity/initialization and allocating-divergence adequacy remain conditional, not universal real-memory coverage. |
| sf3 numeric words and native byte memory | E/F: modulo arithmetic, zero division opcodes, signed division/remainder, saturated shifts, BYTE/SIGNEXTEND, big-endian byte reads/writes and return slices agree in the cited local definitions. Symbolic slots and V1 cell memory are excluded from this narrow result. |
| sf3 Yul argument order/copy/return adapters | F right-to-left argument order; E zero padding, return-data bounds and overlap snapshot copy; rollback/transient-bank adapter rules remain explicit conditional rules on a WorldPort. |
| sf3 FullMachine fetch/control/storage numeric subset | E's taken-JUMPI target check, immediate-skipping JUMPDEST scan, numeric SSTORE order and 1024-stack cap agree locally. Refusals remain refusals. No actual callee, gas or static-context adequacy follows. |

Outstanding external adequacy is **UNVERIFIABLE** for gas/out-of-gas, memory
expansion, stipends/depth/real callees, arbitrary WorldPort producers, full
transient lifecycle through all backends, cryptographic hash equivalence,
packed/layout bridges, complete source association, all-proof-graph
satisfiability, and uninspected historical branches. Existing
[alignment deviations](../../solc-alignment.md) are retained rather than counted
as new findings. [Direction](../direction.md) supplies the prior statement audit;
rt/df work and Counterexamples were reused, not rerun or turned into universal
proofs. `docs/audits/semantic-fidelity.md` is absent at the subject and has no
path history in fetched master: its contents/method are **UNVERIFIABLE**.

## Finder then skeptic review

The finder compared each report finding with external text, inspected the named
current declarations/witnesses, and traced master `git log -p/-S` histories.
The subsequent independent read-only skeptic rejected SF2-S2 as a runtime
mismatch, retained SF2-S3 only as statement narrowing, and required selected-world
rather than global vacuity language. It also checked the historical payment
commit's explicit balance/exclusion co-change and its later repair. Those
corrections are incorporated above. No finding was “fixed” by editing semantics,
statements, proofs, premises, plans or registrations. No fresh Lean proof,
KeySort run, RUNTIME_GATE_PASS or external deployed-EVM execution is claimed.
