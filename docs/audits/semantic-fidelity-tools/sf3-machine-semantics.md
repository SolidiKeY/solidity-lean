# Machine semantic fidelity (sf3)

Audit subject: `203da071f130006167665108435788785007c44e`. This is a read-only
semantic audit, not a proof of Ethereum conformance. The audit's read-only rule forbids changes to
Lean files, the registered goal, premises, registration and plans. All audit
content stays under `docs/audits/semantic-fidelity-tools/`. A coordinator ruling explicitly authorizes
this lane to include only the generated catalog link to this report, using
`check-doc-navigation.py --write` and preserving unrelated entries. This scope
ruling supersedes an earlier one; it does not claim applied native scope or landing.
The review guard allows this generated output only with `--generated-catalog`
and checks it against the generator. In particular,
`Solidity.Goals.soundnessRedTeam` remains `Unstated`; this document does not
close that proposition.

## Result and method

No **new confirmed** compiler-hiding semantic change was found in the executable
machine definitions reviewed below. Two already established red-team findings
remain relevant; their existing witnesses are reused in the table. Neither
establishes a false Lean theorem or proves that a developer deliberately changed
semantics to excuse a compiler error. Unresolved external correspondence is
marked **UNVERIFIABLE**, never counted as clean.

Solidity meaning comes from the external references below. Repository compiler,
lowering and backend definitions are inspected only to identify the claimed
endpoint, implementation behavior and history, never as the authority for
Solidity meaning. “Clean” means the specified local value effect agrees with
that reference under the stated boundary, not that every surrounding theorem
has a satisfiable premise or that a whole deployed contract is correct.

Reused work: `docs/audits/direction.md` (statement and endpoint boundaries),
`docs/solc-alignment.md` (all listed deviations), the four files under
`Solidity/Counterexamples/`, and the relevant `Solidity/Examples/RedTeam/`
witnesses. `docs/audits/semantic-fidelity.md` is absent at the subject revision;
its path has no history in fetched `origin/master`. Its unavailable method
cannot be represented as reviewed. The requested question and the coordinator's standing rules govern this
report instead. The df EVM/Yul runners and model boundaries in
`scripts/differential-evm/usage.mjs` and `scripts/differential-yul/run.mjs`
were reused; no prior sample campaign is recast as a universal proof or rerun.

### External references

- **E:** [execution-specs, Cancun VM at
  95094cfed21c2397c2da6b5f51f64cfaf19e7d37](https://github.com/ethereum/execution-specs/tree/95094cfed21c2397c2da6b5f51f64cfaf19e7d37/src/ethereum/forks/cancun/vm).
  Relevant files: `instructions/arithmetic.py`, `bitwise.py`, `memory.py`,
  `storage.py`, `environment.py`, `system.py`, `control_flow.py`, `stack.py`,
  `keccak.py`, and `interpreter.py`. Cancun is used for transient-storage
  behavior; later-only builtins are not inferred to exist on Cancun.
- **E-O:** [execution-specs, Osaka bitwise instructions at the same pinned revision](https://github.com/ethereum/execution-specs/blob/95094cfed21c2397c2da6b5f51f64cfaf19e7d37/src/ethereum/forks/osaka/vm/instructions/bitwise.py#L248).
  `count_leading_zeros` pushes `256 - x.bit_length()`. The [Osaka dispatcher](https://github.com/ethereum/execution-specs/blob/95094cfed21c2397c2da6b5f51f64cfaf19e7d37/src/ethereum/forks/osaka/vm/instructions/__init__.py)
  assigns CLZ opcode `0x1e`; the pinned Cancun dispatcher has no CLZ entry.
  This reference is used only for the CLZ numeric result, not to infer
  Cancun or solc v0.8.30 admission, gas adequacy or emitted-byte execution.
- **Y:** [solc v0.8.30 Yul documentation](https://github.com/ethereum/solidity/blob/v0.8.30/docs/yul.rst),
  EVM Dialect opcode table and function argument evaluation. Arguments evaluate
  right to left; opcode values are 256-bit words; memory addresses are bytes.
- **S:** [solc v0.8.30 YulUtilFunctions.cpp](https://github.com/ethereum/solidity/blob/v0.8.30/libsolidity/codegen/YulUtilFunctions.cpp),
  particularly `storageArrayPushFunction`, `storageArrayPushZeroFunction`,
  and panic generation. Tag object: `73712a01b2de56d9ad91e3b6936f85c90cb7de36`.
- **T:** [solc v0.8.30 transient-storage documentation](https://github.com/ethereum/solidity/blob/v0.8.30/docs/contracts/transient-storage.rst).
  Transient state belongs to a distinct transaction-lifetime store; it is not
  persistent storage. E's transient-storage instructions supply the opcode rule.

## Findings retained from earlier work

These are reused findings, **not additional discoveries**. “Commit” distinguishes
the diagnostic witness from the older origin when that origin is known.

| ID / severity | Commit; file:declaration; change or retained behavior | Outside rule and precise separating behavior | Small Solidity separator / existing witness |
|---|---|---|---|
| SF3-R1 / wrong-semantics | Witness `c1269fb963835787a05a99c770bd51052f211a4e`; `Solidity/Evm/Machine.lean:Instr.step` accepts arbitrary positive DUP/SWAP indices. `Solidity/Evm/Compile.lean:pushCode` emits DUP17 for a 16-word element. The compiler/simulation work is rooted in `3662fc62fdff1469eb21d5452bb21b9a8bcf3acd`; this is not evidence that the later witness commit introduced the defect. | E's opcode dispatch admits DUP1–DUP16/SWAP1–SWAP16 only; Yul has no explicit DUP/SWAP statements. The model executes a generated instruction list with no corresponding DUP17 byte opcode. The existing theorem is about that model, not executable EVM bytes. | `contract C { uint[16] one; uint[16][] rows; function f() external { rows.push(one); } }` Existing `Solidity/Examples/RedTeam/Evm/Dup17.lean:pushWide_frag`, `pushWide_dup17`, `pushWide_runs`. This separates model instruction acceptance from bytecode representability, not two observed return values. |
| SF3-R2 / wrong-semantics | Witness `7c9c98bfacdc18851c53c8f798d189eb1ecc7258`; `Solidity/Evm/Machine.lean:Machine` has one store, and `Solidity/Evm/Repr.lean:ReprStore` represents all roots there. `compileProg` emits the same persistent SSTORE for transient and persistent roots. `ReprStore`'s all-root shape predates transient support; its current binder shape is attributed by blame to `dd3dd955a12bee599d799cb77de6352754286271`/`c4d69cc4f54dc7ae75ec3344b2057438ec45d05b`. A concrete typed re-admission point is `692a60cc9d2f2a7a87bc70a62410ce8254fe880c`: `Syntax/Raw.lean:Contract` adds transient roots and `Frontend/SolcJson/{Admission,Contract}.lean` removes blanket rejection, while the three Evm files are unchanged. Earliest-ever transient admission/regression remains **UNVERIFIABLE**; this attribution does not establish intent. | E/T require TSTORE to affect a separate store; persistent slot 0 must be unchanged and the transient value disappears at transaction end. Representing both roots in the one SSTORE bank makes the model theorem inadequate as a claim about real transient storage. | `contract C { uint transient t; function f() external returns (uint p) { t = 7; assembly { p := sload(0) } } }` On a fresh account solc/EVM returns 0; the existing witness proves the target store gets 7. The assembly observation illustrates the discrepancy; it is not claimed to be accepted by the same fragment. Reuse `Solidity/Examples/RedTeam/Backend/TransientSstore.lean:code_same`, `code_sstore`, `accepted`. |

No new **vacuous-theorem** classification is made: neither row supplies a proof
that the named theorem's premises are inconsistent. The separate prior
`Statements/GoalPinsUnsat.lean` and `Counterexamples/DiamondTry.lean` concern
other statement/modality issues and are not relabeled machine findings.
`Backend/ShortErrorData.lean` already records the short Error(string) decoder
issue; it is reused as an adjacent catch-payload warning, not rediscovered here.

## Checks found clean within their stated domain

| Definitions inspected | External requirement checked / result |
|---|---|
| `Evm/Machine.lean:Instr.step`, `sarWord`, `sgn`, `toWord` | E arithmetic/bitwise and Y: numeric ADD/SUB/MUL wrap modulo 2^256; DIV/MOD at zero return zero; signed division truncates toward zero, signed remainder takes dividend sign; minimum signed value divided by -1 wraps; SAR rounds negative values down and saturates to sign at counts >=256; SHL/SHR saturate to zero. Stack operands are top-first, including noncommutative operations. Symbolic slots are excluded from this numerical claim. |
| `Evm/MachineV2.lean:wordBytes`, `bytesWord`, `copyStep`, `callInStep` | Big-endian word serialization; RETURNDATACOPY checks natural `offset + length` against return buffer, even for zero length and offset beyond end; partial final writes preserve remaining bytes. Insufficient-balance CALLIN empties return buffer. Cell addressing and reply oracle remain explicit abstractions, not byte-addressed CALL equivalence. |
| `Evm/MachineV3.lean:memoryByteV3`, `memoryWriteByteV3`, `memoryReadV3`, `byteWordV3`, `signextendWordV3`, `calldataReadV3`, `InstrV3.step` | E/Y: native memory uses byte addresses, big-endian reads, low-byte MSTORE8 and correct unaligned writes; BYTE at index >=32 is zero; SIGNEXTEND at >=32 is identity; calldata past end is zero-padded without wrapping the natural source offset; RETURN/REVERT select exact bytes and stop execution. Embedded V1 memory still uses cells, as explicitly documented. |
| `Evm/Machine.lean:Lmax`; `Evm/Layout.lean:pushSlotCode` | S supplies `(u256(1) << 64)` as maxArrayLength for both storage-array push helper forms. The initial suspicion that 2^64 was a memory-only limit is rejected. Payload preservation is a separate boundary below. |
| `Yul/Words.lean:Pure.eval`, `signed`, `signextend`, `powWord` | Y/E arithmetic: wrapping, signed division/remainder, shift saturation, BYTE and SIGNEXTEND agree locally. ADDMOD/MULMOD use full intermediate precision before reduction; zero modulus gives zero. |
| `Yul/Words.lean:clz` | E-O (Osaka only): zero maps to 256; for nonzero `Word` values, `bit_length = log2 + 1`, so `255 - log2` equals `256 - bit_length`. The 256-bit bound prevents subtraction underflow, and the result fits a word. This is a local numeric comparison; Cancun has no CLZ opcode, and gas, fork admission and emitted-byte execution remain outside the claim. |
| `Yul/StatefulRun.lean:builtin`, `readWord`, `copyBytes`, `collect`, `run` | Y/E: byte memory, zero-padded calldata, exact return/revert bytes, return-data bounds, MCOPY reads the pre-operation source for overlap, reverted storage restored, arguments evaluate right to left. Unsupported instructions are refused rather than silently made successful. |
| `Yul/World/{Raw,Adapters,Frames,CallBuiltin}.lean:returnWindow`, `callOutput`, `copyReturndata`, `callAdapter`, `callPreflight`, `childContext`, `freshChild`, `complete`, `calleeAddress` | E/Y: calls replace the parent return buffer, output memory copies only min(capacity, actual output length), fresh children have empty return data; child revert restores writes/logs while preserving parent prefix. Static status is inherited, nonzero-value CALL in a static frame is rejected; DELEGATECALL retains storage address, sender and value. Call address is low 160 bits. These are adapter rules conditional on the supplied WorldPort. |
| `Yul/Views/WordMemory.lean`; Views/TransientSlots.lean (deleted; no longer checked); World/TransientTargetPort.lean (deleted; no longer checked) | E/T: big-endian word memory; separate account-indexed transient bank, static-write restriction, rollback and transaction reset retained. Source revert and target staticWrite carriers remain distinct; no gas/error equivalence follows. |
| `Backend/Passes/Bytes/FullMachine/{Effect,Checked,RawRun,Storage,Memory,Control,Transport,TerminalTransport}.lean` and underlying `Scalar/Slice`, `LabelExec/Step`, `Environment/{Observations,Crypto,Composition,LoadV2}`, `Failure/Slice`, `Creation/Execution`, `Jumpdest` | E: correct numeric arithmetic and key/value stack order; MLOAD/MSTORE/MSTORE8 byte effects; complete return/revert slice; JUMPI validates target only when taken; PUSH immediates are skipped when finding JUMPDEST; reached stack cap is 1024. STOP and falling off code give empty success. Supported underflow becomes fault; unsupported instructions/decoder gaps remain refusal. |
| `FullMachine/{Observation,ExitObservation,Accepted,SourceIntrinsic}.lean`; `Environment.cryptoStep`, `Environment.account` | Byte dispatch does not obtain its result from source execution. Rollback view is explicitly a projection, not a transaction execution proof. E keccak interface uses exact byte preimage and big-endian digest; BALANCE truncates address to 160 bits. Hash algorithm equivalence remains unproved here. |

All FullMachine definition headers were surveyed to distinguish execution
rules from representation predicates, emitters and transport proofs. Detailed
reads concentrated on the executable dependency chain above. This does not
claim a line-by-line proof review of the thousands of Evm/Yul transport and
scenario modules, nor an exhaustive search of every historical branch.

## History prioritized with the correctness work

Path histories and `git log origin/master -p -S` were used, not just current
comments. Reproducible search keys include `sarWord`, `def Lmax`,
`memoryWriteByteV3`, `m.calls`, `checkedEffect`, `storageStep`, `tmod`,
`returnWindow`, `parent.static`, `def clz`, `transientRoots`, and the frontend
transient-rejection text, scoped to the corresponding files above.
The inspected commits are on the published master history; the subject snapshot
remains the frozen base.

| Commit | Semantics and proof relationship / assessment |
|---|---|
| `968d99c4c05ae7da01c5db8fdaded764e79b46d5` | Adds SAR alongside Scalar agreement proofs. Its signed floor/sign-fill behavior agrees with E; no compiler-driven semantic weakening identified. |
| `25be8a5cd50a9dd42e0e237a17d94090019800df` and `44b97e345cec7367fc7746f508dee16a14f2efa4` | Introduce V2 return/revert bytes and then retain the ghost call journal on revert. The latter changes an observation carrier together with lemmas. Ghost execution history may survive as diagnostic data; actual world effects must roll back. No consumer proving committed effects survive was identified. External transaction adequacy remains UNVERIFIABLE. |
| `9e12b1069705cfe4ecfa0f945d06ef24e1413a5c`, `45c68d639c48daa0549a5597881ed97696d57792` | Add V3 for differential testing, then prove frozen-run preservation and clarify units. Native byte operations are independent; embeddings preserve the old abstract operations. This is not a proof that frozen calls or memory equal physical EVM execution. |
| `89bad2b29005bcc99f720369c3bc1bfdd114f1fd`, `f6bb2e9617afa77ed2aaa02cc22bb2b7d42d67b0`, `2ac3641e3391b59aab0043fe13e5fd538155631a` | Yul word/stateful runtime and later actual supplied CALLVALUE correction following df-yul. The correction moves toward Y/E, rather than redefining Solidity to fit generated code. |
| `bbcfbcda0a42537835c915096e4917ad9b251874` | Introduces `Solidity.Yul.clz` with syntax/checking and word semantics. Its zero case and `255 - log2` body agree numerically with E-O; focused master pickaxe/body history found no later body change. No Cancun, gas or bytecode adequacy follows. |
| `692a60cc9d2f2a7a87bc70a62410ce8254fe880c` | Adds typed transient roots and transaction reset, removes the frontend's blanket transient rejection, and preserves transient region text. `Evm/{Compile,Repr,Machine}.lean` is unchanged across this commit: scalar assignment still emits SSTORE and `ReprStore` covers every root in the one bank. This identifies a re-admission point relevant to SF3-R2, not the earliest-ever regression or a new finding. |
| `27edf5900b81fae1c5a485f2114c246c0585fc1b` | World adapters introduced with VY3/VY4 compilation work. Exactness lemmas retain external producer obligations. |
| `c8bca091719dbc2591d5a02bcfc1b391e2d0e29a`, `6f4960473d09285a1d8d32f35d9f5d07b1c75ba0`, `d43d8b85a567c594091e1046f3c762c9dc0e5fd7` | Numeric storage, raw full-state composition, then checked fault/refusal/stack/STOP policy with proofs. Support is classified before execution; failure does not retry another evaluator. No source-result oracle found. |
| `3cbd11ad49ae6d82e7d2878d62b7c205768dc0f1`, `9d58a1a024076464dfbf973f88bfb1bf54dfa267` | Versioned MLOAD support/range proofs preserve the older refusal explicitly. |
| `f8e4c26c85bc913d98e7a4c6c6ba543689ada28f`, `70e0c5d4f7ac6ae53cb546af3a9908d5f3f4f92c`, `dadd98efe8e7bceef6088c9dbec518f49aaa3bee`, `7ff080dfd48b4bd06714a2cc3fb196ad403ec9ff` | Scalar foundations, arithmetic/stack proofs and byte fetch history. Partial decoding is a retained coverage boundary; it is not all-bytecode adequacy. |

## UNVERIFIABLE and rejected candidates

- **Gas/out-of-gas and memory expansion — UNVERIFIABLE.** E charges opcode gas
  and expansion using the rounded memory-word size and quadratic cost. The
  older machines, StatefulRun and FullMachine are explicitly gasless.
  Output limits, recursion fuel and `checkedAdvance` budgets are not gas.
  `Checked.Diverges` quantifies an infinite trace; zero remaining budget is not
  divergence. A full chain claim needs an actual gas/expansion relation.
- **Calls — UNVERIFIABLE beyond the checked local adapter rules.** V1 CALL
  takes only value/address and never executes recipient code; V2 adds an oracle
  and bytes, not gas/depth or a real callee. The Yul WorldPort producer must
  justify gas cap/stipend, call-depth failure, balance transfer, exceptional
  halt and actual callee reachability. FullMachine refuses unsupported call
  opcodes. No external-world adequacy is inferred from exact adapter lemmas.
- **Storage/transient context — UNVERIFIABLE for FullMachine as a complete
  EVM.** SSTORE's static-frame prohibition, warmness, stipend check, refund and
  gas rules are absent from its state. Its numeric update alone is clean.
  FullMachine does not implement TLOAD/TSTORE. That absence is refusal, while
  SF3-R2 separately establishes an accepted old compiler path using the wrong
  bank; the two must not be conflated.
- **Keccak — UNVERIFIABLE universally.** Symbolic V1 `Slot.hash`/`Slot.data`
  assume distinct terms and unbounded offsets; they are not concrete modular
  hash addresses. `solc-alignment.md` already retains hash/layout premises.
  FullMachine's concrete preimage and output interface were checked; no proof
  against external Keccak implementation was supplied by this audit.
- **Panic payloads — documented abstraction, not a new finding.** V1
  `Layout.assertTop` uses payload-free revert, whereas S emits selector
  `0x4e487b71` plus a 32-byte code (overflow 0x11, division by zero 0x12,
  empty pop 0x31, bounds 0x32, resource 0x41). Exact panic catch equivalence
  cannot follow from V1/V2 lifting. `solc-alignment.md` already discloses
  collapsed failures; no additional hidden compiler bug was established.
- **Truncated PUSH — coverage refusal, not established wrong semantics.**
  E's PUSH reads missing immediate bytes as zero; `Creation.fetch` refuses
  missing bytes. FullMachine's checked wrapper explicitly retains decoder
  gaps as refusal. No all-bytecode theorem admitting such inputs was found.
- **Terminal snapshots/journals — not committed state.** V3/FullMachine retain
  diagnostic reached state on revert/fault; E rolls back transaction effects.
  Their comments explicitly distinguish those observations. Reclassifying
  these snapshots as committed world state would be wrong, but no such claim
  was established. The V2 phrase “revert does not undo for the environment”
  must be read with its explicitly ghost journal, not as permission to keep
  callee storage or transfers.
- **Other branches, whole proof-graph satisfiability and uninspected producer
  adequacy — UNVERIFIABLE.** History checks prioritize master and named
  proof-related commits. Prior direction statement work is reused rather
  than claiming a new global theorem-dependency or vacuity audit.

## Finder and skeptic disposition

The finder passes separated concrete value effects, prior witnesses and
external adequacy obligations. Independent read-only skeptic review retains
three distinctions: CLZ is numerically clean only under the explicit Osaka
reference, not Cancun/v0.8.30 admission; the DUP restriction belongs to EVM
dispatch, not Yul syntax; and the transient-store re-admission attribution
does not identify the earliest-ever regression. The CLZ comparison and the
concrete transient re-admission point were independently checked; neither
is a new compiler-hiding finding. The skeptic checked the call/return, rollback,
transient and word rules and found no further substantiated mismatch. Neither
review ran Lean or an external Solidity/EVM program. In particular the 2^64 suspicion
was rejected against S, and truncated PUSH and ghost-journal retention were
not promoted to compiler-hiding bugs. No Lean definition, statement or premise
was changed to make any check pass.

## Repeating this audit

Run `python3 -B docs/audits/semantic-fidelity-tools/sf3*/review.py --generated-catalog`
to check committed, staged, unstaged and untracked non-ignored paths against
the write scope, unchanged frozen semantic inputs and cited local commit
identities. Renames check both paths. These checks also run under Python
optimization (`-O`); ignored local build artifacts are outside this scope check. Without the opt-in the guard enforces the strict two-path
lease. The opt-in permits only the factory-requested catalog path and also
requires the navigation generator check to pass. Add `--history` to reproduce the focused master pickaxe
searches. This script checks review inputs, not semantic correctness; repeat
the human comparison against E/E-O/Y/S/T and the finder/skeptic review when inputs
change. Build output and handoff records are external evidence, not this
document or a substitute for the required repository gates.
