<!-- Generated from docs/module-map/examples.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# Examples
`Examples/Chains/` ([derivation rules](../../.claude/rules/derivations.md)): calculus-order printed chains; fresh names via `open scoped Solidity.Scoped`.

| Module | Its examples |
|---|---|
| `Examples/Chains/Storage.lean` | Storage writes and reads, roots, rebinding, index, `push`/`pop`, nonsimple paths, side effects in receiver and index. |
| `Examples/Chains/StorageArrays.lean`, `Examples/Chains/StorageDelete.lean` | The further storage array cases; storage `delete`. |
| `Examples/Chains/StorageCoverage.lean` | One chain per storage rule, from a concrete state. |
| `Examples/Chains/FixedLength.lean` | A fixed array's length: copied to a dynamic one (`fixedCopy`, `lenOnSaveFixedCopy`), deleted, an element pushed; each to `true` past the program but the push. |
| `Examples/Chains/Arithmetic.lean` | The compound storage update. |
| `Examples/Chains/Memory.lean`, `Examples/Chains/MemoryDelete.lean`, `Examples/Chains/MemoryArrays.lean` | Memory aliasing, writes and reads; memory `delete`; memory arrays. |
| `Examples/Chains/MemoryCoverage.lean` | One chain per memory rule, from a concrete state. |
| `Examples/Chains/StorageToMemory.lean`, `Examples/Chains/MemoryToStorage.lean` | The copies between the two, with lazy reads. |
| `Examples/Chains/Payment.lean` | `transfer` under the box: a literal amount, a nonsimple amount, a storage receiver. |
| `Examples/Tactics/CheckedBlock.lean` | `checked { … }`: an underflow refuted inside the block and valid outside it, what the block writes, guards discharged by the closer, `&&` and a loop's condition in evaluation order, a narrow type's `assert`; `ignoringOverflow { … }`: a diamond that holds only with the overflow assumed away. |
| `Examples/Tactics/Bytes.lean` | `bytesN`, `bytes` and `string` as solc runs them, on the elaborator's reading (`docs/semantic-gaps.md`, "Bytes and strings"): literals left-aligned, comparison, bitwise operators, indexing (out of range reverts), `.length`, conversions between sizes and to `uintM`, implicit widening; in state variables, mapping keys and values, parameters and returns. |
| `Examples/Tactics/Hashing.lean` | `keccak256` (one byte string hashed twice), `abi.encode`/`abi.encodePacked` layouts proved, `abi.decode`, the `concat`s and a dynamic encoding run (`#run`), a `mapping(string => uint)` keyed by the hash (`docs/semantic-gaps.md`, "Hashing and the ABI"). |
| `Examples/Tactics/HashingNames.lean` | `Names` (`mapping(string => uint) ids`), §3's contract of `Examples/Tactics/Hashing.lean`, light so that `Examples/DecisionHashes.lean` does not import the hashing examples. |
| `Examples/Tactics/AbiFeatures.lean` | Kernel ERC-7201/byte-roundtrip proofs, ABI layouts, type rejection and malformed decoder input regressions. |
| `Examples/Tactics/AbiFeaturesImport.lean` | Exact-solc-0.8.38 source fixture, namespace/ABI/recovery runs and a deliberately false assertion. |
| `Examples/Tactics/InheritedSelectorsImport.lean` | Exact-solc-0.8.38 fixture `tests/abi-0.8.38/InheritedSelectors.sol`: selectors, `abi.encodeCall` and external function values of overridden and inherited (renamed) functions, pinned; calls through external function values refused by name. |
| `Examples/Tactics/AbiHexCall.lean` | Exact-width source hex evidence, declaration-based encodeCall conversion, source execution/proof scripts and a false-property counterexample. |
| `Examples/Tactics/Recovery.lean` | Kernel generator/address reductions and valid/high-s/invalid/boundary recovery vectors. |
| `Examples/Tactics/RevertData.lean` | Revert data reaching a `catch` (`docs/semantic-gaps.md`, "Revert data"): a self-call's `require(false, "boom")` reason bound by `catch Error(string memory r)` and its bytes proved, two reasons over-approximated, `catch (bytes memory d)`, the run on a concrete state, `catchDataBox` pinned; a custom error of a symbolic argument (`symbolicCustom`, data known in part) and another contract's reason (`externalReason`, `Fml.allocAll`). |
| `Examples/Tactics/RevertFormulas.lean` | Revert data read in formulas (`dl!{ φ ↯ ψ }`): printers pinned, `revert(hex…)` reverting with `Error("boom")`, a top-level string reason reverting with no data, negative controls. |
| `Examples/Tactics/ComputedRevert.lean` | Exact execution certificates for computed reasons, alias writes, empty payloads and eager require arguments; nested catch executable guards and rejected assembly imports. |
| `Examples/Tactics/FunctionTypes.lean` | Internal function types on the elaborator's reading (`docs/semantic-gaps.md`, "Function types"): a value is its function's tag, a call through it a dispatch over the functions of its signature; in locals, parameters, returns, state variables and struct members; reference arguments (memory/storage arrays, nonrecursive structs) dispatched by reference with aliasing runs; tuple assignments with several value returns and struct memory returns through function values, non-name callees included; an unassigned value reverts when called, `delete`, `==`; external address/selector projection, guarded cancellation and overflow-rejection regressions. |
| `Examples/Tactics/MemoryReturns.lean` | Several returns with memory ones (`CallRet.rets`, `RetBinders.snocMem`): kernel-checked runs of a value and a memory return, two memory returns with aliasing of a returned parameter, the unassigned default, a rebound target, two fresh objects, `bytes memory`, an omitted target, a narrow element, the same through function values named and not (`fnTupleDispatch`), two calculus proofs of the value target, the printed program; storage returns among several, a target of another element width, a mismatched return location and a narrow element through a function value refused. |
| `Examples/Tactics/CleanTail.lean` | Dirty array tails (O6): `Tokens.dangling` reachable and not clean, a push recycling a dirty slot (`reused_slot_retains_value`), runs that repair it, and the boundaries refuted (`leaveDirty_boundary_rejected`, `interruptRepair_callback_boundary_rejected`). |
| `Examples/Tactics/Assumptions.lean` | Assumption records and policies (O10, O13): `pushRead` under `ValidA` with clean tails and refuted under `.solc`, `withdrawUnsafe` without and refuted with payment callbacks at one invariant, a legacy contract refuted under via-IR, policies refusing them (`pushRead_refused`, `withdrawUnsafe_refused`) and admitting by weakening (`solc_record_not_allowed`), the pinned profile and a via-IR profile that does not fit (`viaIR_profile_not_fits`, `legacy_record_not_valid_viaIR`), the CLI's small table (`table_verdicts`) and the exhaustive one read from `tests/cli/assumption-policies.txt` and checked against `Policy.verdict` (`checkLine`). |
| `Examples/Tactics/TailMode.lean` | The option of O6: `tokens.push()` read back proved under `ValidTail .clean` by `sol_prove` and `sol_decide` (`pushRead_clean`, `pushRead_clean_box`, `pushAlias_clean`), refuted under `.solc` at `Tokens.dangling` (`pushRead_solc_refuted`), and a dirty write of the program read back under either (`recycledWrite_solc`); as a contract's invariant (`Prog.exposesNone` decided, `pushRead_reachable`). |
| `Examples/Tactics/Reachable.lean` | O12's witnesses and controls. `Bag`, with a safe and a dirty interface: a recycled slot's default under `.reachable safeM` (`pushRead_validStart`) and the `withCallback` stub (`pushRead_withCallback`), refuted under `.any` at a non-entry dirty state, under the dirty interface (`dirty_refutes`) and under `Exec.top` (`top_refutes`); entry states after a commit and a rollback (`entry_after_add`, `entry_after_rollback`). `Counter`: the persistent invariant `x <= 10` by one box per entry gives `x != 11` (`never11`), not under `.any` (`never11_not_any`) or an interface adding `eleven()` (`eleven_refutes`); an entry state (`counter_entry`). |
| `Examples/Chains/CheckedArithmetic.lean`, `Examples/Chains/EvaluationOrder.lean` | Overflow reverts; the evaluation order of an indexed write. |

`Examples/Tactics/`: `⊨ᶠ dl!{ … }` via `sol_symex; sol_close` or `sol_decide`, `⊢ φ` via one `apply` per taclet, and runs:

| Module | What it shows |
|---|---|
| `Examples/Tactics/Tour.lean` | The running example end to end. |
| `Examples/Tactics/PushReceiver.lean` | Kernel-checked primitive push binding execution, dirty-slot behavior and old-target-index positive/false cases; native capture rule-name pins in both modalities and a simple-alias update pin. |
| `Examples/Tactics/NewArrays.lean` | Kernel execution checks for fresh primitive and nested arrays, allocation-size effects and target evaluation order, with false-value and empty-read cases. |
| `Examples/Tactics/Aggregates.lean` | Inline common typing, snapshot timing, aliasing, tuple captures, negative admission and kernel execution checks. |
| `Examples/Tactics/AggregatesImport.lean` | Pinned Solidity 0.8.38 aggregate fixture, imported nonvacuity runs and a symbolic literal proof. |
| `Examples/Tactics/AggregateSlices.lean` | Stable slice identities, endpoint/index effects, binary schedules and catchable bounds panic. |
| `Examples/Tactics/SliceCopies.lean` | Primitive slice materialization, internal frames, returns, storage and hash consumers; finite execution certificates lifted to the unbounded run; readonly and shape refusals. |
| `Examples/Tactics/SliceCopiesImport.lean` | Pinned modern Solidity 0.8.38 source regression for slice copies, calldata locations and non-array aliases. |
| `Examples/Tactics/SliceReferenceCopies.lean` | Both-pipeline source certificates for fixed primitive-row slice copying, independent aliases, rebinding, widths, lazy branches, bounds and nominal refusals. |
| `Examples/Tactics/StorageSteps.lean` | One storage statement form at a time, as `apply` walks. |
| `Examples/Tactics/StorageSuite.lean`, `Examples/Tactics/StorageDelete.lean`, `Examples/Tactics/LedgerDelete.lean` | solkey's taclet suite on storage; `delete`; a struct holding a mapping deleted. |
| `Examples/Tactics/Branch.lean`, `Examples/Tactics/Revert.lean` | Two-goal splits; box and diamond on `revert`, `require`, `assert` (a check: `[ assert(false); ] true` is not valid). |
| `Examples/Tactics/Join.lean` | The join after a conditional (`ifElseJoin`): `n` sequential `if (c) { x = x + 1; }` in `5n + 3` nodes and one leaf, pinned; the M6 family proved. |
| `Examples/Tactics/LoopNotices.lean` | Located literal-loop warnings with annotation/nesting/callee/import controls and unchanged diamond-result/refutation certificates; a pinned constructor-only source fixture. |
| `Examples/Tactics/JoinControls.lean` | Conditional-term notation, lazy branch evaluation, signed-offset reader controls and inhabited false bounds (AU03). |
| `Examples/Tactics/LongContext.lean` | Kernel long-array certificate with a supplied local in a nonempty peeled context; true supplied-candidate and missing-argument refusal controls. |
| `Examples/Tactics/PolySize.lean` | The size of symbolic execution (`docs/automation.md`, M8): `#proof_size` (nodes, branches, open goals, the largest leaf in `Fml.tmSize`) of sequential `if`s that both assign, literal-bounded loops under their invariants, and the two combined, pinned for small `k`. |
| `Examples/Tactics/CallSummary.lean` | A call by its callee's summary (`internalCallSummary`): the family `f₀(x) = x + 1`, `fₖ(x) = fₖ₋₁(fₖ₋₁(x))`, its walk pinned (one node per call, where inlining made `7·2^(k+1) − 3`), proved for `k = 1…6`; a callee whose body drops an owed value is inlined; the checked family `f₀(x) = x * 3` proved for `k = 1…5`, its leaf one call site at a time (`Calculus/LeafShare.lean`), a false leaf failing within the heartbeats, and the leaf of sixteen products evaluated whole (`triplingFourWhole`). |
| `Examples/Tactics/Payment.lean`, `Examples/Tactics/Net.lean` | `transfer` and `send` as `⊢` walks with checked sequents; the frame, the ledger's postconditions and the runs, a refused send's included. |
| `Examples/Tactics/Values.lean`, `Examples/Tactics/Operators.lean`, `Examples/Tactics/Checked.lean` | Operators, checked arithmetic, `−−`, bitwise, shifts, `unchecked`, `uint8` … `int248`, casts. |
| `Examples/Tactics/LocalBindings.lean` | Binding-local width/ABI metadata under shadowing, captures and parallel updates; nearest-binding refinement and metadata-independent formula binders. |
| `Examples/Tactics/Calls.lean`, `Examples/Tactics/CallOperands.lean`, `Examples/Tactics/Callback.lean`, `Examples/Tactics/TryCatch.lean`, `Examples/Tactics/Contracts.lean` | Internal calls, call-valued operands, callbacks (`ProvesC`), `try`/`catch`, calls by contract (`useContract`). |
| `Examples/Tactics/CallerModel.lean` | The caller-model lattice is strict (O11), one `Reentry` `setX` guarded by `locked`: `exit_none`/`exit_staticOnly` (the invariant owed on exit), `open_staticOnly`/`open_setX` (the lock free), `lock_setX`/`lock_any` (the lock taken); the lock judgment `setX_guards`, `setX_reachAny`; `lock_staticOnly` by `ValidM.weaken`. |
| `Examples/Tactics/CallExceptions.lean` | Source positive/negative regressions for eager error operands, failure priority, exact enum/unset-function panic payloads and rollback; ordinary and symbolic catch proofs plus admitted-state unset-alias counterexamples. |
| `Examples/Tactics/Recursion.lean` | Recursive functions (`Stmt.callRec`): a countdown, a recursive sum and two mutually recursive functions elaborated and run (`decide +kernel`); the countdown's box without panic and `add(x, y) == x + y` by contract, proved by induction over the frames (`rec_contract_by`, `RecContract.unroll`, `sol_symex_rec`); under the callback reading, a countdown after a value call and a recursion that calls back (`rec_auto_c`, `ProvesC.recContract`). |
| `Examples/Tactics/SelfCall.lean` | A `try` of the contract itself (`tryCallSelfBox`): the callee's writes and return seen on success, refuted under the oracle reading by a typed run; no code at address `0`. |
| `Examples/Tactics/Constructors.lean` | A deployment: `constructor(args);` with initializers, `Contract.deployT`, `#deploy`, and solkey's `{storage := mtSt ‖ …}` start closed by `sol_close_mt`; the obligations `problem!{constructor}` and `spec!{constructor}` (solkey's `Counter.sol`, `\old(net(a))` of `oldNet := mtSt`), the refusals, the initializer/modifier order, and what `sol_close_mt` leaves open. |
| `Examples/Tactics/Lifetime.lean` | Escrow lifetime safety, concrete payment/refund witnesses and persistent settlement possibility; rollback, time, payment, fresh-memory, exhaustion and failed-deployment regressions. |
| `Examples/Tactics/ContractWorld.lean` | Explicit factory, instance identity, funding, rollback, catch boundary and linked-context regressions for the typed world API. |
| `Examples/Tactics/ContractWorldSource.lean` | Restricted complete source new/try-new and linked storage-field mutation fragments, with environment-admission and positive/negative regressions. |
| `Examples/Tactics/TransientWorld.lean` | Kernel controls for delegate-owned transient cells, distinct instances, transaction reset and rollback of successful descendants. |
| `Examples/Tactics/TransientWorldSource.lean` | Both-pipeline closed transient factory targets composed as typed frames: owner isolation, dirty-entry/exit reset, caught/uncaught and later rollback, static refusals, source false controls and axiom audits. |
| `Examples/Tactics/Memory.lean`, `Examples/Tactics/CrossDomain.lean`, `Examples/Tactics/Theory.lean` | Memory, storage↔memory copies, the theory's rewriting. |
| `Examples/Tactics/SelectOnSaveConsr.lean` | Reading a write back through a `consr` path, by hand and in solkey's order. |
| `Examples/Tactics/Dangling.lean` | Historical dangling-resurrection formulas, refuted by kernel-checked initial-state counterexamples after the resetting-push migration; longer rounds retain storage-stack capacity regressions. |
| `Examples/Tactics/NestedArrays.lean` | Concrete storage histories closed by `sol_prove` (solkey's `Array*` shapes): a fixed matrix's row alias, its checked indices folded; thirteen pushes after a delete, past `normalizationDepth`. |
| `Examples/Tactics/ApplySteps.lean`, `Examples/Tactics/UpdateRules.lean`, `Examples/Tactics/Decide.lean`, `Examples/Tactics/TermTaclets.lean` | The proof style, update simplification, `sol_decide`, term taclets. |
| `Examples/Tactics/UpdRulesScoped.lean` | The scoped update rules and merges (`Fml.updAtS`, `Fml.simpUpdsS`, `Fml.mergeAtS`) computed by the kernel on `dl!{ … }` leaves, each entry point (`Fml.Valid.of_simpUpdsS`, `Fml.Valid.of_updAtS`, `Fml.Valid.of_mergeAtS`) used on a `⊨ᶠ` goal; `applyOnRigid` under the diamond on an alias to a root's field; a rule refused under a negation, and `Upd.seqPar` refusing a memory term after a storage write that the storage merge reads. |
| `Examples/Tactics/Specs.lean` | Clauses as obligations (`spec!{f}`, `sol_spec`) beyond the benchmarks. |
| `Examples/Tactics/Loops.lean` | `while`, `for`, `do … while`, `break`, `continue`, `return` in a loop: the lowering's shapes pinned, `#run` of loops, a concrete loop decided with fuel (`Prog.runF_approx`); loops proved by unwinding (`whileUnwind`, `loopExit`), solkey's two solc loop ports among them; by an invariant (`whileInvariantBox`, `whileInvariantDiamond`): a counting loop, a sum with a closed form, a loop with `break`, a walk and its proof tree. |
| `Solkey/QuantifiedDiamond.lean` | Separately pinned legacy/viaIR scalar quantified-loop imports, all eight obligations retained. |
| `Examples/Tactics/QuantifiedDiamond.lean` | Quantified scalar diamonds, for/continue, nonempty and false quantified posts, concrete successful-run witnesses and imported divergence controls in both pipelines. |
| `Examples/Tactics/LoopsImport.lean` | Loops from solc's AST (`tests/solc/Loops.sol`): the `/// @custom:key` clauses `scripts/solc-ast.mjs` reads from the source by the loop's `src` offset, printed above the loop by the front end (a clause over several `///` lines joined, as solkey's `KeyNatspec`); a `return` inside a loop lowered on import; five of its seven obligations proved, the two not proved named with why. |
| `Examples/Tactics/AllLeftLater.lean` | Quantified premises at a later universal index, a program local and an anonymised invariant-loop counter, through the public strategy and closer; proved and unavailable guard cases. |
| `Examples/Tactics/ArrayScans.lean` | Pinned-solc unsigned and signed ABI array scans, later loop-counter instances, box safety and a diamond termination proof with a supplied variant. |
| `Examples/Tactics/Rigid.lean` | A memory-writing diamond loop proved by bounded rigid branch pruning; forty self-doublings refuse before exponential substitution, contradictory unused premises conservatively retain both branches, and a division-by-zero prefix stays invalid. |
| `Examples/Tactics/SymbolicCounterexample.lean` | Counterexamples past every storage the search builds: a counting loop over a `2^255`-element array run in closed form (`Prog.runA` against `Prog.runF`), refuted by `sol_refute` where it overflows and where it ends late; a true property of the same loop not refuted. |
| `Examples/Tactics/OpenLoops.lean` | The original pinned-solc open-loop source and its three-row nested-memory binomial; the retained nine-row obligation is in `Examples/Tactics/OpenLoops/RowsNine.lean`, in the H109 slow library. |
| `Examples/Tactics/Nonlinear.lean` | Symbolic/strict/coefficient multiplication order for both signs, four-variable product bounds, compound and difference squares, budget/noise regressions and checked Solidity multiplication order. |
| `Examples/Tactics/Symex.lean` | `symex` on three programs, checked by the kernel (`Eq.refl`), printed. |
| `Examples/Tactics/Step.lean` | The arms of `Stmt.step` by rule family (storage, memory structs and arrays, arrays of mapping-holding structs, operators, payments, loops, calls, `try`): each program's `symex` kernel-checked (`Eq.refl`). |
| `Examples/Tactics/Rules.lean` | `#rule_of` pinned: the scoped rule a statement fires (an update, a hole's unfolding, a write, a branch, `revert`, a block, a loop's unwinding and exit). |
| `Examples/Tactics/Print.lean` | The scoped taclets printed as their rule lines, a block's `}`, and the strategy's formulas printed from their `Expr` as `Fml.show` prints them (calls, `try`, `send`, a loop invariant); the `branches`/`cases`/`inv`/`inline` premises; `Proves` goals as sequents. |
| `Examples/Tactics/Notation.lean` | `cdl!{}` pinned: parameters, updates' targets, branch scopes, errors; `#wp`/`#step` on scoped formulas. |
| `Examples/Tactics/DlNotation.lean` | `dl!{}` pinned (moved out of `Calculus/SurfaceNotation.lean`): the scoped `Fml C []`, with or without a modality (`elabDlAuto`); captures, connectives, memory objects, `where`, `dl![m]{}`, Lean formulas, chain-only spellings. |
| `Examples/Tactics/Chains.lean` | Scoped chains pinned: a step, a named step, several, a rewrite past the program, a branch run into its `}`, the box; `#derivation`, `#chain` (pasted back and checked), `#chain_rest`, `#last_line`, a `FreshNames` table, a chain proving `Fml.Valid`, and the chains the tactics write on `dl!{ … }` read scoped (`sol_chain?`, `#chain`, `sol_rws?`). |
| `Examples/Tactics/Spec.lean` | `cspec!{f}` and `cproblem!{constructor}` pinned on a contract with snapshots and a result; the deployment's in solkey's syntax. |
| `Examples/Tactics/CallbackStrategy.lean` | The strategy with callbacks: `withdrawSafe`, a value call, a `try` with and without `noCallback`, a gas-limited send then a `try`, an `if` on a condition that is not a local, a loop unwound and a payment's operand captured where they call back (`ProvesC.capture`, `ProvesC.loopExit`), by `sol_prove`; `sol_derive?`'s walks pinned. |
| `Examples/Tactics/CallbackRuns.lean` | The typed callback reading used: the deterministic run of a program that pays is a callback run (`Prog.exec_run`), and every callback run of one that does not is its deterministic run, decided by the kernel (`ExecP.forall_iff`); a send's three goals under `ProvesC`. |
| `Examples/Tactics/Derive.lean` | The scoped strategy tools pinned: `sol_prove`, `sol_symex`/`sol_close`, `sol_derive?`'s walk (replayed) and `sol_derive` on `Fml.Valid` goals, `sol_derive` leaving the leaves; `sol_prove` and a walk under `⊢ₖ` (`rule_admits`), and `sol_prove` refusing `loopFalse` there while it proves it under `⊢`. |
| `Examples/Tactics/ProofTree.lean` | The proof tree of a scoped goal pinned: `#proof_tree`, `#proof_node`, `#proof_tree_json` on `cdl!{}`. |
| `Examples/Tactics/Surface.lean` | The switch `open scoped Solidity.Scoped` pinned: the same text read inside the scope and outside it; the callback taclets printed. |
| `Examples/Tactics/Sequents.lean` | Scoped walks with checked `show sequent!{ … }` lines. |
| `Examples/Tactics/SolSpec.lean` | `Examples/Tactics/Specs.lean`'s obligations scoped and proved by the same `sol_spec`. |
| `Examples/Tactics/Boundaries.lean` | Pins typed external inputs, bounded ledger keys, segment composition and EVM word storage (including rejected ill-typed terms). |
| `Examples/Tactics/PushSuffixRun.lean` | Checks the native typed primitive push suffix runs and two-stage agreement on empty and recycled slots. |
| `Examples/Tactics/PushSuffixGuards.lean` | Checks outer DIV/MOD guards, signed zero typing and guarded pair quotation across an intermediate context. |
| `Examples/Tactics/PushSuffixRules.lean` | Checks all nine native push suffix rule premises, primitive-binding receiver capture, both complex storage-source captures, memory copy, twenty-six typed text roundtrips and the SolKey admission boundary for RHS and receiver capture. |
| `Examples/Tactics/PushSuffixSource.lean` | Imports the pinned Solidity push suffix fixture and checks signed/unsigned execution, indexed receiver order, recycled slots and arithmetic failures. |
| `Examples/Tactics/PushSource.lean` | Imports ten compiled primitive/reference push-source functions and checks copy independence, source effects, invalid indices, fresh-shaped source names and numbered capture-chain replay. |
| `Examples/Tactics/MemoryPush.lean` | Imports nine compiled memory-push functions and checks independent array/struct copies, recycled slots, changing receivers, complex memory-source capture, false-postcondition panics and invalid-source reversion; it refutes the old receiver-duplicating expansion. |
| `Examples/Tactics/StorageReturns.lean` | Pins seventeen elaborated storage-return source rows, twelve execution outcomes, sixteen closed-program printer checks (eight programs through both printers) and eight open-tail prefix/continuation checks. Direct push/pop call receivers use native capture; the imported effectful receiver also closes by `sol_prove`. |
| `Examples/Tactics/DeferredSource.lean` | Checks twenty-one kernel execution outcomes for the deferred-operand foundation: getter order, prefix failures, snapshots, caller locals, memory growth and explicit capture. It does not enable native effectful call-receiver syntax. |
| `Examples/Tactics/DeferredCallback.lean` | Checks nine deferred-capture callback cases, including resumed storage changing the pushed value, violated invariants suppressing a bad source, getter failure ordering and heap growth retained after scope end. |
| `Examples/Tactics/CallbackWk.lean` | Checks callback weakening with a fresh unset alias: resumed storage and allocation survive, violations propagate, and a prefix's memory temporary is dropped while the new alias remains. |
| `Examples/Tactics/CallbackUnwk.lean` | Recovers four explicit weakened callback runs: a push reads resumed storage and retains an allocation, a broken invariant propagates, a paying loop allocates and exits on its changed guard, and prefix scope exit retains the allocation after removing the temporary. |
| `Examples/Tactics/DeferredCorrespondence.lean` | Checks direct-to-capture resumed storage and allocation, unset getter precedence, prefix violation before a bad source, capture-to-direct resume, and a reference operand copied from allocated memory with the getter run once. |
| `Examples/Tactics/NativeDeferred.lean` | Checks six ordinary native outcomes: increments, getter failure, allocation, combined heap growth, caller-local mutation and memory-reference copy. |
| `Examples/Tactics/NativeDeferredSource.lean` | Checks four source programs and both printer roundtrips for canonical increment and primitive-call operands, including private scope exit. Empty deferred prefixes and private-local dependencies retain explicit fallback rendering; arbitrary prefixes do not have a reconstructed Solidity-expression spelling. |
| `Examples/Tactics/NativeDeferredCallback.lean` | Checks resumed storage/allocation, unset getter precedence, callback violation before a bad source and a copied memory reference through native callback clauses. |
| `Examples/Tactics/Nonvacuity.lean` | A normally returning program's true result proved and false result refuted and unprovable; strict primitive capture realizability and delayed landed-binder macro regressions. |
| `Examples/Tactics/Latex.lean` | Both LaTeX backends pinned: formulas, judgements, line breaking, proved chains, a derivation with the filter, `tests/solc/FixedLength.sol`'s obligation and derivation, the symbol table's coverage, definition links. |
| `Examples/Tactics/ProgramTrace.lean` | Checked program traces: capture order, read continuations, JSON rows, parameters, kernel submission, budget failure. |
| `Examples/Tactics/SelfPowerData.lean` | Both-pipeline concrete kernel executions for unsigned-power panic bytes in ordinary self-call frames, conditional/index ordering, rollback and negative expectations. |
| `Examples/ChainNotation.lean`, `Examples/ChainRewrites.lean`, `Examples/ExampleNames.lean` | How a chain is written and checked, its rewrite links, the printed names of fresh variables. |
| `Examples/ChainExpand.lean` | The expansion links past the program (`Calculus/ExpandLaws.lean`), the closer on the expanded lines, which types expand. |
| `Examples/ChainRewritesOpen.lean` | The rewrite links while the program is open, on the scoped line (`Calculus/RewriteScoped.lean`), a step of the strategy after them in the same chain. |
| `Examples/Notation.lean` | What taclets, premises and sequents print, pinned. |
| `Examples/Verify.lean`, `Tools.lean` | `#verify`, `#counterexample` and the other commands, pinned. |
| `Examples/ProofTree.lean` | The proof tree's commands, `sol_derive?` and `sol_prove?`, pinned. |
| `Examples/Benchmark/*.lean` | solkey's benchmark contracts with their `@custom:key` clauses proved (`Counter`, `SimpleStorage`, `Mapping`, `Purchase`, `Coin`, `EtherWallet`, `ERC20`), and `Syntax`, which pins what elaborates away (units, casts, events, errors, enums, struct constructors, modifiers). |
| `Examples/Tactics/SignedNumericImport.lean` | Both-pipeline signed numeric source controls, negative assertions and checked/unchecked width/parity regressions. |
| `Syntax/Numeric.lean` | Typed value composition for checked signed power, with distinct signed base and unsigned exponent. |
| `Examples/Tactics/Mutability.lean` | Witnesses and negative controls of the mutability metatheorems (`Theory/Mutability/`): decided `view`/`pure` premises, a write and a state read outside them breaking the conclusions, payable and value-free entries that commit. |
| `Examples/DecisionHashCore.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashFamilies.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashKeys.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashKinds.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashMixed.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashQuantifiers.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashThreeKinds.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashUpdates.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/DecisionHashesChecks.lean` | Bounded va1-decision checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/Tactics/StaticStorageCompatibility.lean` | Inhabited conditional frame, changed balance, reentry refusal and malformed decoder controls; no opaque static preservation assertion. |
| `Examples/Benchmark/Algorithms/BinarySearch.lean` | Sorted-array binary search; lower-bound variant proved, early-return form unknown. |
| `Examples/Benchmark/Algorithms/FastExponentiation.lean` | Repeated squaring; exact natural power target retained pending specification lowering. |
| `Examples/Benchmark/Algorithms/Fibonacci.lean` | Two-accumulator Fibonacci; exact recurrence target retained pending specification lowering. |
| `Examples/Benchmark/Algorithms/Division.lean` | Hoare's quotient by repeated subtraction; quotient bounds proved. |
| `Examples/Benchmark/Algorithms/FindIndex.lean` | First negative element; guard-form scan proved, early-return form unknown. |
| `Examples/Benchmark/Algorithms/Gcd.lean` | Euclid remainder loop; zero case and common-divisor characterization proved. |
| `Examples/Benchmark/Algorithms/InsertionSort.lean` | Small memory-array insertion sort; sortedness clauses and full permutation target. |
| `Examples/Benchmark/Algorithms/LeafKit.lean` | `algo_leaf` and range lemmas for the hand-closed loop leaves. |
| `Examples/Benchmark/Algorithms/LinearSearch.lean` | First matching index; guard-form search proved, early-return form unknown. |
| `Examples/Benchmark/Algorithms/Maximum.lean` | Nonempty-array maximum; upper bound and attained element proved. |
| `Examples/Benchmark/Algorithms/Reverse.lean` | In-place storage-array reversal; entry-state element and length specification. |
| `Examples/Benchmark/Algorithms/Sum.lean` | Array prefix sum; exact fold target retained pending specification lowering. |
| `Examples/Benchmark/Bytes/StringEquality.lean` | Pinned OpenZeppelin 5.3.0 `Strings.equal` (length check and `keccak256`). Natural clauses (equal contents give `true`; `true` gives equal lengths): unknown, `spec!` cannot name `string memory` parameters (error pinned). Two concrete runs proved. |
| `Examples/Benchmark/Bytes/ConcatLength.lean` | Solidity 0.8.28 docs `bytes.concat`/`string.concat` contract `C`; its two length `assert`s unknown (`sol_prove` exhausts heartbeats over byte-wise copies; needs a concat length rule). |
| `Examples/Benchmark/Bytes/ByteAt.lean` | Storage `bytes` index accessor: in-bounds result `data[i]` proved; normal termination implies `i < data.length` (out-of-bounds revert) proved. |
| `Examples/Benchmark/Bytes/HexDigit.lean` | OpenZeppelin 5.3.0 `HEX_DIGITS[value & 0xf]` lookup; ASCII digit clauses unknown (closer lacks mask-as-modulo and symbolic `bytes16` byte); two lookups proved concretely. |
| `Examples/Benchmark/Bytes/Bytes32Cast.lean` | `bytes32`/`uint256` explicit conversions (Solidity 0.8.28 docs): both conversions and both round trips proved (number equalities), byte order checked at one value. |
| `Examples/Benchmark/Bytes/EncodePackedLength.lean` | `abi.encodePacked` lengths: the ABI spec's documented 18-byte example and `int16, bytes1, uint16` at any arguments (5 bytes) proved. |
| `Examples/Benchmark/Bytes/SliceCopy.lean` | Calldata `bytes` slice copied to storage (Solidity 0.8.28 docs "Array Slices" and data-location copies): stored length clause unknown (`sol_prove` exhausts heartbeats; elementwise clause unstatable over calldata). |
| `Examples/Benchmark/DataStructures/BitMap.lean` | OpenZeppelin bitmap set; bucket frames proved, membership after set/unset unknown (bitwise laws). |
| `Examples/Benchmark/DataStructures/EnumerableSet.lean` | OpenZeppelin swap-and-pop set with inverse-index invariant; contains proved, add/remove unknown. |
| `Examples/Benchmark/DataStructures/LinkedList.lean` | Mapping-linked list insert/remove link consistency; node clearing proved, full specs unknown. |
| `Examples/Benchmark/DataStructures/Queue.lean` | OpenZeppelin two-index queue; front and slot components proved, int128 index advance unknown. |
| `Examples/Benchmark/DataStructures/RingBuffer.lean` | OpenZeppelin fixed-size circular buffer; push, count and last proved. |
| `Examples/Benchmark/DataStructures/Stack.lean` | Storage-array stack; top and length/top components proved, element frames unknown. |
| `Examples/Benchmark/Defi/ConstantProduct.lean` | Uniswap v2 zero-fee reserve kernel: `swap` proved by `sol_prove`, including exact reserve effects and nondecreasing k. No external token/callback claim. |
| `Examples/Benchmark/Defi/Escrow.lean` | OpenZeppelin v4.9.6 fixed-owner escrow: constructor and `depositsOf` proved by `sol_prove`; `deposit` (credit + owner frame) and `withdraw` (cleared credit, owner frame, oldNet debit/self-payment) proved by `sol_auto`. |
| `Examples/Benchmark/Defi/FixedRateVault.lean` | EIP-4626-inspired 1:1 native-asset accounting example (not the ERC4626 API): `withdraw` and deposit/withdraw round trip proved by `sol_prove`; `deposit` proved by `sol_auto`. |
| `Examples/Benchmark/Defi/RefundEscrow.lean` | OpenZeppelin v4.9.6 crowdfunding state machine: constructor, `close`, `enableRefunds` proved by `sol_prove`; `deposit` and `withdraw` proved by `sol_auto`. `beneficiaryWithdraw` unknown: state Closed proved separately, but nonself payment must leave balance zero; calculus pay balance-update rule missing (operational State.pay debits it). |
| `Examples/Benchmark/Defi/StakingRewards.lean` | Source-extracted staking reward calculator: both `rewardPerToken` (including zero supply) and `earned` proved, with original 1e18 scaling/truncation. Does not implement the source's complete token pool. |
| `Examples/Benchmark/Defi/WrappedEther.lean` | Solmate v6 WETH mint/burn/payment kernel with source unchecked arithmetic: both unqualified deposit/withdraw equations refuted over arbitrary typed stores by kernel-checked counterexample runs. Balance=max/supply=0 wraps the deposit balance; balance=1/supply=0 wraps the withdrawal supply. These are unreachable inconsistent source stores, not WETH exploits. Exact specification obligations retained; global supply invariant is absent from typed layout. |
| `Examples/Benchmark/Defi/StakingPool.lean` | H1710: full pinned staking pool source and IERC20 interface, unchanged except natural NatSpec clauses, via solc importer. Constructor and `setRewardsDuration` proved by `sol_prove`; `_min` and `lastTimeRewardApplicable` proved by `sol_auto`. `rewardPerToken` and `earned` unknown: conditional and nonlinear/division closure. `stake`, `withdraw`, `getReward` unknown: snapshot/mapping/accrual and foreign-call frame closure. All exact obligations retained. `notifyRewardAmount` unknown at admission: nested `rewardsToken.balanceOf` has no callable signature in this expression context; full source/clauses preserved, no replacement call. |
| `Examples/Benchmark/Defi/UniswapV2Library.lean` | Uniswap v2-periphery pricing library (0.3% fee), source arithmetic and requires: `quote` and `getAmountOut` proved. `getAmountIn` unknown: `amountOut < reserveOut` needs the no-underflow/nonzero-divisor facts of the checked `-` and `/` that returned. Output-below-reserve and (within `uint112`) k-nondecreasing obligations of `getAmountOut` unknown: nonlinear quotient bounds missing in the closer. |
| `Examples/Benchmark/Defi/VestingWallet.lean` | OpenZeppelin v4.9.6 linear Ether vesting wallet (`FixedPoint/Vesting.lean` has its accounting kernel): constructor and getters proved by `sol_prove`, the three-phase `_vestingSchedule` by `sol_auto` (clause sum at `uint64`). `vestedAmount` unknown: after-end leaf over the checked `balance + released()`. `releasable` and `release` unknown: no-underflow fact of the checked `-`, paid balance and `oldNet` debit. |
| `Examples/Benchmark/Defi/PaymentSplitter.lean` | OpenZeppelin v4.9.6 Ether payment splitter: `totalReleased`, `released`, `_pendingPayment`, `releasable`, `_addPayee` proved. `release` unknown: wrapped `+%` credit, paid balance and `oldNet` debit across two saves. Constructor unknown at admission: memory-array parameters are not read by its obligation (pinned by `#guard_msgs`). |
| `Examples/Benchmark/Defi/ERC4626.lean` | OpenZeppelin v4.9.6 ERC4626 share arithmetic with the virtual share/asset, holdings as a counter (not the ERC4626 API): both conversions, `deposit`, `redeem` proved. Deposit/redeem round trip (`b <= a`) and bounded share-price monotonicity unknown: floor-division laws missing in the closer. |
| `Examples/Benchmark/FixedPoint/WadMath.lean` | Morpho Blue v1.0.0 `MathLib` WAD mul/div rounded down/up: `wMulDown` rounding direction proved. `mulDivDown`, `mulDivUp`, `wDivDown`, `wDivUp` unknown: quotient-of-product bounds (`(n / d) * d <= n < (n / d + 1) * d`, `n` nonlinear) missing in the closer. Upper bounds written overflow-free (`n - q * d < d`); the literal `n < (q + 1) * d` is false at the uint256 edge. `wMulDown(x, 0) == 0` proved. |
| `Examples/Benchmark/FixedPoint/RayMath.lean` | Aave v2 `WadRayMath.rayMul`/`rayDiv`, round half up: both half-up obligations unknown (closer heartbeats in `simp`; same missing quotient bound). `rayMul(0, b) == 0` proved. |
| `Examples/Benchmark/FixedPoint/LinearInterest.lean` | Aave v2 `MathUtils.calculateLinearInterest`: index at least one ray and exactly `rate * Δt / year + ray` proved. |
| `Examples/Benchmark/FixedPoint/Vesting.lean` | OpenZeppelin v4.9.6 `VestingWallet` ether kernel: `vestingSchedule <= total` and `release` keeping `released` within total received unknown (missing `a * b / d <= a` for `b < d`). Nothing vested before start, everything past start + duration proved. |
| `Examples/Benchmark/FixedPoint/FeeSplit.lean` | OpenZeppelin v4.9.6 `PaymentSplitter._pendingPayment` plus two-payee harness: pro-rata bound and parts summing to at most the amount unknown (quotient bounds, `a / d + b / d <= (a + b) / d`). |
| `Examples/Benchmark/FixedPoint/BondingCurve.lean` | Ratimon linear curve `getPoolBalance` (PRB `UD60x18` ops in `uint256`), `buy` and added mirror `sell`: both proved. Buy/sell round trip unknown: equal `getPoolBalance` chains under different fresh names; `sol_close` hits `simp` recursion. |

### Complete-original governance admission review

This packet extends the retained governance original-source support boundary;
it supplies no implementation, approval or complete-original verification credit.
Every original-source verdict remains **UNKNOWN**. H16 Source ownership, H22
frozen ExtCall, the DutchAuction selfdestruct exclusion and the live model-leaves
scope remain unchanged. The parent must compose admission with the independent
observation and theorem packets and retain all remaining acceptance obligations.
The canonical `Solidity.Goals.benchmarkCorpus` remains read-only and Unstated;
this review does not bind its statement.

Reuse the retained `docs/module-map/examples.d/bc-gov-source-support.md` and
the H1735 producer inventory, whose retained bytes match SHA256
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`.
This is prerequisite evidence, not a rebuilt inventory or a replay of its old
lease/plan-edit instructions. Its five model obligations and the support
fragment's complete-original ledger remain intact.

#### Retained originals and their call sites

The retained report-4 packet at private evidence commit
`d919fb9ba95a59e0cf14384fda1d472b2e26d148` supplies seven primary source files,
59 primary explicit declaration records and a 13-file OpenZeppelin v4.9.6
import closure. All 20 source-file entries match the existing ledger's hashes and retained
checksum manifest; every relative OpenZeppelin import resolves within that closure.
This checks retained bytes, not upstream execution or a newly rebuilt inventory.
The original declaration ledger, including inherited/generated obligations,
is preserved. Detailed source anchors and provenance stay in private evidence.

| Retained original | Concrete admission requirement (original verdict UNKNOWN in every row) |
| --- | --- |
| MultiSigWallet | `submitTransaction(address,uint256,bytes memory)` stores arbitrary data; `executeTransaction(uint256)` sets executed before `transaction.to.call{value: transaction.value}(transaction.data)` and requires success. Empty-calldata send cannot replace this payload or its failure/rollback behavior. Arbitrary owner arrays, confirmations, revocation, getters and events remain obligations. |
| TimelockController | `execute(address,uint256,bytes calldata,bytes32,bytes32)` and batch execution reach `_execute(address,uint256,bytes calldata)` and `target.call{value:value}(data)`. Hashes, roles, predecessors, batches, post-call readiness, self-only delay changes and receiver interfaces remain required; explicit model IDs or owner-only transfers are insufficient. |
| DutchAuction | `buy() external payable` invokes `IERC721.transferFrom(address,address,uint256) external`, refunds with payable-address transfer, then `selfdestruct(seller)`. The interface's declaration is not active-contract callee association. The selfdestruct exclusion is preserved; sold/winner state or seller transfer is no substitute. |
| SimpleAuction (the selected EnglishAuction source) | `withdraw() external returns (bool)` uses payable(msg.sender).send(amount), restores pendingReturns on failure and returns false; `auctionEnd() external` marks ended, emits, then transfers highestBid to beneficiary. Typed scalar payment admission does not prove complete errors/events/callback/rollback observations. The separate BlindAuction example in the retained RST is not the selected contract. |
| Ballot (delegated voting) | `delegate(address) external` follows delegation chains with cycle guards and storage aliases; `winnerName() external view returns (bytes32)` calls winningProposal and reads stored proposal names. There is no low-level payment call to replace; omitting delegation, names or failure paths still fails complete-original coverage. |
| Ownable, Pausable and AccessControl | Retained inheritance and import closure include Context, IAccessControl, ERC165/IERC165, Strings and Math/SignedMath; Timelock also imports ERC721/ERC1155 receiver interfaces. Context._msgData() returns msg.data, explicitly excluded by Source member status; Strings/Math retain assembly bodies. Ownable.transferOwnership(address) changes ownership, not Ether balances. Modifiers, role administration, errors/events and inherited APIs must survive admission and elaboration. A flattened owner/storage model is insufficient. |

Ownable2Step and GovernorCounting original files and their complete import
closures are absent from this retained packet: their historical original
artifacts are **UNVERIFIABLE**, not reconstructed from local Lean/DSL fixtures
or fetched current replacements. Their support-fragment obligations remain
UNKNOWN. The 13-file closure does not certify these additional families.

#### Existing admission boundaries

Paths below are relative to `Solidity/`. These are distinct producers, not a
single certified source-to-model pipeline.

| Producer and existing declaration | Accepted/refused boundary |
| --- | --- |
| `Source/Resolve.lean`, `Env.resolve (E : Env) (locals : List String) (scope : Option String) (x : String) : Option Denot` | Locals, declarations, then builtin name recognition; no status check. `Builtin.status` excludes selfdestruct. `addressMemberStatus` excludes call/delegatecall/staticcall; the value option label does not admit a payload call. |
| `Source/Infer.lean`, `tryMagic`, `Typed.inferN`; `Source/ExpressionTyping.lean`, `Builtin.callTy` | Magic members require admitted member status, member type and context guards (including msg.value). Named builtin calls require admitted status and a successful call type. No selfdestruct call type is provided. Namespace recognition does not admit all namespace members. |
| `Source/ExpressionTyping.lean`, `Typed.transfer`, `Typed.send`; `Source/Infer.lean`, member-call arm | A payable-address receiver and one argument implicitly convertible to uint256 yield empty tuple / Boolean respectively. Nonpayable receiver, wrong arity/type or other address calls refuse. |
| `Source/ExpressionTyping.lean`, `Typed.extCall`, `Typed.extCallValue`, `extOverloads`, `Decl.fnSig` | Contract receiver, typed arguments, exactly one argument-compatible public/external overload and a signature yield `STy.ret rs`. The value variant additionally requires implicit uint256 value and payable mutability, with exactly the single named value option. This is typing, not foreign callee-closure certification. |
| `Syntax/Grammar.lean`, `expandStmt`; `Syntax/Raw.lean`, `RawStmt.send (T : Option RawTy) (x r a : RawExpr) (full : Bool)` | The special `(ok,) = r.call{value:a}("")` and Boolean-declaration forms produce send with full=true. Nonempty literal calldata is explicitly refused. The node has no payload field; bare discarded send is not read. |
| `Syntax/Scoped.lean`, `Stmt.transfer (r a : Val C Γ .uint) : Stmt C Γ Γ`, `Stmt.send (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) (full : Bool) : Stmt C Γ Γ` | Intrinsic payment operands are uint values, distinct from Source payable-address typing. `Syntax/Elab/Arms.lean` checks operands and the Boolean send destination. |
| `Syntax/Elab/Stmt.lean`, `callValueWith`, `elabValueCallWith` | External member dispatch looks up the function in active `C.funs` and requires primitive returns; missing function refuses. Empty-calldata self-receive specialization creates a receive call with no arguments, otherwise send with full=true (a model flag, not a physical-gas theorem). Neither path establishes arbitrary original payload or foreign API association. |

`Syntax/Scoped.lean` already defines `ExtCall (C : Contract) (Γ : Ctx)` with
`addr : Simple C Γ .uint`, `fn : Name`, `args : List (ExtArg C Γ)`,
`mode : CallMode`, and `invocation : InvocationId`. Its existence is not an
original payload producer law. The frozen oracle key ignores mode/invocation
(`StaticInvocation.inheritCall_key` in `Semantics/StaticInvocation.lean`),
but additive consumers already read them: `StaticInvocation.inheritCall`
propagates static mode, and `ExecS.static_tryOk_of_storage_frame` in
`Calculus/StaticInvocation.lean` requires mode and invocation-site hypotheses.
These conditional intrinsic frame/transport declarations do not authenticate
an original call site or establish payload/ABI association. No replacement
or extension is authorized here.
Raw/scoped require, assert, revert and revert-data paths are not selfdestruct.
`Stmt.assumeFalse` is explicitly non-source assumed-away execution and cannot
replace original termination.

`Source/ExpressionTyping.lean`, `Builtin.callTy` accepts require/assert of
one Boolean, require of Boolean plus stringy reason, and revert of zero
arguments or one stringy reason, returning `Option.some (.tuple [])`;
other shapes fall through to none. In `Syntax/Raw.lean`, `RawStmt.require`
and `RawStmt.assert` take `RawExpr`, `revert` has no argument and
`ret (e : Option RawExpr)` is lowered away during function inlining.
In `Syntax/Scoped.lean`, `Stmt.require`/`assert` take `Val C Γ .bool`
and return `Stmt C Γ Γ`; `revert` has that result without an operand,
while `revertData (d : List (RevPart C Γ))` carries encoded data.
`Syntax/Elab/Arms.lean`'s assertion, literal-message and custom-error branches retain
encoded panic/error data conditionally on selfFrame/retainFailureData;
outside that context they can reduce to plain failure. The separate revertReason
and revertRaw paths retain memory/literal byte data; this is not a blanket
claim that every reason is erased. Existing data-bearing
constructors therefore do not establish original error-observation preservation.
`Semantics/Run.lean` defines `TRes α := Except THalt α`, with THalt cases
revert, panic, diverge, exhausted and revertWith bytes. `THalt.data` returns
bytes only for revertWith. Exhaustion, divergence, revert and successful
return must not be relabelled as successful selfdestruct termination.

`Semantics/Run.lean` also defines `TRun.transfer (r a : Val C Γ .uint) :
TStep C Γ Γ` and `TRun.send (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) :
TStep C Γ Γ`. Both evaluate receiver then amount. `State.canPay` checks
funding and the send-key entry of the transaction's external response table
(absent entry or an ok response accepts when funded);
transfer refusal reverts, while `sendT` on refusal leaves balance/net unchanged and
sets the Boolean false. `ExtCall.keyT` constructs a typed receiver/name/argument
key, not original calldata bytes. These executable model definitions do not
prove physical gas, external-world response adequacy or original callback behavior.

#### Unapproved producer requirements

The audit `docs/audits/prior-art-lowering.md` (actual-output association/F3) requires association with the actual successful
producer output, including state/freshness and failure, rather than a selected
intrinsic program. The audit `docs/audits/frontend-interfaces.md` (CallChecks and Faithful) separates declaration-table
checks from authentic compiler execution and complete source resolution. The audit
`docs/audits/semantic-fidelity-tools/sf3-machine-semantics.md` (Calls and
Terminal snapshots/journals) retains gas/depth, real callee reachability,
payment rollback and terminal-observation adequacy as external obligations.
These audits supply review criteria, not laws for these governance originals.

Required signatures and laws remain open: complete pinned source/import-closure
to admitted declarations; admitted Source to actual elaborated output; actual
foreign receiver/callee and inherited ABI association; arbitrary payload and
return/error bytes; payment failure, rollback and callback observations; and
original termination/continuation observations. Their inputs, observations,
quantifiers and forward/backward PassCorrect obligations require owner review.
No signature, premise, semantic choice or exclusion is selected or frozen here.
Missing historical artifacts are **UNVERIFIABLE**, never reconstructed.

Required signature questions for the parent/owners (proposal content remains
unapproved; routing responses below supply no implementation authorization):

- **GOV-SIG-1** [Source/ExpressionTyping Typed.extCall; Syntax/Elab/Stmt callValueWith;
  H16/H22]: Which next-step review route establishes actual foreign-callee,
  import-closure and arbitrary-payload association while preserving frozen
  ExtCall and every original verdict UNKNOWN? **A:** commission owners to
  propose an association law over existing producers, with no implementation
  or semantic approval. **B:** defer that signature proposal and keep
  complete-original admission blocked.
- **GOV-SIG-2** [Syntax/Elab/Arms failure-data context; Semantics/Run THalt;
  DutchAuction exclusion]: Which next-step review route establishes transfer
  failure/rollback/callback and termination observations for complete originals?
  **A:** commission the separately owned observation/theorem packets to propose
  exact law inputs, outputs and forward/backward obligations, preserving the
  selfdestruct exclusion and all original verdicts UNKNOWN. **B:** defer those
  signature proposals and retain the original-observation gap.

The GOV-SIG-1 response applies R11 (H314, narrowed H1392): an additive
versioned v2 may be considered beside frozen v1, preserving every v1 body and
statement, with owner review and normal gates; changing v1 still requires a
question. This procedural route does not select or approve a signature,
semantic law, premise or exclusion. No v2 is defined by this packet.
The GOV-SIG-2 response (H7762) selects A through the existing separately
owned bc-gov-observation-review and bc-gov-contract-review packets, without
duplicate work. Their proposals still need separate approval; this supplies
no semantics, signature, premise or implementation approval and preserves
original UNKNOWN verdicts and the DutchAuction exclusion.
Neither routing response changes this lane's scope. These dependencies do not transfer the parent's ownership.

| Module | Its examples |
|---|---|

### Complete-original governance theorem contract — review proposal

This packet is **unfrozen and unapproved**. It proposes a theorem contract for
H7310 review through existing cards 2036/2045; it neither registers a new review
nor binds a theorem. `Solidity.Goals.benchmarkCorpus` remains `Unstated`, with its
example guard unchanged. Complete pinned originals and their full import
closures, every retained original specification and faithful executable
observations remain the subject. Unsupported components remain **UNKNOWN**.
The DutchAuction selfdestruct exclusion is unchanged.

The parent retains reconciliation with admission and observation findings and
all implementation, ownership, approval and acceptance obligations not assigned
to this packet. No producer lease, interface freeze or semantic selection follows
from this proposal. Reduced models, flattened contracts, omitted events, outcome
tags and sampled controls cannot discharge complete-original correctness.

#### Proposed statement and interface obligations

The proposed *governance component* of the eventual corpus theorem is the
following mathematical statement. Names in this display are proposed interface
roles, **not existing Lean declarations**, definitions or approved premises.
The parent must conjoin the other retained corpus components; this component
cannot replace the entire `benchmarkCorpus` goal.

```text
GovernanceOriginalCorrect :=
  ExactRetainedInventory(R, H1735) ∧
  ∀ c ∈ R,
    ∃ a : ProducedArtifacts(c),
      ProducedFromExactClosure(c, a) ∧
      CompleteAdmission(c, a) ∧
      ExactSpecTranslation(c, a) ∧
      FaithfulExecutableObservations(c, a) ∧
      (∀ s ∈ RetainedSpecifications(c), OriginalValid(c, s)) ∧
      (∀ s ∈ RetainedSpecifications(c), IntrinsicDerivation(a, translate(s))) ∧
      SourceToIntrinsicPassCorrect(c, a) ∧
      IntrinsicToCompilerEndpointPassCorrect(a) ∧
      EndpointToAssembledBytesPassCorrect(a) ∧
      ExactExternalExecutionBoundary(c, a)
```

This is a proposed exact conjunction, with the following required meanings for
its still-missing interfaces. Its existential artifacts and all producer,
admission, fidelity and proof facts are **conclusions to construct**, not
hypotheses permitting an empty accepted subset. `R` is the union of the historical roots/import closures and all later retained
governance originals/import closures, including Ownable2Step and
GovernorCountingSimple. Unresolved identities remain delivery obligations,
not removable members. It is not the set of contracts a checker accepts.
An unsupported member prevents closure. No implication of the form
“if accepted, then correct” may substitute for this conjunction.

* `ExactRetainedInventory` fixes original source bytes, versions, original
  declaration identities and full transitive import resolution, including
  inherited/generated APIs. It retains all specifications, modifiers,
  invariants, frames, old-state references, success/failure conditions and
  previously stated premises. The 59 explicit records are a lower bound, not
  the complete specification domain. Missing original natural specifications
  must be produced and reviewed; an empty specification list is not acceptable.
* `ProducedFromExactClosure` ties successful source parsing, resolution,
  elaboration, lowering, compiler endpoint, byte assembly and deployment to
  these same bytes and compilation settings. It supplies actual output
  equations and artifact identities at every edge. No hand-written model,
  arbitrary witness program or substituted external runtime qualifies.
* `CompleteAdmission` covers every retained declaration and reachable body,
  including inherited resolution, constructors, modifiers, getters, callbacks,
  receive/fallback behavior and library dependencies. It cannot infer admission
  from recognizing a name, a feature label, an observation-local status, or a
  successful unrelated sample. Retained exclusions are not erased: they leave
  this proposed full-original conjunction unproved.
* `OriginalValid(c,s)` quantifies over **all** original states, arguments,
  transaction sequences, callers, values, timestamps, external-call environments
  and resources allowed by the unchanged specification and semantic contract.
  For each such execution satisfying the original precondition, the original
  postcondition, invariant and frame obligations hold at their original
  observation points, with the original modality and termination requirements.
  Failure behavior is covered even where a success postcondition is conditional.
  No two-owner, direct-vote, empty-calldata, no-reentry or success-only premise
  is introduced. Resource exhaustion is not silently equated with success.
* `ExactSpecTranslation` identifies each original clause and its translated
  intrinsic obligation in both directions. `IntrinsicDerivation` requires an
  actual kernel-checked derivation of each such unchanged obligation; a Boolean
  verdict, missing obligation definition or proof of a projected clause is not
  a derivation. Faithful transport is required before an existing model proof
  contributes to `OriginalValid`.
* `FaithfulExecutableObservations` relates original execution to actual
  executable source and intrinsic semantics over every allowed execution and
  consistent resource prefix. Observations retain result and revert bytes,
  panic distinctions, storage and heap effects/aliasing, account balances and
  credits, call targets/value/calldata/returndata and callback order, emitted
  event topics/data/order, code existence and termination. Commit and rollback
  boundaries matter. No observer chosen merely to equate two outputs qualifies.
* Each `PassCorrect` component preserves **both** forward execution and backward
  observation obligations, environment soundness/surjectivity, admissibility,
  resource bounds and hash/other guards. Adjacent endpoints must be identical,
  with proved representation relations for the full observations. Existing
  `Allowed`, `Forward` and `Guard` conditions remain visible; obligations to
  establish them for the originals cannot be hidden in a new premise.
* `ExactExternalExecutionBoundary` separately records authentic pinned compiler
  and external EVM execution inputs/outputs, version/fork and resource settings,
  linking observations to the very assembled bytes. External test runs are
  evidence about those runs, not a universal proof. A universal external-EVM
  claim requires its own approved semantic correspondence and trust boundary;
  that boundary is currently UNKNOWN, not supplied by tests or this proposal.

The exact concrete types for original execution, faithful observation,
clause identity and authentic external execution need owner-reviewed deliveries.
This display is explicit about the required logical shape but is not an
elaborated Lean signature. Filling these roles, choosing semantics or binding
an exact Lean theorem requires the existing 2036/2045 review and parent
reconciliation. It must not be done by assigning convenient predicates to the
names above. H4692 standard fresh proof limits and all existing trust/resource
limits remain unchanged; no `sorry`, new axiom, `native_decide` or increased
`maxHeartbeats` is proposed.

#### Retained originals and declaration-to-obligation mapping

H1735 producer inventory SHA256
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`
points to private evidence commit
`d919fb9ba95a59e0cf14384fda1d472b2e26d148`, directory
`evidence/plan-bc-benchmark-corpus-1126/bc-governance/bc-governance-report-4`.
Its `full-source-obligations.json` retains seven source records, 59 explicit
function/declaration records and a 13-file OpenZeppelin import closure. These
identities define coverage obligations, not current leases or proof credit.
The historical pending registration action and model proof counts are not
current instructions or verdicts. Detailed source/hash evidence stays private
under H145. Missing historical material is UNVERIFIABLE and nonblocking for
this review, while the corresponding correctness obligation remains UNKNOWN.

All rows below require every conjunction component above. Original declaration
names are listed exhaustively for the seven retained records, grouped only to
make the missing interface/proof requirements readable. Candidate names use
prefix `Solidity.Examples.Benchmark.Governance.` followed by the model family;
**none discharges a full-original row today**.

| Original and all retained declarations | Required specification and executable observations | Existing candidate; missing producer/interface/proof |
| --- | --- | --- |
| Multisig: `constructor`, `receive`, `submitTransaction`, `confirmTransaction`, `executeTransaction`, `revokeConfirmation`, `getOwners`, `getTransactionCount`, `getTransaction` | Arbitrary valid owner lists and threshold; fresh transaction IDs; exact stored destination/value/payload and getters; owner authorization, one confirmation per owner, count/flag updates, revoke and threshold execution; deposits/events, external call success/failure, rollback and execution marking/order. | `Multisig.spec_constructor`, `spec_revoke`, `spec_execute` prove only the two-owner Ether model. `Multisig.submit_obligation` and `confirm_obligation` remain UNKNOWN (old count/fresh mapping index; old/new Boolean flag and owner disjunction). Need full arrays/structs/payload producer, foreign-call identity/dispatch and observation transport; getter/receive/event and arbitrary-owner proofs are absent here. |
| TimelockController: `constructor`, `receive`, `supportsInterface`, `isOperation`, `isOperationPending`, `isOperationReady`, `isOperationDone`, `getTimestamp`, `getMinDelay`, `hashOperation`, `hashOperationBatch` | Exact role initialization, administration, receiver/API responses; operation identity derived from ABI-encoded target(s), value(s), data, predecessor and salt; timestamp sentinel/state predicates and delay queries. | `Timelock.spec_constructor` covers the owner-only model initialization, not roles or imports. Need original bytes32/hash/ABI producers and predicates, complete role inheritance and views; no original declaration proof supplied. |
| TimelockController: `schedule`, `scheduleBatch`, `_schedule`, `cancel`, `execute`, `executeBatch`, `_execute`, `_beforeCall`, `_afterCall`, `updateDelay`, `onERC721Received`, `onERC1155Received`, `onERC1155BatchReceived` | Proposer/canceller/executor and open-role checks; minimum delay, batch lengths/order, predecessor readiness, call payload/value and callback/reentry effects, completion sentinel and rollback; scheduling/execution/cancellation/delay events, self-authorized delay update and receiver selectors. | `Timelock.spec_schedule`, `spec_cancel`, `spec_execute` prove explicit-ID owner-only Ether operations. Need full batch/hash/payload/admission and execution producer, inherited access rules and ordered call/event/failure proofs. The four model theorems do not discharge the 24 original declarations. |
| delegatedBallot (`Ballot`): `constructor`, `giveRightToVote`, `delegate`, `vote`, `winningProposal`, `winnerName` | Proposal-name storage and constructor loop, chairperson rights, voter weight and vote/delegate fields; transitive delegation, cycle/self checks, already-voted delegate tally or weight accumulation; weighted votes, proposal bounds, winning scan/ties and name return. | `Voting.spec_constructor`, `spec_giveRightToVote`, `spec_vote` prove the direct-vote variant. Need original structs/arrays/names, delegation traversal and complete queries, corresponding frames/old state and termination/observation proofs. |
| EnglishAuction (`SimpleAuction`): `constructor`, `bid`, `withdraw`, `auctionEnd` | Original time/value guards and error payloads; highest-bid replacement and old-bidder refund credit; send failure restores credit, success pays old credit; final payout once to beneficiary, exact ordered events and rollback. | `EnglishAuction.spec_constructor`, `spec_bid`, `spec_withdraw`, `spec_auctionEnd` are model theorems. Preserve full snapshot-dependent refund, oldNet/payment/failure-restoration and symbolic-recipient specifications. Need original error/event observations and faithful source transport; the historical pending status of the latter three model obligations is obsolete. |
| DutchAuction plus its `IERC721` interface: `transferFrom`, `constructor`, `getPrice`, `buy` | Immutable NFT/seller/token parameters, seven-day duration and discount floor, time-dependent price and expiry; actual NFT transfer with original caller/receiver/token, excess refund, seller funds and final code/termination behavior, including failed calls and rollback. | `DutchAuction.spec_constructor`, `spec_getPrice`; `buy_obligation` remains UNKNOWN. Need full external NFT interface and nonlinear refund proof. The sold/winner replacement and explicit price transfer do not model selfdestruct. Existing selfdestruct exclusion is unchanged and prevents full-original closure. |
| Ownable: `constructor`, `owner`, `_checkOwner`, `renounceOwnership`, `transferOwnership`, `_transferOwnership` | Context-derived sender, onlyOwner modifier and original error strings, zero-address checks, exact ownership mutation/event and inherited virtual dispatch; arbitrary allowed derived callers. | `Ownable.spec_constructor`, `spec_owner`, `spec_renounceOwnership`, `spec_transferOwnership`; `Ownable2Step.spec__transferOwnership` concerns its own flattened override only. Need original Context/inheritance/modifier/event producer and internal-function specifications/transport. |
| Pausable: `constructor`, `paused`, `_requireNotPaused`, `_requirePaused`, `_pause`, `_unpause` | Internal visibility, virtual calls, both pause modifiers and original errors; pause state, Context sender, Paused/Unpaused events and derived-contract call behavior. | `Pausable.spec_constructor`, `spec_paused`, `spec_pause`, `spec_unpause` prove the exposed model state machine. Need original internal API/modifier/Context/events and inherited execution proofs; public model methods cannot substitute for internal originals. |

Source identities are OpenZeppelin Contracts v4.9.6 for Ownable, Pausable and
TimelockController; Solidity v0.8.26 documentation for Ballot and SimpleAuction;
Cyfrin solidity-by-example revision
`5bcdca0239409d7336a07b66a6fca8d0bcc710e6` for multisig and DutchAuction.
The retained EnglishAuction RST selects **SimpleAuction**, not its separate
BlindAuction example. This preserves the existing selection, not a new exclusion.
The interface `transferFrom` is one of the four DutchAuction declaration records;
it must not disappear from the 59-record accounting.

#### Import closure and additional inherited OpenZeppelin obligations

The retained 13-file closure is listed below relative to OpenZeppelin v4.9.6
`contracts/`. Overloads are distinct by source declaration identity (line
numbers disambiguate the historical ledger), not collapsed by method name.
Duplicated root files in the closure retain the root obligations above.
For every row, original specifications and faithful executable observations
remain UNKNOWN; a library signature or interface-only record requires both
its specification and linkage to the actual resolved implementation/callee.

| Retained closure file | Declarations and obligations retained; candidate boundary |
| --- | --- |
| `access/AccessControl.sol` | `supportsInterface`, `hasRole`, `_checkRole` (97 and 108), `getRoleAdmin`, `grantRole`, `revokeRole`, `renounceRole`, `_setupRole`, `_setRoleAdmin`, `_grantRole`, `_revokeRole`; RoleData membership/admin storage, DEFAULT_ADMIN_ROLE, modifiers, formatted account/role errors, conditional RoleGranted/RoleRevoked and RoleAdminChanged events, ERC165 and Context. `AccessControl.spec_constructor`, `spec_hasRole`, `spec_getRoleAdmin` are reduced-model candidates; `grantRole_obligation`, `revokeRole_obligation`, `renounceRole_obligation` retain two-key frame gaps. The original abstract contract has no modeled deployer-grant constructor: do not transfer that model premise. |
| `access/IAccessControl.sol` | `hasRole`, `getRoleAdmin`, `grantRole`, `revokeRole`, `renounceRole` plus declared events and exact interface identities. Need linkage/specification correspondence to AccessControl, not duplicate proof credit. |
| `access/Ownable.sol` | All six original declarations above, constructor chain, onlyOwner, Context and OwnershipTransferred. Same bytes as retained root; all inheritance obligations survive deduplication. |
| `governance/TimelockController.sol` | All 24 original declarations above and inherited AccessControl/ERC165/receiver APIs, including constants/getters. Same root bytes, not a second simplified timelock. |
| `security/Pausable.sol` | All six original declarations above and modifiers, errors and events. Same root bytes. |
| `token/ERC1155/IERC1155Receiver.sol` | `onERC1155Received`, `onERC1155BatchReceived`, inherited IERC165; exact operator/from/id(s)/value(s)/data and required selectors. Need complete callback payload and result observation. |
| `token/ERC721/IERC721Receiver.sol` | `onERC721Received`; exact operator/from/tokenId/data and selector. This receiver is distinct from DutchAuction IERC721 transferFrom; neither proves NFT ownership transfer. |
| `utils/Context.sol` | `_msgSender`, `_msgData`, `_contextSuffixLength`; preserve virtual overrides and actual message context. Substitution with msg.sender or empty data needs proof, not an assumption. |
| `utils/Strings.sol` | `toString` (19,44), `toHexString` (51,60,75), `equal`; exact signed/unsigned/address encodings, width/padding, failure strings and byte comparison. Need original library translation and proofs; no matching governance declaration. |
| `utils/introspection/ERC165.sol`, `utils/introspection/IERC165.sol` | Each has `supportsInterface` with its distinct implementation/interface identity; preserve inherited overrides, interface IDs and return observations. No complete governance candidate. |
| `utils/math/Math.sol` | `max`, `min`, `average`, `ceilDiv`, `mulDiv` (55,139), `sqrt` (152,188), `log2` (199,241), `log10` (252,290), `log256` (303,333); retain all rounding modes, arithmetic/assembly paths and overflow/division errors. Need full admitted library body proofs and observation transport, not scalar examples. |
| `utils/math/SignedMath.sol` | `max`, `min`, `average`, `abs`; signed extremes and original unchecked arithmetic. Need original typed producer and faithful arithmetic/observation proofs. |

The ledger is not permission to stop at those files. Inherited/generated
obligations include constructors and ordering, modifier placeholder behavior,
state initializers, public variable/constant getters, overrides and super/C3
resolution, events/errors, receive/fallback dispatch, ABI boundaries and any
transitively resolved library or foreign-interface requirements.

Two further existing model families retain full-original obligations beyond
that historical seven-root/13-file ledger:

| Family | Retained original obligation and existing candidates |
| --- | --- |
| OpenZeppelin v4.9.6 Ownable2Step | `pendingOwner`, `transferOwnership`, `_transferOwnership`, `acceptOwnership`, OwnershipTransferStarted, and the complete inherited Ownable/Context closure (including constructor, owner, checks and renunciation). `Ownable2Step.spec__transferOwnership`, `spec_constructor`, `spec_owner`, `spec_pendingOwner`, `spec_transferOwnership`, `spec_acceptOwnership`, `spec_renounceOwnership` prove only the flattened model. Need original override, pending-clear/order, authorization and both ownership-event observations. |
| OpenZeppelin v4.9.6 GovernorCountingSimple | `COUNTING_MODE`, `hasVoted`, `proposalVotes`, `_quorumReached`, `_voteSucceeded`, `_countVote`, VoteType/ProposalVote storage, and the full Governor/import closure: proposal lifecycle and snapshots, quorum/weight sources, all inherited public/internal/overloaded APIs, signature voting, execution/cancellation, receiver support and vote/proposal events. `GovernorCounting.spec_hasVoted`, `spec_quorumReached`, `spec_voteSucceeded`, `spec_castVote` prove only the simplified storage/tally model. Need full retained dependency identity, concrete extension composition, complete source producer and original natural specifications; model quorumVotes and votingPower cannot replace snapshot quorum and the original supplied weight/params. |

The H1735 ledger does not enumerate original bytes or full import closures for
these last two families. Their historical complete inventory is UNVERIFIABLE
from that ledger; source citations in the existing model modules do not supply
it. The parent must retain/reconcile every additional original declaration and
closure before binding. This is a missing inventory/interface delivery, not a
new exclusion and not a reason to block this proposal. Neither the 59 count nor
the listed Governor APIs is asserted to exhaust those extensions.

#### Concrete proof reuse and remaining delivery requirements

`Solidity.Benchmark.corpus_verdicts`, named by the goal attribute, is not a
currently declared Lean theorem in this checkout. The target and its pin in
`Goals/BenchmarkCorpus.lean` and `Examples/Goals/BenchmarkCorpus.lean` explicitly
remain unstated. Existing corpus declarations do not fill that binding:

| Existing declaration/interface | Possible contribution and exact limit |
| --- | --- |
| `Solidity.Proves.sound`, `Proves.fmlValid`, `Proves.valid` | Interpret actual intrinsic sequent/spec derivations. Original-clause identity and faithful execution transport must be proved separately. |
| `Solidity.SpecPiecesContextV1`, `specPiecesWithContextV1` in `Calculus/SurfaceSpec.lean` | Same-computation declaration, ensures and posts equations can retain clause provenance; posts include invariants, ensures and frame. No complete-original parser/import-closure correctness follows. |
| `Solidity.Decide.decideGoal_sound`, `decideGoal_refutes` | Sound goal-local hash-premised validity (`Fml.ValidH`) or certified typed-state refutation of `holdsH`, not an unrestricted original-contract validity theorem. Unknown results must stay UNKNOWN. |
| `Solidity.Corpus.runs_of_run`, `diamond_of_runOk`, `runs_of_proved`, `diamond_of_proved`, `box_of_proved` | Typed execution/transport facts; imported proofs concern no-parameter obligations at initial storage with their wt/pre conditions. `Corpus.Diamond` admits exhaustion under decision 15; it is not universal normal termination. `Corpus.outcome` tags omit required observations. |
| `Solidity.Roadmap.G49Final.PassCorrect`, `PassCorrect.trans`, `PassList.fold`, `public_end_to_end` | Reuse both directions and environment/resource guards on identical full-observation endpoints. They compose supplied certificates, not missing original producers; the semantic fold alone does not establish all PublicCorrectness fields. |
| `Solidity.Interfaces.FrontendExecution` / `FrontendValidation` contracts | Separate authenticated external compiler execution from structural decoding/validation. Merely choosing metadata predicates that accept an input does not establish authentic execution or compiler semantics. |

Required deliveries remain: exact source/closure and clause identities;
complete successful admission and produced artifacts; reviewed full-observation
interfaces with original external-call associations; proofs for all retained
specifications and each forward/backward pass; assembly/byte identity and a
separate external execution trust argument. Source single-writer H16, frozen
Core ExtCall H22, explicit semantic/exclusion approval H117, current model-leaf
ownership, and the other review fragments are unchanged. Typed ExtCall already
exists; the gaps are faithful payload/interface production and linkage, not
blanket absence of external calls. Name recognition in `Source/Resolve.lean`
is distinct from admitted/type/context checks in `Source/Infer.lean` and from
observation-local status in `Frontend/Admission/RootObservations.lean`.

The audits `docs/audits/proof-coverage.md`,
`docs/audits/semantic-fidelity-tools/sf2-theorem-premises.md`,
`docs/audits/frontend-interfaces.md`, and `docs/audits/direction.md`
motivate keeping source,
intrinsic model, compiler endpoint, assembled bytes and external EVM claims
separate. Historical audit findings carry their stated revision boundaries;
they are not fresh kernel/runtime validation or automatic current defects.
The parent reviews this proposed conjunction together with admission and
observation findings on cards 2036/2045, reconciles exact disjoint owners and
approved interfaces, and retains every unassigned implementation and acceptance
obligation. Packet acceptance alone cannot close `benchmarkCorpus`.
| ``Theory/GovernanceLeaves/Snapshots.lean``, ``Examples/Benchmark/Governance/ModelLeaves.lean`` | **Snapshots:** Generic snapshot-index readback, observation restoration after clearing and restoring a slot, and exact payment debit against an unchanged ledger snapshot, including self-payment, and primitive observation/read transport. **ModelLeaves:** Component checks at the unchanged governance model fields for indexed initialization, alias-safe Boolean writes, refund restoration and snapshot payment debit; and the exact retained Multisig submit and confirm obligations. |

### Governance execution observation contract

This review supplements `bc-gov-source-support.md`;
it does not bind `Goals/BenchmarkCorpus.lean`, approve an interface, change H22,
or discharge complete-original verification. All original-source verdicts remain
**UNKNOWN**. The parent retains admission, exact-theorem composition, ownership
and acceptance; the separate model-leaves lane retains its proofs. H1735's
retained inventory hash is
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`;
the recovered inventory matches this hash. Any missing historical bytes are **UNVERIFIABLE**, nonblocking evidence, not a new
inventory, lease or exclusion.

#### Existing producers and consumers

Paths below are relative to `Solidity/`. These are existing signatures and
behavior, not proposed replacement APIs.

| Producer → consumer | Actual observation boundary |
| --- | --- |
| `Syntax/Scoped.lean`: `ExtCall (C : Contract) (Γ : Ctx)` has `addr : Simple C Γ .uint`, `fn : Name`, `args : List (ExtArg C Γ)`, `mode : CallMode`, `invocation : InvocationId`. `Semantics/Run.lean`: `ExtCall.keyT (σ : State C Γ) (c : ExtCall C Γ) : ExtKey`. | `ExtKey` contains evaluated address, function name and typed primitive `CallValue` arguments (bool/uint/int); it is not raw ABI calldata. `ExtCall.keyT_mode_invocation` proves that replacing both metadata fields leaves the key equal. Repeated equal calls therefore share an oracle entry; invocation-sensitive outcomes are not established. |
| `Syntax/Elab/Stmt.lean`: `extDispatchWith` and `callValueWith` → `extCallStmt` / typed `Stmt.tryCall`. | External function values split address and selector; candidates come from active `C.funs` and matching external type, with `#selector` fallback. Member dispatch looks up the named declaration in `C.funs`. This is not a foreign address-to-code/import-closure installation proof. |
| `Semantics/Run.lean`: `TRun.tryCall ... (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool) : TStep C Γ Γ`. | Address zero reverts. A recognized self-address with `self = true` runs the supplied body using `TRun.call`; otherwise `lookupBy (call.keyT σ) σ.tx.ext` supplies `ExtResult`. The oracle does not execute foreign storage, callbacks or logs. |
| `Semantics.lean`: `ExtResult.ok (data : List Word)`, `.error (reason : List UInt8)`, `.panic (code : Word)`, `.other (data : List UInt8)` → `Binders.decodeT {H : HTy} : {ρ : Ctx} → Binders ρ → List Word → TRes (TEnv C H ρ × List Word)`. | Success binds primitive returns; insufficient/ill-typed words revert, and `tryCall` ignores the returned remainder. Missing oracle entry reverts. Error/panic/other select distinct continuations. This is not arbitrary original returndata decoding. |
| `TRun.call (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (body : TStep C (rs ++ ps) Γf) : TStep C Γ Γ'`; `TStep C Γ Γ' = (σ : State C Γ) → TRes (Out C σ.H Γ')`. | Successful self-body state/heap growth and typed returns propagate while caller locals are restored. Failed self calls enter catch continuations at entry `σ`; revert data selects Error/Panic/other, panic uses `selfPanicCode`, exhaustion/divergence escape. `TRun.seq` propagates a halt without a successful `Out`; this is not independently a complete transaction/world rollback theorem. |
| `TRun.catchBytes ... (self : Bool) (σ : State C Γ) : TRes (List UInt8)` → `TRun.catchData ... (kind : CatchKind) ... : TStep C Γ Γ`. | Self-call data is obtained by rerunning the supplied body from entry; foreign data comes from the same oracle. `CatchKind.decode` distinguishes reason/raw bytes and bounds their length. Preserve these distinctions when connecting original errors; generic model `require` does not prove original custom-error bytes. |
| `sendKey (addr amt : PrimTy.uint.Denote) : ExtKey`; `State.canPay ... : Bool`; `State.pay ... : State C Γ` → `sendT ... : Out C σ.H Γ`, `TRun.send` and `TRun.transfer`. | Payment key is address, empty function name, and amount. Funding plus oracle acceptance controls payment (absent entry accepts); rejection returns false for send or reverts for transfer. Success debits self balance and subtracts from recipient `net`; self-payment needs funding but leaves both unchanged. No foreign ledger/storage or event trace is returned. |

`Syntax/Elab/Lower.lean` exports
`extCallStmt (r : RawExpr) (g : String) (as : List RawExpr)
(rs : List String) (res : Option (Var × PrimTy)) : ElabM RawStmt`:
ordinary calls generate bare revert in all three failure clauses, discarding
Error/Panic/other bytes rather than bubbling them. Explicit try/catch is a
separate path. `Syntax/Elab/Arms.lean` constructs ordinary calls with
`.call`/`.unknown`; narrow returns require a resolved syntactic self frame,
with source return arity/type compatibility and decode guards. Primitive
`Binders.decodeT` alone is not source-width/ABI adequacy.

`elabValueCallWith` uses the payment path for empty calldata, with a special
recognized-self `receive` body when available. It does not establish arbitrary
`bytes` payloads. Existing metadata producers must not be erased: e.g.
`Frontend/SolcJson/TryPanicCallMetadata.lean` exports
`originalCall : ExtCall C CallerCtx` and proves static mode/site 79 for its
retained source. This does not authenticate every governance invocation.
`Semantics/StaticInvocation.lean` separately exports `Exec`,
`Frame (mode : CallMode) (entry : State C Γ) (result : Outcome)
(visible : State C Γ) : Prop`, `Frame.storage` and `Frame.rollback`.
Their premises supply operational frames; they do not automatically connect
`TRun.tryCall` or original governance code to those frames. Static storage
preservation alone is not ledger/balance preservation (`Exec.credit`).
`Semantics/Callback.lean` also supplies `ExecS (J : StateInv C)` and
`State.havoc` for callback-sensitive execution under invariant premises;
deterministic `Run` and a model theorem do not silently discharge these premises.

#### Model exports and retained original obligations

In `Examples/Benchmark/Governance/Multisig.lean`, the namespace exports
`Multisig : Contract`, `spec_constructor`, `spec_revoke`, `spec_execute`, each
of type `⊢ spec!{ entrypoint }`, and the unproved `submit_obligation :=
spec!{ submit }`, `confirm_obligation := spec!{ confirm }`. The latter two remain
UNKNOWN. These `spec!` exports are conditional box obligations with their
range/layout/msg.value/invariant/requires premises and snapshot/payment setup
(`Calculus/SurfaceSpec.lean`), not unconditional successful completion. Constructor obligations instead start
from empty storage and assume neither layout nor invariant.
Submission must initialize mappings at the old count for both owners;
confirmation must retain the old/new Boolean flag, owner disjunction, aliases
and old count. Execution proves the model's old/new executed flag and threshold,
not the original transaction's arbitrary payload, callee effects or events.

`EnglishAuction.lean` exports `EnglishAuction : Contract` and
`spec_constructor`, `spec_bid`, `spec_withdraw`, `spec_auctionEnd :
⊢ spec!{ entrypoint }`. Bid preserves the old bidder's refund-key snapshot.
Withdrawal distinguishes true/zero credit from false/restored credit and keeps
`msg.sender != this` on its old-net payment equation; auctionEnd keeps
`beneficiary != this` on its payout equation. These proved model clauses do not
supply original error/event observations or justify removing recipient guards.

| Complete original family | Observation obligations still requiring a connection |
| --- | --- |
| MultiSigWallet | Arbitrary owner array and membership, transaction struct array and stored bytes, target/value/data association, confirmation/revocation and execution ordering, low-level success/failure and rollback (returndata is ignored; failure requires `tx failed`), receive/Deposit balance observations, getters and every original event. ExecuteTransaction follows the success check. The two-owner empty-calldata model is a control only. |
| TimelockController | Complete inherited role checks and role administration, operation hashing (including calldata), single/batch target-value-payload correspondence, salt/predecessor/delay/readiness/done state, callback/reentry ordering, call failure/rollback, return/error bytes and all scheduling/execution/cancellation/role/delay events. Preserve per-index CallExecuted, post-call readiness recheck, self-only updateDelay and receiver/interface selectors. Low-level returndata is discarded; failure requires `TimelockController: underlying transaction reverted`. Explicit model IDs and owner-only transfers do not substitute. |
| delegatedBallot | Delegation chains, cycle/self checks, delegated weights and already-voted branches, proposal-name storage, winning proposal/winner-name returns, authorization and revert observations; direct-voting model proofs do not discharge delegation. |
| SimpleAuction (EnglishAuction model) | Original time/ended guards and custom-error selectors/arguments, old-bidder credit accumulation, withdrawal false/restoration and true/payment results, beneficiary transfer failure with rollback of ended, HighestBidIncreased/AuctionEnded logs and their ordering (AuctionEnded precedes transfer and must roll back on failure). Retain AuctionAlreadyEnded(), BidNotHighEnough(highestBid), AuctionNotYetEnded(), AuctionEndAlreadyCalled(). Model require branches and omitted events are not observational equivalence. |
| DutchAuction | Original NFT ownership/approval/transfer interaction, price/refund and terminal effects; the existing selfdestruct exclusion is retained pending explicit approval. A substituted sold/winner state is not full-original credit. |
| Ownable, Pausable, Ownable2Step, AccessControl, GovernorCounting | Complete inherited OpenZeppelin import closures, context/caller association, internal and generated APIs, errors, events and transitions, role/interface and Governor dependencies. Governor._execute passes returndata to Address.verifyCallResult (including revert bubbling), unlike multisig/timelock low-level data discard; preserve proposal execution state and log rollback. Flattened fixtures and substituted context are insufficient. |

Every row retains the complete pinned original, metadata, import closure and
all original specifications; no unlisted member is excluded. Proposed joins
between source admission, typed calls, operational frames, model specifications
and compiler observations remain **unapproved and unfrozen**. Needed obligations
are faithful payload/return encoding, actual callee/code association, ordered
invocation and callback effects, complete storage/ledger/log observations and
failure rollback at the correct frame boundary. Preserve both directions of
PassCorrect and keep source, intrinsic model, compiler endpoint, assembled bytes
and external EVM evidence separate. Existing audits `docs/options.md` O1/O8,
`docs/semantic-gaps.md`, `docs/audits/proof-coverage.md` F5 and
`docs/audits/semantic-fidelity-tools/sf1-semantics-diffs.md` identify boundaries,
not governance execution proofs.

| Module | Its examples |
|---|---|

### Governance original-source support boundary

The governance model rows describe intrinsic models, not verification of the
complete original contracts. Complete original sources, metadata and full
executable models remain obligations (H1709/H1743). Unsupported original-source
behavior remains **UNKNOWN**, even where a reduced model has proved verdicts.

| Existing model | Complete-original obligation retained |
| --- | --- |
| `Examples/Benchmark/Governance/Multisig.lean` | Arbitrary owners, transaction payloads and original execution behavior; the fixed two-owner Ether/empty-calldata model is insufficient. |
| `Examples/Benchmark/Governance/Timelock.lean` | Roles, hashing, batches, predecessors and arbitrary calldata; explicit operation IDs and owner-only Ether transfers do not replace these behaviors. |
| `Examples/Benchmark/Governance/Voting.lean` | Full delegatedBallot, including delegation and proposal-name storage; direct voting does not discharge it. |
| `Examples/Benchmark/Governance/EnglishAuction.lean` | Original error and event behavior as well as refunds and final payout; model verdicts alone do not establish original-source support. |
| `Examples/Benchmark/Governance/DutchAuction.lean` | Original NFT interaction and sale behavior; the selfdestruct exclusion remains until explicitly approved. Substituted sold/winner state and transfers earn no full-original credit. |
| `Examples/Benchmark/Governance/Ownable.lean`, `Examples/Benchmark/Governance/Pausable.lean`, `Examples/Benchmark/Governance/Ownable2Step.lean` | Complete inherited OpenZeppelin contracts and original observations; flattening, substituted context and omitted events are not original-source verification. |
| `Examples/Benchmark/Governance/AccessControl.lean`, `Examples/Benchmark/Governance/GovernorCounting.lean` | Complete inherited OpenZeppelin behavior, including the original role/observation and Governor dependencies; simplified storage and entrypoints do not discharge it. |

These model paths identify coverage boundaries, not the hash-verified producer
inventory or a grant of producer ownership. H1735 permits registration only from
producer inventory SHA256
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`.
Exact disjoint producer ownership, a reviewed interface and explicitly approved
semantic/exclusion scope are prerequisites to implementation. This fragment
publishes no API and grants no implementation lease. H16 Source single-writer
ownership and H22 frozen Core ExtCall remain unchanged.

Typed ExtCall already exists. Empty-calldata grammar and dispatch through active
`C.funs` do not establish foreign/original payload support. Yul outcome tags,
model proofs and registration do not establish full-original coverage. Keep
source, intrinsic model, compiler endpoint, assembled bytes and external EVM
claims distinct, retaining forward and backward PassCorrect obligations.

In `Source/Resolve.lean`, `Env.resolve` recognizes builtin names without
checking `Status`; namespace-level admission does not admit every member.
The typed consumers in `Source/Infer.lean` also require admitted status,
a member or call type, and applicable context guards. Observation-local
status in `Frontend/Admission/RootObservations.lean` is separate from
callee-closure certification. Name recognition and feature labels therefore
do not establish whole-program acceptance or any compiler/EVM claim.

The target in `Goals/BenchmarkCorpus.lean` requires its own approved statement;
this documentation fragment neither supplies nor weakens that statement.
The statement drafting brief (H7310) is full-original correctness for complete
pinned contracts and import closures, faithful executable observations and every
retained original specification. Unsupported behavior prevents closure; sound
verdict reporting alone is insufficient. This brief is not a bound Lean statement
or approval to change interfaces, semantics or exclusions.
Project/review cards 2036/2045 remain open. No interface freeze, semantic change,
new exclusion or discharge of any existing obligation follows from this map.

#### Retained producer boundaries and approval dependencies

The H1735 inventory identified above is historical prerequisite evidence,
not a current lease or assignment record. Its old pending `plan-edit` action and
old governance lease must not be replayed as current instructions. The current
lease covers only this fragment; no goal-module edit is assigned here.
Registration alone supplies no coverage or completion credit for the originals.

Prerequisite reconciliation uses the existing native route and reuses registrations
for bounded, named Codex reviews/producers with exact disjoint scopes, including
`Goals/BenchmarkCorpus.lean` (H7326). This does not extend this fragment's lease.
Keep `benchmarkCorpus` Unstated and preserve its existing goal declaration and
difficulty until the separate semantic/interface/exact-theorem review authorizes
binding. A planner request or successful kick establishes neither allocation nor
permission to implement or bind a statement. Reconciliation preserves the complete
original obligations, UNKNOWN ledger and DutchAuction exclusion.

| Retained boundary | Existing producer paths requiring owner review | Required interface/approval boundary before implementation |
| --- | --- | --- |
| Original admission and termination/transfer | `Source/Resolve.lean`; `Syntax/Raw.lean`; `Syntax/Grammar.lean`; `Syntax/Scoped.lean`; `Syntax/Elab/Stmt.lean`; `Semantics/Run.lean` | Separate Source, syntax/elaboration, execution and corresponding calculus ownership must be made disjoint by the scheduler. Preserve the Source selfdestruct exclusion and H16/H22; review any proposed admission change and its complete termination/transfer observations before approval. A Yul outcome tag is insufficient. |
| Original payloads, foreign interfaces and APIs | `Syntax/Grammar.lean`; `Syntax/Elab/Stmt.lean`; `Semantics/Run.lean`, with Source admission reviewed by its single writer | Review the complete payload path and actual callee association, including arbitrary calldata and inherited APIs. Existing typed ExtCall, empty-calldata value calls and active-contract function lookup are not proof of foreign-interface support. No replacement interface is approved. |
| Snapshot/index/Boolean/payment model leaves | `Examples/Benchmark/Governance/Multisig.lean`; `Examples/Benchmark/Governance/EnglishAuction.lean`, with corresponding calculus/closer producers to be identified by their owners | Reuse existing generic interfaces and preserve full specifications, old-state snapshots, aliasing, recipient and failure-credit observations. The historical inventory identifies no exact disjoint calculus/closer file assignment; this map must not invent one. |

These rows overlap deliberately as dependency references, not proposed concurrent
write scopes. No current owner identity, child ID, published API or live
implementation writer is inferred from historical metadata. The native scheduler
must provide exact disjoint assignments and reviewed interface deliveries before
implementation; factory/decide retains administrative responsibility. Semantic
changes and exclusions still require explicit approval under H117. Frozen consumer
prompts, goals, scopes and leases are unchanged.

#### Retained model-obligation ledger

All five obligations from the historical inventory remain intact. The status
column describes the existing model declarations, not original-source execution,
compiler correctness, assembled bytes or external EVM validation.

| Obligation | Observation that must be preserved | Existing model declaration |
| --- | --- | --- |
| Multisig.submit | Fresh-ID mapping initialization at the old transaction count | `submit_obligation` remains UNKNOWN. |
| Multisig.confirm | Old/new Boolean flag, owner disjunction and old count | `confirm_obligation` remains UNKNOWN. |
| EnglishAuction.bid | Snapshot-dependent old-bidder refund key | `spec_bid` is already a theorem; the historical pending status is not current. |
| EnglishAuction.withdraw | Payment/oldNet and failure-credit restoration | `spec_withdraw` is already a theorem; retain its full specification. |
| EnglishAuction.auctionEnd | Symbolic recipient and oldNet | `spec_auctionEnd` is already a theorem; retain its full specification. |

The complete original-source support verdict for every family above remains
UNKNOWN. Neither these existing model theorems nor the historical count of
accepted model declarations discharges complete-original admission and execution.
Retain originals, their full import closure, explicit declarations and inherited
or generated obligations; flattened or reduced fixtures cannot replace them.

#### Model-leaf producer/consumer boundary

The model-leaves delivery declares the interfaces below separately from the
original model declarations in the ledger. These are delivered source declarations,
not an assertion that the modules are integrated or that their proofs have been
rechecked here. Paths are relative to `Solidity/`.

| Delivered producer declaration | Exact consumer and retained boundary |
| --- | --- |
| Theory/GovernanceLeaves/Snapshots.lean: `GovernanceLeaves.find_saved_snapshot_index` | Given numeric equality of current/captured indices and a successful `Storage.save`, obtains `after.find` at the captured index. The Multisig confirmations initialization and auction old-bidder refund checks instantiate it; successful writes remain hypotheses. |
| Same module: `mapping_same_value_reads` | Two observation-map writes of the same value preserve both reads, including aliased keys. The Multisig owner-flag component check adds no distinct-owner premise. This observation law alone is not the whole submit proof. |
| Same module: `restore_snapshot_observations` | Given the old read and successful clear/restore saves, concludes `restored.obs = before.obs`. The auction refund-restoration check consumes it; it does not assert storage representation equality or arbitrary callback rollback. |
| Same module: `pay_preserves_oldNet`, `pay_snapshot_debit` | Preserves the snapshot local; with `captured : σ.locV .oldNet snapshot = σ.net`, derives the exact recipient ledger debit, retaining the zero-debit self-payment branch. Withdraw and beneficiary-payment component checks instantiate it. Funding, recipient acceptance and callback success remain operational obligations. |
| Same module: `word_eq_getD` | Relates a primitive storage observation to its existing defaulted read. The private model consumer `write_preserves_same_read` combines it with successful-write and old-read premises, including aliasing; it does not turn a defaulted read into evidence that a storage entry exists. |
| Examples/Benchmark/Governance/ModelLeaves.lean: `ModelLeaves.submit_retained`, `ModelLeaves.confirm_retained` (under `Solidity.Examples.Benchmark.Governance`) | Declared conclusions are exactly `⊢ Multisig.submit_obligation` and `⊢ Multisig.confirm_obligation`. These consumers must retain every original premise; neither replaces the obligation definitions nor supplies an original Solidity execution bridge. |
| Same consumer module: auction specification examples | Consume `EnglishAuction.spec_bid`, `spec_withdraw` and `spec_auctionEnd` directly at `⊢ spec!{ bid }`, `⊢ spec!{ withdraw }` and `⊢ spec!{ auctionEnd }`. These are reuse of existing model proofs, not new full-original specifications. |

The reusable whole-obligation endpoints are the two `ModelLeaves` declarations,
not the private tactic helpers. `confirm_retained` invokes `closeSnapshotLeaf`,
which exposes the residuals and invokes the existing enrichment/read/finish
closers. `submit_retained` exposes residuals, normalizes direct reads, successful
writes and scalar index bounds, then uses the private
`write_preserves_same_read` with its two explicit premises. That helper consumes
`word_eq_getD`, `Storage.obs_write` and `CloseS.copyTo_word_ite`; it is not a new
public generic transport interface. The six component examples and three auction
specification examples are unnamed checks, not separately named proof exports.
A downstream consumer should use the exact retained public conclusions while
preserving their imported model definitions, rather than assuming that the six
generic leaves alone establish a whole function or importing private tactics.

Acceptance of this producer would discharge only the matching model proof
components. Complete-original admission, arbitrary foreign payload/callee
association, faithful state/log/return/failure observations, retained-specification
transport and the forward/backward compiler and external-execution obligations
still require their separate interfaces and proofs below. The generic observation
and payment leaves do not construct those interfaces. No proposed full-original
path is assigned to the model-leaves lane by this mapping.

#### Reconciled admission, observation and theorem interfaces

The sibling fragments `bc-gov-admission-review.md`,
`bc-gov-observation-review.md` and `bc-gov-contract-review.md` supply complementary requirements.
Their technical findings do not allocate implementation or approve a signature.
The theorem proposal is the governance component only; every other retained
corpus component remains required. Its proposed roles are not Lean declarations.

The joint boundary is complete retained source/import closure → actual admitted
and elaborated artifacts → faithful executable observations and clause-preserving
intrinsic derivations → compiler endpoint → assembled bytes → separately justified
external execution. Each arrow needs actual producer-output identity and its
own correctness connection. Recognized names, typed call nodes, selected models
and observation-local admission cannot replace any arrow.

Source lookup resolves the following potentially ambiguous joins:

* `Source/ExpressionTyping.lean`'s `extOverloads` and `Typed.extCall` require
  exactly one argument-compatible public/external overload; `extCallValue`
  additionally requires payable mutability and a uint256-compatible value.
  This is not a declaration-to-foreign-code association. `Source/Infer.lean`
  admission/context guards remain separate from `Source/Resolve.lean` recognition.
* `Syntax/Elab/Stmt.lean` dispatches through active `C.funs`;
  `Semantics/Run.lean`'s `ExtCall.keyT` uses receiver/name/primitive arguments.
  `ExtCall.keyT_mode_invocation` leaves that key unchanged when metadata changes.
  Static invocation consumers nevertheless use mode/site hypotheses. Neither
  erasing metadata nor treating it as complete invocation authentication is valid.
* `Syntax/Elab/Lower.lean`'s `extCallStmt` makes ordinary-call failure arms bare
  revert. Explicit catch/data paths are separate. `TRun.tryCall` uses an external
  response table for foreign calls, whereas its recognized self path runs the
  supplied body. Entry-state catch behavior and `TRun.seq` halt propagation do
  not prove transaction-wide foreign ledger/log/callback rollback.
* Payment acceptance in `State.canPay` includes a missing oracle entry when
  funded; a missing foreign-call entry in `TRun.tryCall` reverts. These distinct
  defaults must not be conflated into one external-world adequacy claim.
* `Roadmap/G49Final/PassCorrect.lean`'s `need_ok` uses source `Ready`
  (admissibility, Forward and Guard). Its `back` retains target Allowed,
  admissibility and Guard **without** an added backward Forward premise.
  Both directions, environment soundness/surjectivity and exact adjacent
  endpoints survive composition; the fold does not establish missing public
  correctness fields or original observation adequacy.

The retained seven roots/59 explicit records/13-file OpenZeppelin closure are
not the entire specification domain. Preserve the theorem packet's exhaustive
retained declaration table, inherited/generated obligations and all later
retained originals. Ownable2Step/GovernorCounting historical original bytes and
full closures remain UNVERIFIABLE where absent; their correctness obligations
remain UNKNOWN. The observation packet's Governor revert-bubbling requirement
is a retained requirement to authenticate against that delivery, not proof of
recovered Governor bytes. SimpleAuction is the selected EnglishAuction original;
BlindAuction is not its substitute. DutchAuction's IERC721.transferFrom identity
is distinct from the Timelock ERC721 receiver API. Imported Strings/Math library
bodies remain closure obligations without being misclassified as base contracts.

#### Source horizon observations required by governance consumers

`Correctness/Lowering/Total/ExecutionObservation/Exhaustion.lean` supplies a
concrete producer for the resource distinction in the execution-observation row
below. In its `ExecutionObservation.Exhaustion` namespace, `ExhaustedAt a e n`
is timeout at one Source evaluation horizon; `RefusedAt` is assumption refusal,
not that timeout. `OrdinaryAt` retains the whole non-timeout result and state,
including success, revert, panic-encoded revert and stuck. `classify` and
`ExhaustedAt.distinct` prevent conflating these outcomes.

For the same `AnnotationInputProposal.Input` and `Env`, `OrdinaryAt.stable`
and `OrdinaryAt.unique` relate completed horizons. `actual_eq_none_iff`
identifies absent horizon-independent `actual` precisely with `Unresolved`
(all horizons time out), not with a single exhausted run or a proved divergence.
`ordinaryAt_iff_actual` requires the chosen horizon to have completed;
`RefusedAt.actual_refusal` preserves refusal origin and states. A governance
consumer must identify the actual admitted program/environment and preserve
these distinctions when constructing its full observations; the laws do not
supply that admission or the missing ordered foreign-call/log correspondence.

The legacy `source_exhausted_iff` and `source_unresolved_iff` connect this
vocabulary to the unannotated lossless Source executor. They do not connect it
to intrinsic `THalt.exhausted` or prove Source-to-target correspondence.
Neither these laws nor their use in a future governance consumer discharges
`lowerLoopsCorrect`, either direction of the retained pass obligations, or the
full-original termination/exclusion requirements. No new owner or interface
approval follows from this reusable producer.

#### Exact specification-compilation output required for transport

`Calculus/SurfaceSpec.lean`'s `SpecPiecesContextV1 C name` records the selected
intrinsic declaration equation, a post context, compiled ensures, and
`legacy` posts equal to `invariants ++ ensures ++ frame`. These are typed
compilation facts, not an association with original Solidity bytes or clauses.
The record alone does not authenticate every invariant/frame, premise, update
or call component: use the actual `specPiecesWithContextV1` output equation,
with the same freshness context, when consuming those components separately.
`specPiecesWithContextV1` can refuse missing declarations, `skip`, unsupported
reference returns and other invalid inputs; a refusal cannot remove an original
obligation from the retained domain.

`Calculus/Spec.lean`'s `SpecModalContextV1` additionally records the successful
`SProg.chain`, output names/context, compiled post conjunction and box formula.
`specObligationWithContextV1` builds the closed implication from the actual
preconditions and body, inserting the resolved snapshot/payment update when
nonempty. A transport consumer must retain this output, including parameter
binders, old storage/ledger, payable booking, invariants and assignable frame;
a proof of the compiled ensures alone is not the whole obligation.

In particular, merely supplying a value of `SpecObligationContextV1 C name`
is insufficient: its `formula` field has no record-level equation tying it to
its `pieces` and `modal`. The required connection is the actual successful
producer equation `specObligationWithContextV1 C name = .ok context` (or a
proved equivalent), not an arbitrary record with plausible fields.
`specObligationWithContextV1_forget` then connects that output's formula to
`specObligation C name`; it does not authenticate a manually selected formula.
This is a consumer provenance requirement, not a change to the frozen record.

The proposed SpecTransportV2 consumer must therefore connect retained original
clause/declaration identity to that exact compilation output and to a derivation
of the same formula under the actual `Proves` contract, rule set and hypotheses.
Original-clause semantics and faithful execution correspondence are still needed
to transport validity in both required directions. None of the context records
or forget equations supplies that missing original-source correspondence.

#### Candidate disjoint delivery map (unallocated, unapproved)

All paths below are relative to `Solidity/`. New candidate paths are design
proposals, not existing exports, registrations, leases or owner assignments.
Candidate destinations are written as plain text, not citations to existing files.
They separate delivery surfaces; they do not establish that additive files alone
can implement missing language/semantic support. Existing producer files above
remain dependencies under their existing ownership. Any required change to
Source must use its H16 single writer; any frozen-v1 change needs a separate
scope decision. R11's possible additive v2 route does not approve these designs.

| Missing obligation | Required producer → consumer interface | Exact candidate new delivery paths |
| --- | --- | --- |
| Complete original identity, imports and nonempty original specification domain, including the two missing historical families | Retained bytes/declaration identities/full resolved closure and clause identities → admission, transport and every family proof. Missing historical evidence remains UNVERIFIABLE; unresolved identities cannot be deleted from the domain. | Interfaces/Governance/InventoryV2.lean |
| Complete admission and actual produced artifacts | Exact closure → successful parser/resolver/elaborator output equations for every declaration/reachable body, modifiers, inheritance, getters, libraries and receive/fallback; delivered to call association, transport and passes. Review against existing Resolve/Infer/ExpressionTyping and Raw/Grammar/Scoped/Elab, not a feature-label certificate. | Frontend/Governance/AdmissionV2.lean |
| Arbitrary payload, foreign API and invocation association | Actual admitted/elaborated output plus resolved receiver/code/ABI → target/value/calldata/return/error and invocation association consumed by observations and source-to-intrinsic correctness. Preserve all frozen ExtCall fields and consumers; empty calldata is only a control. | Frontend/Governance/CallAssociationV2.lean |
| Faithful execution and termination observations | Original and actual executable semantics over all allowed states/sequences/resources → full storage/heap/aliasing, account/credit, ordered call/callback/log, return/error/panic and code/termination observations, including correct commit/rollback boundaries. Consumed by specification transport and both pass directions. Preserve selfdestruct exclusion; no terminal substitution is proposed. | Semantics/Governance/ObservationsV2.lean |
| Original clause identity and faithful proof reuse | Exact original clauses and actual intrinsic obligations plus observation correspondence → bidirectional clause translation and transport of kernel derivations to original validity. Preserve modality, old state, frame, invariants, failure and recipient guards; consume `SpecPiecesContextV1`/`Proves` only at their actual boundaries. | Calculus/Governance/SpecTransportV2.lean |
| Full multisig and timelock proofs | Inventory/admission/call/observation/transport deliveries → every original declaration/specification, arbitrary owners/data, roles/hash/batches/predecessors, ordering and rollback. Existing model proofs require transport; live model-leaf obligations are not reassigned. | Examples/Benchmark/GovernanceOriginal/Multisig.lean; Examples/Benchmark/GovernanceOriginal/Timelock.lean |
| Full delegated ballot and both auctions | Same deliveries → complete delegation/names/queries; auction errors/events/refund/final payout; original NFT/refund/termination behavior. Existing selfdestruct exclusion leaves DutchAuction full-original closure blocked, not narrowed. | Examples/Benchmark/GovernanceOriginal/DelegatedBallot.lean; Examples/Benchmark/GovernanceOriginal/EnglishAuction.lean; Examples/Benchmark/GovernanceOriginal/DutchAuction.lean |
| Complete inherited OpenZeppelin specifications and dependencies | Exact inheritance/import/library/interface identity and observations → original APIs, modifiers, context, role/event/error and Governor lifecycle/snapshot/weight obligations. Include all retained closure declarations, overloads and generated obligations, not only model entrypoints. | Examples/Benchmark/GovernanceOriginal/Ownable.lean; Examples/Benchmark/GovernanceOriginal/Pausable.lean; Examples/Benchmark/GovernanceOriginal/AccessControl.lean; Examples/Benchmark/GovernanceOriginal/Ownable2Step.lean; Examples/Benchmark/GovernanceOriginal/GovernorCounting.lean; Examples/Benchmark/GovernanceOriginal/ImportClosure.lean |
| Source/intrinsic/compiler/assembly pass correctness | Actual artifact identities and approved full-observation endpoints → both directions of each `PassCorrect`, with unchanged guards/resources and environment laws; consumed by the proposed conjunction. No arbitrary witness program or projected outcome tag. | Roadmap/G49Final/GovernancePassesV2.lean |
| Authentic compiler, assembled-byte and external execution boundary | Exact pinned settings/artifacts/deployed bytes and approved execution/trust correspondence → separate compiler and external-EVM boundary facts. Consume `Interfaces/FrontendExecution.lean` and `FrontendValidation.lean` at their distinct boundaries. Tests certify only their runs. | Interfaces/Governance/ExternalExecutionV2.lean |
| Governance conjunction and eventual whole-corpus binding | All preceding constructed conclusions, original validity and intrinsic derivations for every retained specification → the theorem packet's exact proposed governance conjunction, then composition with every other original corpus obligation. | Examples/Goals/GovernanceOriginalV2.lean for a proposed governance consumer; existing `Goals/BenchmarkCorpus.lean` and `Examples/Goals/BenchmarkCorpus.lean` remain separate binding/pin dependencies, read-only here. |

These candidate files are pairwise distinct; dependency arrows do not grant
concurrent writes to shared existing producers. The recorded live `bc-gov-model-leaves` assignment retains its model-leaf
proof work; references to the original model paths are dependencies, not an
assertion of its exact current file leases. Its recorded plan scope (not a
claim that the delivery files have landed) is
Theory/GovernanceLeaves/**, Examples/Benchmark/Governance/ModelLeaves.lean
and the repository-relative fragment
`docs/module-map/examples.d/bc-gov-model-leaves.md`. The recorded
`implementation_owner = null` does not erase that live assignment or identify
a full-original implementation owner. This parent neither duplicates that
work nor assumes that its completion supplies full-original proofs. The three packet identities identify review deliveries,
not implementation owners. The parent owns this documentation reconciliation
and retains composition/approval/acceptance obligations, not the proposed files.
No named implementation owner for these new paths follows from the packets.
Actual allocation must be reconciled by the native scheduler against current
leases using the existing registrations, not guessed from filenames or history.

Cards 2036/2045 must separately resolve the concrete inventory/specification
and observation types, producer equations, semantic/foreign-call/termination
contracts, both pass interfaces and exact full-original theorem statement.
Administrative allocation cannot supply that approval. Every existential
artifact, admission, fidelity and proof component in the proposed conjunction
is a conclusion to construct, never a premise restricting the claim to an
accepted subset. No new exclusion, convenient observer, empty clause domain,
no-reentry premise or success-only theorem may close a gap. Until these actual
deliveries and approvals exist, the candidate map is actionable review input,
not approved support: benchmarkCorpus stays Unstated, originals stay UNKNOWN,
and the complete original acceptance obligations remain with this parent.

#### Full-observation composition beside the frozen roadmap

`Roadmap/Contracts.lean` fixes `Outcome` as success/revert bytes and `Event`
as deploy, call, create, answer, tx, reenter, reentered and credit. It has no
receipt-log constructor. Its `SessionEnv` supplies history-dependent requests,
callee strategy, opening balances and code-existence queries; these fields do
not themselves execute a foreign world. `EvmSpec.worlds` exposes abstract
transaction-boundary worlds and balances, not a proof of original storage,
heap, receipt logs or rollback correspondence. `G49Final.Behaviour` and
`PassCorrect` use this fixed Event/Outcome pair. Thus even a certificate at
these exact endpoints does not alone establish the richer observations required
by the original governance specifications.

The old Contracts header describes logs as excluded. This does not grant this
lane an exclusion: `docs/solidity-scope.md` records that the earlier G00
exclusions were reopened by the full-scope decision, and the complete-original
governance requirement expressly retains events. Conversely, that general
reopening does not remove this assignment's retained DutchAuction selfdestruct
exclusion. Preserve the frozen roadmap source/EVM separation, pin and resource
contracts; selecting a different fork or making EVM tests define source validity
is not an unresolved choice delegated to this fragment.

`Yul/World/Observations.lean` already supplies the additive YQ6 carrier:
`Log` records emitter, 0–4 ordered topics and data; `Observation` retains an
old event or a full log. `emit_yul_agree`, `ObservationAgreement` and the
`rollbackTrace` laws are reuse candidates, not missing definitions.
`rollback_events` retains interactions; `rollback_logs` keeps the supplied
caller prefix and removes failed-suffix logs, with nested/enclosing laws.
The adapter still owes the **actual** frame-entry prefix/suffix association.
`ObservationAgreement` is conditional on its supplied relation; it does not
construct total actual-execution correspondence or the missing governance
state, resource-prefix and both-direction pass/specification transport.
Neither proposal below authorizes a duplicate event/log carrier or restates
these existing laws for individual contracts.

H8206 selects A below as the detailed-design target beside the unchanged
roadmap interfaces. B is retained for comparison, not as a pending selection
or a disproved approach. The concrete semantic laws and signatures still require
owner review through cards 2036/2045; these descriptions are not Lean exports.

| Proposal | Producer/consumer shape and required laws |
| --- | --- |
| A — additive rich observation type | Carry session events, ordered logs and required state/rollback observations together in a versioned richer observation/pass interface beside frozen v1. Inputs identify retained artifacts, actual source/intrinsic/compiler/byte executions, shared environment, resource prefix and call/frame occurrence. Prove full-observation refinement plus a compatibility projection supplying the unchanged v1 certificates. Family-spec transport consumes the richer laws, not merely their projection. Projection must preserve prefix/terminal structure and frozen observations; it cannot erase the separate full-observation obligations or introduce a backward Forward premise. No frozen v1 constructor or statement changes. |
| B — synchronized observation pair | Pair the frozen trace with a separate log/state journal indexed to the same actual executions, shared environment, frame boundaries and resource prefixes. Prove refinement of the complete pair, synchronization laws and compatibility with frozen consumers. Family-spec transport consumes the joined relation, not two unrelated existential witnesses. Retain both directions with their exact existing resource/guard conditions; success-only laws, a freely selected journal or a frozen certificate alone are insufficient. |

Both routes require concrete owner-reviewed observation types, actual
execution associations and proofs for receipt-log topics/data/order and the
correct frame/transaction commit and rollback boundaries. Logs in a reverted
frame or transaction do not survive into its committed receipt. For example,
original SimpleAuction.auctionEnd's AuctionEnded log rolls back when its
uncaught transfer fails. Logs in a surviving caller frame are not erased merely
because a child call failed. Retaining an internal execution witness does not
make a reverted log a committed event.
Neither route may define an observer just to equate outputs, encode logs as
fictitious calls, choose a favorable external response table, narrow the
original execution domain or assume away callbacks, resource failures, aliases
or recipient guards. All exact original clauses, pass obligations, fixed pins
and separate external-execution trust requirements survive; a projected v1
certificate cannot close the proposed full-original conjunction. Selecting a
drafting route alone neither approves its eventual semantic laws nor binds
`benchmarkCorpus`.

#### Additive v2 review draft: actual-execution obligations

Selected design target under H8206: develop A using the existing YQ6
observation carrier for mixed event/log ordering and its ordered rollback laws.
R11 (H314, narrowed H1392) supplies the additive-v2 permission; H8206 supplies
the representation selection. Neither supplies the missing semantic-law proofs,
interface approval, implementation lease or exact-theorem adoption. Every v1
body and statement remains unchanged; B is retained only as design history.

The proposed consumer unit is one rich observation of one actual execution at
one observation point, not separate existential event, log and state witnesses.
The following describes its required contents, not a frozen structure definition:

| Part of the single observation | Required relationship inside the value |
| --- | --- |
| Execution and observation-point identity | Retained artifact identities, environment, resource horizon and call/frame occurrence identify the same producer execution for every component. Source and target identities are related by actual pass endpoints, not assumed equal across languages. |
| Ordered interaction/log view | One mixed `Yul.World.Observation` sequence retains the order needed by the observer at that point. Event and committed-log lists are derived views, never independent data whose equality is used to reconstruct interleaving. |
| State and frame facts | Storage/heap/aliasing, account/credit, code and journal facts refer to cuts of that same execution and its actual frame boundaries. Their association with the ordered view must be proved; recording a state snapshot alongside a trace does not prove it. |
| Visibility and rollback witness | Distinguish pending frame journal entries from committed receipt observations. An enclosing failure removes the appropriate logs from the receipt view while preserving already observed interactions and surviving caller effects. The mutable journal is not declared to be a monotone frozen `Prefix.events` list. |
| Outcome and resource facts | Preserve returns, raw failures and endpoint-specific outcome distinctions, plus the Source horizon/refusal/unresolved distinctions above. No success-only restriction or termination decision is obtained from carrying these fields. |

A full refinement must relate these contents together at corresponding actual
observation points, using the required state/return relations and ordered trace
laws. Its v1 compatibility projection must recover the same execution's frozen
observation and satisfy the existing prefix/terminal laws. Deriving that
projection alone is insufficient: original-clause consumers use the full rich
relation and the actual specification-compilation output. Ordered observation
values from YQ6 supply a reusable component, not the state association, resource
consistency or original emit encoding proofs. Concrete visibility choices and
relations remain owner-reviewed obligations, not premises silently accepted by
this outline. The existing candidate producer/consumer paths and all required
forward/backward obligations remain unchanged.

Each row below is a required producer conclusion for the corresponding consumer,
not an assumed predicate that makes a chosen pair of outputs agree. The candidate
ObservationsV2/SpecTransportV2/GovernancePassesV2 destinations above remain
unallocated proposals; existing modules are reuse references, not write grants.

| Required law | Actual inputs, output and consumer obligation |
| --- | --- |
| Produced execution identity | For each retained source/import closure and actual admitted artifact, identify the reached source/intrinsic/target executions, shared environment, resource prefix and call/frame occurrence. Supply actual producer-output equations and endpoint identities. The rich observer and state witness must refer to these executions, not independently chosen witnesses or an accepted subset. |
| Existing trace compatibility | Reuse `Yul.World.Observation` and `interactionEvents`; establish that the rich trace projects to the **same execution's** frozen trace. Prove prefix/terminal compatibility at the approved observation points. `ObservationAgreement.exact_observations` is conditional on a supplied relation and does not establish these producer facts or both pass directions. |
| Actual frame association and log encoding | Produce emitter/indexed topics/data including anonymous-event encoding from each original emit, and identify actual caller-prefix/callee-suffix boundaries before using `rollbackTrace` laws. Preserve complete ordered interactions/logs, nested and enclosing rollback and static restrictions; never infer interleaving from separate unordered event/log collections. |
| State and journal association | Tie persistent/transient storage, heap/aliases, accounts/credits, code/termination and frame journals to those same executions and boundaries. Reuse an existing consumer's complete representation where applicable. `Yul/World/PendingCoupling.lean`'s `WorldLogAt` already lists entry/final representation, actual producer Step, execution, returndata and trace obligations; it supplies no instance and no complete governance correspondence. Preserve its raw-halt/returndata and coarse target-revert endpoint distinctions. |
| Resource-prefix adequacy | Construct full observations for every allowed execution/resource prefix and prove the required consistency. The existing list rollback laws do not prove a monotone raw trace: a later enclosing revert removes logs that were not irrevocably committed. Do not equate that mutable journal with `Prefix.events` or silently drop required observations to obtain prefix consistency. Concrete visibility/commit representation and its correspondence remain review obligations. |
| Full pass and specification transport | Supply full-observation forward and backward laws with unchanged environment soundness/surjectivity, admissibility and guards; retain the exact v1 asymmetry with no backward Forward premise. Establish the rich state/log facts beyond the compatibility projection. Consumers transport every original clause at its original observation point, preserving old state, frame, modality, failure and recipient guards, then conjoin the separate compiler/assembly/external-execution requirements. |

These laws expose what a concrete v2 signature must demand from producers and
supply to consumers; they do not define new predicates, certify original
executions, settle visibility semantics or authorize an interface freeze.

#### Representation counterexamples required by the observation draft

The following are algebraic checks on existing carriers, not new Lean exports,
reachable governance executions, a counterexample to a proved theorem or a
selection of new observation semantics. They make two producer obligations
concrete without rebuilding the retained inventory or changing any source.

For any `Roadmap.Event` value `e` and `Yul.World.Log` value `l`, let
`u = [Observation.event e, Observation.log l]` and
`v = [Observation.log l, Observation.event e]`. Unfolding the existing
`interactionEvents` and `committedLogs` in `Yul/World/Observations.lean` gives:

```text
interactionEvents u = [e] = interactionEvents v
committedLogs u     = [l] = committedLogs v
u != v
```

The last inequality follows from the different head constructors
(`event_ne_log`). Therefore even two separately ordered projection lists do not
recover their joint interleaving. This does not refute proposal B: its required
execution/frame/resource indices and synchronization must carry enough
information to recover the full order. `WorldLogAt.events` is not a substitute
for `WorldLogAt.observations`; a producer cannot discharge the latter merely by
proving equality of the two projections. A reachable-domain reconstruction
argument would have to prove losslessness for every allowed original execution,
not assume away the executions it cannot reconstruct.

For the pending frame journal `j = [Observation.log l, Observation.event e]`,
the existing definition yields `rollbackTrace [] j = [Observation.event e]`.
The nonempty list `j` is not a prefix of that singleton. Consequently, encoding
these two journals directly as successive `Prefix.events` with `final = none`
violates the first conjunct of `Roadmap.Prefix.Le`, irrespective of its terminal
clause. This is a failure of that proposed encoding, not evidence that these
journals are already prefixes of an implemented original observer. Receipt-log
visibility, the actual frame boundary and resource-prefix correspondence must
be supplied before the generic `Prefixes.Consistent` contract can be applied.
Neither weakening `Prefix.Le` nor discarding required observations is authorized.

Existing `Yul/World/WorldChecks.lean` exports `no_log_erasure`,
`mixed_rollback_exact`, `mixed_negative`, `nested_trace_law_control`,
`successful_prefix_law_control`, `committed_enclosing_law_control` and
`window_trace_negative_controls`. Reuse these ordered trace controls rather
than claim new governance coverage from them: their trace-transformer facts do
not provide an actual reachable source/target invocation or an emit encoder.
The actual-execution, full-state, prefix and specification laws above still
require producer deliveries and independent review; neither example permits
changing a frozen interface, adding a premise or closing an original verdict.

| Module | Its examples |
|---|---|
| `Examples/Benchmark/Governance/Ownable.lean` | OpenZeppelin owner state machine; all four function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/Pausable.lean` | OpenZeppelin pause state machine; all four function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/Voting.lean` | Direct-vote Ballot variant: one vote and tally/frame effects; all three function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/Timelock.lean` | Bound Ether-operation timelock: delay, cancellation and permanent completion; all four function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/EnglishAuction.lean` | Solidity SimpleAuction: constructor by `sol_prove`; bid, refund and final payout specifications proved by `sol_auto`. |
| `Examples/Benchmark/Governance/Multisig.lean` | Two-owner Ether multisig: constructor, revocation and threshold execution proved; fresh submission and no-double-confirmation specifications retained as unknown with snapshot/Boolean closer gaps. |
| `Examples/Benchmark/Governance/DutchAuction.lean` | Solidity by Example Dutch auction: constructor and price formula proved; `buy` (one sale, refund of the excess) retained as unknown with the nonlinear refund-leaf gap. |
| `Examples/Benchmark/Governance/Ownable2Step.lean` | OpenZeppelin two-step ownership hand-over with modifier and internal transfer; all seven specifications proved by `sol_auto`. |
| `Examples/Benchmark/Governance/AccessControl.lean` | OpenZeppelin role membership: constructor and views proved; grant, revoke and renounce retained as unknown with the two-key frame gap. |
| `Examples/Benchmark/Governance/GovernorCounting.lean` | OpenZeppelin GovernorCountingSimple: one vote per address, tally by vote type, quorum and success; all four specifications proved by `sol_auto`. |
| `Examples/Benchmark/Inheritance/SuperInConstructor.lean` | solc `super_in_constructor`: diamond `D, C, B, A` linearized, `super.f()` chain called from the constructor (`data == 15`); all five specifications proved by `sol_prove`. |
| `Examples/Benchmark/Inheritance/ModifierStacking.lean` | solc `function_modifier_multiple_times`: one modifier applied three times, outermost first (stacking; the additions commute, so not order); the specification proved by `sol_prove`. |
| `Examples/Benchmark/Inheritance/ModifierOverride.lean` | solc `function_modifier_calling_functions_in_creation_context`: overridden modifier and virtual hook in the constructor (`0x4300`); all seven function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Inheritance/AbstractHook.lean` | solc `call_unimplemented_base`: an abstract contract calls a hook its heir implements; both specifications proved by `sol_prove`. |
| `Examples/Benchmark/Inheritance/ExplicitBase.lean` | solc `explicit_base_class`: virtual dispatch beside a static `BaseBase.g()` call; all four specifications proved by `sol_prove`. |
| `Examples/Benchmark/Inheritance/UsingFor.lean` | solc `using_for_function_on_int`: a library function bound with `using … for uint`, inlined; both specifications proved by `sol_prove`. |
| `Examples/Benchmark/Inheritance/ConstructorArgs.lean` | solc `base_constructor_arguments`: a base constructor's header argument, then the derived body (`m_a == 49`); all four specifications proved by `sol_prove`. |
| `Examples/Benchmark/Inheritance/ConstructorOrder.lean` | solc `order_of_evaluation`: base constructor arguments evaluated in linearization order, not header order (`[1, 3, 2, 4]`); `f` and constructor proved by `sol_prove`, `g` (memory copy) without a clause. |
| `Examples/Benchmark/Inheritance/ModifierOrder.lean` | solc `modifiers/evaluation_order`: base constructor arguments in linearization order, then modifier arguments in written order, then the body (`[4, 2, 6, 1, 3, 5, 7]`); `f` and constructor proved by `sol_prove`, `query` (memory copy) without a clause. |
| `Examples/Benchmark/MathLib/Average.lean` | OpenZeppelin v4.9.6 `Math.average` (`(a & b) + (a ^ b) / 2`): exact floor-average target, overflow-free form. Unknown: bitwise carry identity over `uintBitwise` missing. |
| `Examples/Benchmark/MathLib/CeilDiv.lean` | OpenZeppelin v4.9.6 `Math.ceilDiv`: exact ceiling by quotient and remainder. Unknown: division/remainder closer for a symbolic divisor missing. |
| `Examples/Benchmark/MathLib/Log2.lean` | OpenZeppelin v4.9.6 `Math.log2` (eight unchecked shift steps): natural `2^r <= v < 2^(r+1)` as a Lean `NaturalSpec`. Unknown: no `**`/`>>` in clauses; eight joined conditional updates exceed `sol_close_ite_split`'s six. |
| `Examples/Benchmark/MathLib/MinMax.lean` | OpenZeppelin v4.9.6 `max`/`min` and Solady v0.1.0 `clamp` (branchless select as conditionals): all three proved. |
| `Examples/Benchmark/MathLib/MulDiv64.lean` | OpenZeppelin v4.9.6 `mulDiv` contract for `uint64` operands (plain full-precision product, overflowing result reverts): exact floor quotient proved. |
| `Examples/Benchmark/MathLib/Saturating.lean` | OpenZeppelin v5.4.0 `saturatingAdd`/`saturatingSub` (helpers inlined, branchless arithmetic kept): `saturatingSub` proved. `saturatingAdd` unknown: xor-select closer missing. |
| `Examples/Benchmark/MathLib/SignedAbs.lean` | OpenZeppelin v4.9.6 `SignedMath.abs` and checked negation at `type(int256).min`: `neg` proved; kernel runs show `abs(min) = 2^255` and `neg(min)` halting. `abs` clause unknown: no `int`/`uint` comparison in clauses. |
| `Examples/Benchmark/MathLib/Sqrt.lean` | Uniswap v2-core Babylonian `Math.sqrt` with loop invariant and variant: exact floor-root target. Unknown: the `y <= 3` leaf closes; the loop leaves need a nonlinear floor-division closer. |
| `Examples/Benchmark/MemoryAlgorithms/ArrayEquals.lean` | Equality of two memory arrays; result iff equal lengths and elements (unknown: quantified step leaf). |
| `Examples/Benchmark/MemoryAlgorithms/BubbleSort.lean` | In-place bubble sort of at most eight elements; sortedness clauses, full permutation target (unknown: memory-write loop frame). |
| `Examples/Benchmark/MemoryAlgorithms/CountOccurrences.lean` | Occurrences of a key; exact counting target retained pending a counting aggregate (unknown). |
| `Examples/Benchmark/MemoryAlgorithms/Dedupe.lean` | Distinct values of a sorted array into a caller's array; increasing and covering clauses (unknown: memory-write loop frame). |
| `Examples/Benchmark/MemoryAlgorithms/IsSorted.lean` | Adjacent-pair sortedness scan; result iff every adjacent pair is ordered (unknown: quantified step leaf). |
| `Examples/Benchmark/MemoryAlgorithms/PairSum.lean` | Two-pointer pair sum on a sorted array; result iff two positions sum to the target (unknown: existential leaf). |
| `Examples/Benchmark/MemoryAlgorithms/PrefixSums.lean` | Prefix sums into a caller's array; zero entry and recurrence clauses (unknown: memory-write loop frame). |
| `Examples/Benchmark/MemoryAlgorithms/Rotate.lean` | Rotation by k into a caller's array; placement clause, false when `r` aliases `xs` (counterexample in the docstring). |
| `Examples/Benchmark/Patterns/CommitReveal.lean` | Solidity by Example SecuredFindThisHash commit-reveal: constructor and commitSolution proved, getMySolution's guard proved, its returns unspecified (an unnamed tuple cannot be named by a clause); revealSolution retained as unknown (heartbeat exhaustion on string hashes and payment branches). |
| `Examples/Benchmark/Patterns/StateMachine.lean` | Solidity docs StateMachine with timed transitions: forward-only stage clauses for g, h, i proved; bid and reveal retained as unknown (read-after-save stage arithmetic missing in the leaf closer). |
| `Examples/Benchmark/Patterns/Withdrawal.lean` | Solidity docs WithdrawalContract pull payments: constructor and withdraw proved; becomeRichest retained as unknown (quantified mapping-save leaf against the snapshot). |
| `Examples/Benchmark/Patterns/RateLimiter.lean` | ConsenSys per-period withdrawal limit, timestamp periods: constructor proved; withdraw retained as unknown (repeated-save normalization with the ledger debit). |
| `Examples/Benchmark/Patterns/CircuitBreaker.lean` | ConsenSys circuit breaker with silent-skip modifiers: all four function specifications proved. |
| `Examples/Benchmark/Patterns/Mutex.lean` | Solidity by Example re-entrancy guard on EtherStore: deposit, guarded withdraw (with its payment) and getBalance proved; calls run no recipient code here, so re-entry is not exercised. |
| `Examples/Benchmark/Patterns/TwoStepOwnership.lean` | Compound Unitroller pending-admin handover with error codes: all three function specifications proved. |
| `Examples/Benchmark/SolkeyBench/AccessRestriction.lean` | solkey 50a1469 `benchmark/AccessRestriction.sol`, modifiers inlined: `changeOwner` proved. `disown` unknown: owner = 0 after `delAt` (delete) not closed. `forceOwnerChange` unknown: `x & 0 == 1` branch not refuted (bitwise-and closer missing) and refund needs the pay ledger rule. |
| `Examples/Benchmark/SolkeyBench/Fund.lean` | solkey 50a1469 `benchmark/Fund.sol`: `withdraw` unknown: cleared share, oldNet debit and mapping frame after save/pay; mapping-frame closure and pay ledger rule missing. |
| `Examples/Benchmark/SolkeyBench/SendContract.lean` | solkey 50a1469 `benchmark/SendContract.sol`: constructor proved. `becomeRichest` unknown: net debit of the old richest after `pay`; pay ledger rule missing. |
| `Examples/Benchmark/SolkeyBench/SendingEther.lean` | solkey 50a1469 `benchmark/SendingEther.sol` (`SendEther` only): `sendViaTransfer`, `sendViaSend`, `sendViaCall` unknown: net clauses after `pay(_to, msg.value)`; pay ledger rule missing. |
| `Examples/Benchmark/SolkeyBench/SimpleAuction.lean` | solkey 50a1469 `benchmark/SimpleAuction.sol` (solkey variant; distinct from Governance/EnglishAuction): constructor proved. `bid`, `withdraw` unknown: mapping/snapshot closure (and pay for withdraw). `auctionEnd` unknown: pay ledger rule missing. |
| `Examples/Benchmark/SolkeyBench/Todos.lean` | solkey 50a1469 `benchmark/Todos.sol`: `toggleCompleted` proved (struct array field toggle, length frame). `get`, `updateText` carry no clauses. |
| `Examples/Benchmark/SolkeyBench/WithdrawalContract.lean` | solkey 50a1469 `benchmark/WithdrawalContract.sol`: constructor proved. `becomeRichest` unknown: credit to old richest and mapping frame; `withdraw` unknown: as Fund. |
| `Examples/Benchmark/SolkeyData/ArrayRemoveByShifting.lean` | solkey real-world shift-remove with its bounds clause and concrete `test`; both unknown at the loop leaves. |
| `Examples/Benchmark/SolkeyData/ArrayRemoveByShiftingOpen.lean` | solkey's open variant: full shift specification, unknown (the invariant cannot read the entry state). |
| `Examples/Benchmark/SolkeyData/ArrayReplaceFromEnd.lean` | Swap-with-last removal; length clause and `test` proved, element clauses unknown past `delAt`. |
| `Examples/Benchmark/SolkeyData/Enum.lean` | Enum state variable: `get`, `set`, `cancel`, `reset` obligations proved. |
| `Examples/Benchmark/SolkeyData/IterableMapping.lean` | Struct-of-array-and-mappings with three class invariants; every clause by hand, obligations unknown. |
| `Examples/Benchmark/SolkeyData/NestedMapping.lean` | solkey real-world clauses with the two-key frame; `get` proved, frame cases by hand. |
| `Examples/Benchmark/SolkeyGames/KingOfEther.lean` | solkey's pull-payment King of the Ether (DoS fix): `claimThrone` proved by `sol_prove`, including the dethroned king's credit and the payable booking. `withdraw` refuted (`¬ ⊢`, kernel-checked): the contract calling itself with a credit pays itself and books nothing, so the `net(msg.sender)` clause fails. |
| `Examples/Benchmark/SolkeyGames/EtherGame.lean` | solkey's forced-ether-proof EtherGame: `deposit` proved (winner and target clauses under the invariant). `claimReward` refuted by `sol_refute`: a winner that is the contract itself pays itself, so `net(msg.sender)` does not drop. |
| `Examples/Benchmark/SolkeyGames/EtherStore.lean` | solkey's re-entrancy victim with the invariant `balances[a] == net(a)`: `deposit` unknown (the quantified invariant after the save and the booking is left to the closer). `withdraw` refuted (`¬ ⊢`, kernel-checked) at a self-call state that satisfies the invariant: the credit is zeroed while the ledger entry stays. The callback re-entrancy is not stated (default payment semantics). |
| `Examples/Benchmark/SolkeyGames/SendEther.lean` | solkey's three ways to send ether: `sendViaTransfer`, `sendViaSend` and `sendViaCall` each refuted by `sol_refute`: with `_to == msg.sender == this` the booked `msg.value` is never paid out, so the self-payment clauses fail. |
| `Examples/Benchmark/SolkeyMisc/Account.lean` | solkey real-world `Account` (solidity-by-example error handling): `deposit` and `withdraw` proved by `sol_prove`. |
| `Examples/Benchmark/SolkeyMisc/DocsBallot.lean` | solkey real-world `DocsBallot` (Solidity docs delegated Ballot): `giveRightToVote`, `vote` proved. `delegate`, `winningProposal`, `winnerName` unknown: loop leaves print with `‹…›` escapes; closer gaps for struct-member saves under quantifiers and `∃` witnesses. |
| `Examples/Benchmark/SolkeyMisc/FunctionModifier.lean` | solkey real-world `FunctionModifier`: constructor, `changeOwner` and recursive reentrancy-guarded `decrement` proved. |
| `Examples/Benchmark/SolkeyMisc/TimeLock.lean` | solkey real-world `TimeLock` (0.8 overflow port): `deposit`, `increaseLockTime` proved. `withdraw` refuted by a kernel run: a self-withdrawal books no net debit. |
| `Examples/Benchmark/SolkeyMisc/WETH9.lean` | solkey real-world `WETH9` (canonical WETH, 0.8 port): `deposit`, `approve` proved. `withdraw` unknown: the contract's own `transfer` shadows `address.transfer` in the front end. `transferFrom` unknown: closer exhausts heartbeats on consecutive mapping saves. |
| `Examples/SolkeyOpen/SolcArithmetic.lean` | solkey `semantics/open/SolcArithmetic.sol`: five wrapping obligations proved (`sol_prove`); `checkedCalledByUncheckedWraps` unknown (`+%`, `% 2^16` under parameter equations); `uncheckedIncrementWraps` refuted in the model (checked `2**256`). |
| `Examples/SolkeyOpen/SolcTypes.lean` | solkey `semantics/open/SolcTypes.sol`: twelve cast and enum obligations proved; `nestedTuplesParenthesized` unknown (refused by the front end); `ternaryLiteralOverflow` refuted (`uint8` overflow). |
| `Examples/SolkeyOpen/SolcSmtControlFlow.lean` | solkey `semantics/open/SolcSmtControlFlow.sol`: both `msg.value` obligations proved. |
| `Examples/SolkeyOpen/SolcConstructors.lean` | solkey `semantics/open/SolcConstructors.sol`: deployment, `msgValueZero`, `mappingLocalCompoundAssignment` proved; `immutableUninitialized` refuted; `multipleInitializationsAssignExpr` unknown (does not parse). |
| `Examples/SolkeyOpen/SolcControlFlow.lean` | solkey `semantics/open/SolcControlFlow.sol`: `conditionalExpressionTuples` unknown (conditional of tuples refused by the front end). |
| `Examples/SolkeyOpen/SolcFunctionCalls.lean` | solkey `semantics/open/SolcFunctionCalls.sol`: `functionsRecursiveUnbounded` unknown (diamond of an unbounded recursion). |
| `Examples/SolkeyOpen/ArrayRemoveByShifting.lean` | solkey `contracts/real-world/open/ArrayRemoveByShifting.sol`: `remove` unknown (invariant leaves; the use case owes `ensures` the invariant does not carry). |
| `Examples/SolkeyOpen/SolcPayments.lean` | solkey `semantics/open/SolcPayments.sol` (no `receive`): the five `msg.sender`/`msg.value` obligations, `tryArgumentSideEffect` and `callKeepsStorageUnsound` (no callbacks) proved; `transferUnfundedReverts` refuted; five `try` obligations and `callRunsReceive` unknown (leaves stated); `callWithoutCodeReverts` unknown (refused by the front end). |
| `Examples/SolkeyOpen/SolcHigherLevel.lean` | solkey `semantics/open/SolcHigherLevel.sol`, the most derived contract only: `creationF3`, `creationF4` unknown (`\|` at a leaf); four base-qualified calls unknown (refused by the front end); the constructor has no reading (no inheritance). |
| `Examples/SolkeyOpen/SolcStructsMappings.lean` | solkey `semantics/open/SolcStructsMappings.sol`: both obligations unknown (a `calldata` struct written to storage is refused by the front end). |
| `Examples/SolkeyOpen/SolcArrayMembers.lean` | solkey `semantics/open/SolcArrayMembers.sol`: `copyIncludingArray` unknown (`\|` at the leaf). |
| `Examples/SolkeyOpen/SolcLoops.lean` | solkey `semantics/open/SolcLoops.sol`: the three never-ending loops' boxes proved; `multiArrayFillByPushLoops`, `pushNoArgs2dLoop` unknown (walk over budget); the two `binomial` obligations are `Examples/Tactics/OpenLoops`'s. |
| `Examples/Benchmark/SolkeyOz/OZCounters.lean` | solkey's OpenZeppelin `Counters` port: all four clauses proved (unchecked increment/decrement by the leaf closer). |
| `Examples/Benchmark/SolkeyOz/OZMath.lean` | solkey's OpenZeppelin `Math` port: `tryAdd`, `max`, `min` proved; `trySub`, `tryMul`, `tryDiv`, `tryMod`, `average`, `ceilDiv` unknown, each with its stuck leaf and missing closer law. |
| `Examples/Benchmark/SolkeyOz/OZNonces.lean` | solkey's OpenZeppelin `Nonces` port: `nonces`, `useNonce` proved; `useCheckedNonce` unknown (wrapping add with a Boolean `!=` binding). |
| `Examples/Benchmark/SolkeyOz/OZOwnable2Step.lean` | solkey's OpenZeppelin `Ownable2Step` port: all six clauses proved. |
| `Examples/Benchmark/SolkeyOz/OZPausable.lean` | solkey's OpenZeppelin `Pausable` mock port: all six clauses proved. |
| `Examples/Benchmark/SolkeyOz/OZReentrancyGuard.lean` | solkey's OpenZeppelin `ReentrancyGuard` mock port: all five clauses with both contract invariants proved, the recursive re-entry reverting. |
| `Examples/Benchmark/SolkeyOz/SolmateOwned.lean` | solkey's Solmate `Owned` port: both clauses proved. |
| `Examples/Benchmark/SolcVerify/CaseAnalysisSimple.lean` | solc-verify case-analysis postconditions on signed storage; correct proved, wrong default refuted (`sol_refute`). |
| `Examples/Benchmark/SolcVerify/DoWhile.lean` | solc-verify `do … while` invariants; all four unknown (invariant not inductive, or needs an inferred bound). |
| `Examples/Benchmark/SolcVerify/LoopInvar.lean` | solc-verify loop invariants with `assert`; two proved, two refuted (`sol_refute`), `forLoop` unknown. |
| `Examples/Benchmark/SolcVerify/OldExpr.lean` | solc-verify `\old` postconditions on owner and counters; incorrect owner change refuted (`sol_refute`). |
| `Examples/Benchmark/SolcVerify/OverflowSpec.lean` | solc-verify `uint8` contract invariant `x == y + 1`; `inc` proved, `set` refuted by `sol_refute` (overflow in the clause). |
| `Examples/Benchmark/SolcVerify/Simple.lean` | solc-verify contract invariant `x == y`; `add`, constructor and `add_incorrect_2` (call inlined, no entry invariant owed) proved, `add_incorrect` refuted (`sol_refute`). |
| `Examples/Benchmark/SolcVerify/Storage.lean` | solc-verify records in a mapping of structs; frame (`modifies`) and postconditions all proved. |
| `Examples/Benchmark/SolcVerify/StructMapping.lean` | SMTChecker `struct_1`: a struct stored in a mapping agrees with its memory copy; proved. |
| `Examples/Benchmark/Swc/IntegerOverflowMinimal.lean` | SWC-101 `integer_overflow_minimal.sol` (registry 1b62270), 0.4 wrapping `-=` as `unchecked`: `run` (`count == \old(count) - input`) refuted by a kernel-checked run from `count = 1` wrapping to 2^256-1. |
| `Examples/Benchmark/Swc/IntegerOverflowMinimalFixed.lean` | SWC-101 `integer_overflow_minimal_fixed.sol`, SafeMath `sub`: `run` proved under the same clause. |
| `Examples/Benchmark/Swc/WalletRefundNoSub.lean` | SWC-105 `wallet_02_refund_nosub.sol`: `refund` (`balances[msg.sender] == 0`) refuted by a run that pays and keeps the credit. Constructor, `withdraw`, `migrateTo` proved. `deposit` unknown (payable-snapshot leaf, as in WalletOk). |
| `Examples/Benchmark/Swc/WalletOk.lean` | SWC-105 `wallet_01_ok.sol`: constructor, `withdraw`, `refund`, `migrateTo` proved. `deposit` unknown: `old` is not resolved through the parallel payable update after the mapping save (closer gap, as in Defi/Escrow). |
| `Examples/Benchmark/Swc/MultiOwnedVulnerable.lean` | SWC-105 `multiowned_vulnerable.sol`, `onlyOwner` missing on `newOwner`: `newOwner` (only an owner adds owners) refuted by a run where a non-owner makes itself owner. Constructor and `deleteOwner` proved. |
| `Examples/Benchmark/Swc/MultiOwnedFixed.lean` | SWC-105 `multiowned_not_vulnerable.sol`: constructor, `newOwner`, `deleteOwner` proved under the same clauses. |
| `Examples/Benchmark/Swc/HashForEther.lean` | SWC-100 `visibility_not_set.sol`, default visibility written `public`: `_sendWinnings` (pays only a winner, `uint32(msg.sender) == 0`) refuted by a run paying account 1. `withdrawWinnings` proved. |
| `Examples/Benchmark/Swc/HashForEtherFixed.lean` | SWC-100 `visibility_not_set_fixed.sol`, `_sendWinnings` internal: `withdrawWinnings`, the only public function, proved. |
| `Examples/Benchmark/TokenExtensions/FeeOnTransfer.lean` | Pinned weird-erc20 `TransferFeeToken` (fee credited to the `balanceOf[address(0)]` sink). Constructor proved. `transferFrom`, `transfer`: unknown at the three-slot balance-sum leaf; exact src/dst/sink effects, supply, frame and allowance spend proved as components. |
| `Examples/Benchmark/TokenExtensions/AllowanceDelta.lean` | Pinned OpenZeppelin 4.9.6 `increaseAllowance`/`decreaseAllowance` with `allowance`/`_approve`. Getter and `_approve` proved. `increaseAllowance`: unknown as one obligation (disjunctive two-key frame), every clause proved as a component. `decreaseAllowance`: unknown at guarded unchecked subtraction; frames proved. |
| `Examples/Benchmark/TokenExtensions/RoleMint.lean` | Pinned OpenZeppelin 4.9.6 `ERC20PresetMinterPauser.mint` with AccessControl roles. `hasRole`, `_grantRole`, `grantRole` proved. `_mint`, `mint`: unknown at the unchecked balance credit; role guard, supply and frame proved. |
| `Examples/Benchmark/TokenExtensions/CappedSupply.lean` | Pinned OpenZeppelin 5.0.2 `ERC20Capped` (post-`_update` cap check). Constructor and `cap` proved. `_update`, `_mint`: unknown (cap bound beside unchecked saves, wrapped credit); mint supply and frame proved. |
| `Examples/Benchmark/TokenExtensions/Burnable.lean` | Pinned OpenZeppelin 5.0.2 `ERC20Burnable` over the `_update` hub. `_approve` proved. `_spendAllowance`, `_burn`, `burn`, `burnFrom`: unknown at guarded unchecked subtractions; burn frame and infinite allowance proved. |
| `Examples/Benchmark/TokenExtensions/VestingWallet.lean` | Pinned OpenZeppelin 5.0.2 `VestingWallet` ether release. Constructor and `end` proved. `_vestingSchedule`: unknown (ternary, nonlinear bound), before-start clause proved. `release`: unknown at the payment update. |
| `Examples/Benchmark/Tokens/ERC20.lean` | Pinned Solidity by Example ERC20. Full `transfer`, `_mint`, `_burn`, `mint`, `burn` clauses/frames proved. `approve`, `transferFrom`: unknown guarded two-key allowance frames. Supply equals finite-support balance sum: unknown sum syntax/update laws; approve normal-termination diamond proved; six other no-overflow diamonds unknown at checked-update definedness/range propagation. |
| `Examples/Benchmark/Tokens/ERC721.lean` | Pinned Solidity by Example non-safe ERC721 core. `ownerOf`, `balanceOf`, `approve`, `getApproved`, `transferFrom`, `_mint`, `_burn` proved, including unique owner slot, transfer approval clearing and frames. `setApprovalForAll`: unknown two-key frame; `_isApprovedOrOwner`: unknown short-circuit Boolean equivalence. Aggregate owner-count invariant and safe receiver callbacks unproved. |
| `Examples/Benchmark/Tokens/ERC1155.lean` | Pinned OpenZeppelin 5.0.2 callback-free `_update` core. `balanceOf`, `isApprovedForAll` proved. `_setApprovalForAll`, `setApprovalForAll`: unknown two-key frames. `_update`: unknown memory length lower bound, quantified snapshot frame and filtered prefix-sum invariant/update laws (duplicates, self-transfer and zero-address cases retained). |
| `Examples/Benchmark/Tokens/ERC20Capped.lean` | Pinned OpenZeppelin 4.9.6 cap constructor/getter and inlined capped base mint; exact unchecked balance-addition cases retained. Constructor and cap getter proved; full mint unknown at wrapped-add piecewise normalization/frame closure. Cap-bound component proved separately; no reachable supply-sum premise assumed. |
| `Examples/Benchmark/Tokens/ERC20Burnable.lean` | Pinned OpenZeppelin 4.9.6 burn/burnFrom, finite/infinite allowance spending and base burn; exact unchecked supply-underflow case retained. All four full obligations unknown at guarded two-key frames and wrapped-subtraction piecewise normalization; infinite-allowance component proved separately. |
| `Examples/Benchmark/Tokens/ERC721Burnable.lean` | Pinned OpenZeppelin 4.9.6 authorized NFT burn with owner/approval deletion, former-owner count and full frame; unchecked zero-count case retained. Full burn obligation unknown at guarded wrapped-subtraction/old-owner normalization; owner/approval-clearing component proved separately. |
| `Examples/Benchmark/Tokens/SolmateERC20.lean` | Pinned Solmate ERC20 (checked debit, unchecked credit, infinite-allowance shortcut). All five full obligations unknown at guarded two-key frames and wrapped-add/sub piecewise normalization; approve result/written slot proved separately. |
| `Examples/Benchmark/Tokens/HardhatToken.lean` | Pinned Hardhat tutorial Token. Constructor, `transfer` (funds guard, exact debit/credit, self-transfer, frame) and `balanceOf` proved. Supply sum and its two-account conservation corollary unknown. |
| `Examples/Benchmark/Tokens/ERC20Pausable.lean` | Pinned OpenZeppelin 4.9.6 pausable transfer, flattened. Constructor, `paused`, both guards, `_pause`, `_unpause` and the transfer hook proved; `_transfer`, `transfer` unknown at unchecked word effects; no-transfer-while-paused component proved separately. |
| `Examples/Benchmark/Tokens/ERC1155Supply.lean` | Pinned OpenZeppelin 4.9.6 per-id supply tracking. `totalSupply`, `exists` proved; `_beforeTokenTransfer` unknown at memory-array length bound, absent-id loop frame and the inexpressible filtered-sum effect. |
| `Examples/Summaries/Vault.lean` | Both callers and the bounded diamond result consume the cached typed math certificate. Actual unrelated/callee source edits test cache hit/miss. |
| `Examples/Summaries/Token.lean` | Both transfer callers consume the cached storage-writing certificate, retaining the allowance frame and bounded diamond result. Actual unrelated/callee source edits test cache hit/miss. |
| `Examples/Summaries/Library.lean` | Both recursion-free library-style callers consume the same cached increment certificate twice. Actual unrelated/callee source edits test cache hit/miss. |
| `Examples/Summaries/Pricing.lean` | Both quote callers and the bounded diamond result consume one cached typed certificate. Actual unrelated/callee source edits test cache hit/miss. |
| `Examples/Summaries/CallChain.lean` | The original three-edge value chain and repeated intermediate call consume the cached leaf certificate; intermediate wrappers are expanded. Actual unrelated/callee source edits test cache hit/miss. |
| `Examples/Summaries/StorageChain.lean` | Three call edges with seed, middle and outer each certified once; callers reuse the cached outer certificate once/twice, and leaf edits invalidate its transitive dependency key. Actual unrelated/callee source edits test cache hit/miss. |
| `Examples/Summaries/Support.lean` | Example-only typed certification, semantic wrapper expansion, bounded certificate-use-count checks, cache evidence retrieval and actual source-edit controls. Fixture serialization and edited-contract transport are not asserted. |
| `Examples/Summaries/BodyHalts.lean` | Concrete intrinsic body halts exercise both canonical certificate routes. |
| `Examples/ExecutableGoalBinding.lean` | Exact-target refutation and wrong-target, retained-value, argument and layout refusal examples. Test-only kernel replay is checked by `scripts/trust/executable-goal-replay.lean` in Lean CI. |
| `Examples/ExecutableRequestData.lean` | Shared synthetic request and nondefault raw contract data for quotation and retained-candidate examples; not source admission. |
| `Examples/FrontendValidation/SolcJson.lean` | Accepted and rejected literal controls for `J.get`, `J.opt`, `J.str`, `J.arr`, `J.str?`, `J.arr?`, `J.ref?`, `J.id?`, `J.hasOperatorFunction`, `J.operatorFunction?`, and `J.typeRef?`. |
| `Examples/FrontendValidation/SolcJson/Ir.lean` | Literal accepting/rejecting controls for IR channel selection, source/contract paths, lookup, and extracted text. |
| `Examples/FrontendValidation/SolcJson/CallMetadata.lean` | Literal profile, call-shape, static-target, location and attachment controls; structural metadata only. |
| `Examples/FrontendValidation/SolcJson/YulIngress.lean` | Literal JSON grammar, metadata, documentation safety and closed/scoped ingress controls; no source or execution authentication. |
| `Examples/FrontendValidation/SolcJson/BodyHelpers.lean` | Literal rational, expression, tuple, storage-reference, aggregate and declaration-owner acceptance/refusal controls. |
| `Examples/FrontendValidation/SolcJson/YulReferences.lean` | Literal declaration IDs, namespace selection, shadowing, source spans, occurrence collection and unique reference coverage controls. |
| `Examples/FrontendValidation/SolcValidation.lean` | Inline accepted and rejected controls for the frozen solc literal, lexer, parser, data lookup, structural and renaming validators. |
| `Examples/DecisionResidue.lean` | M7-next: residue members (halting `||` APF guard valid and false; VA1 mapping-field and normalization-budget labels; a leaf every hash try refuses), witness controls (in-target non-residue feature fixtures of earlier milestones answered through `DecisionTheorem'`; the answering route is not pinned) and the negative control (a valid and a false residue leaf, neither claimed). |
| `Examples/Tactics/OpenLoops/RowsNine.lean` | Existing `binomialRowsNine` obligation, checked with chunk 128 and preserved in the non-default H109 slow library and CI/full/lane-end/axiom-audit closure. Scoped CI acceptance uses 600 s; the 300 s default/VM STOP remains. |
| `Examples/Tactics/OpenLoops/RowsNine/{Checkpoint,Stage1,Stage2,Stage3,Finish}.lean` | Kernel-checked continuation checkpoints for the unchanged nine-row binomial walk; 128-step chunks, the original aggregate iteration allowance, and one slow-library time cap per module. |
| `Examples/RedTeam/Backend/AliasNoWorld.lean` | Red-team witness: with an entry `uint[] storage` alias in `uint[][] rows;`, `compilerTotal`'s conclusion holds at every `L ≤ Lmax` and frame while no world is an `Input` (`Frag.init` flags the alias index-free). |
| `Examples/RedTeam/Backend/TransientSstore.lean` | Red-team witness: `t = 7;` on `uint transient t;` is accepted by the compiler endpoint and compiled to `SSTORE` on the persistent store, the same code as for `uint t;`; no false theorem. |
| `Examples/RedTeam/Backend/ShortErrorData.lean` | Red-team witness: `decodeError` and the Source `errorStringBytes` bind the empty reason on 36 bytes (`Error` selector, one zero word), where solc skips `catch Error(string)` below 0x44 bytes; no false theorem. |
| `Examples/RedTeam/Backend/YulCommentCarriageReturn.lean` | Red-team witness: the Yul import lexer ends a `//` comment at LF only, so `sstore(0,1) //c\r sstore(1,2)` loses the second write where solc runs it; no false theorem. |
| `Examples/RedTeam/Calculus/DiamondRecursion.lean` | Red-team witness: `⟨ spin(); ⟩ false` is valid for `function spin() { spin(); }` (the recursion bound's `exhausted` frame is accepted by the diamond), though no run returns. |
| `Examples/RedTeam/Calculus/TermsWtSymbol.lean` | Red-team witness: the term `wt(storage)` denotes `true` on every storage, so `wt(storage) = true` is valid while the predicate `wt(storage)` is refuted on a dirty typed storage. |
| `Examples/RedTeam/Calculus/TermsHaltingIndex.lean` | Red-team witness: a read at a halting index (`m[x - 1]` at `x = 0`) reads slot `0`, so `x == 0 → m[x - 1] == m[0]` is valid while `¬(x - 1 = 0)` is valid too. |
| `Examples/RedTeam/Calculus/NotationUndefinedEq.lean` | Red-team witness: `0 - 1 = 0 - 2` and `1 / 0 = 2 / 0` are valid while `¬ 0 - 1 == 0 - 2` is valid too; `ensures \result - 1 == \result - 2` is proved for a function returning `0`; the order on halting operands has no trichotomy. |
| `Examples/RedTeam/Calculus/NotationAndPrecedence.lean` | Red-team witness: formula-level `&&` binds tighter than `¬`, `{U}` and a modality (`∧` does not), so `¬ x == 1 && x == 2` is valid and its `∧` twin refuted. |
| `Examples/RedTeam/Calculus/NotationHiddenBinder.lean` | Red-team witness: `¬ x < 0 where int x` (refuted) and `where uint x` (valid) print the same `dl{ ¬x < 0 }`, which reads back as the unsigned one. |
| `Examples/RedTeam/Calculus/NotationInternalMsgValue.lean` | Red-team witness: `spec!{g}` of an `internal` function assumes `msg.value == 0`, so `ensures \result == 0` is proved for `return msg.value;` though a call under `msg.value == 5` returns `5`. |
| `Examples/RedTeam/Calculus/NotationNarrowSpec.lean` | Red-team witness: a clause adds `uint8` values at 256 bits: `ensures \result + 1 == 256` is proved for a `uint8` result `255`, where the same sum in a body reverts. |
| `Examples/RedTeam/Calculus/StmtAssignableDangling.lean` | Red-team witness: `assignable \nothing` is proved for a function that writes through a storage alias dangling past the final length; the next `push()` reads the written `5`. |
| `Examples/RedTeam/Calculus/NotationUpdateBox.lean` | Red-team witness: `{ x := 0 - 1 } false` is valid read at the box and refuted at the diamond, and both print the same. |
| `Examples/RedTeam/Calculus/PreconditionsNested.lean` | Red-team witness: `true → (false → false)` has `Fml.PreconditionsPossible` (only the outermost antecedent is audited) and is valid with the postcondition `false`. |
| `Examples/RedTeam/Calculus/SpecOldBalance.lean` | Red-team witness: `\old(this.balance)` compiles to the balance after the call, so `ensures this.balance == \old(this.balance)` is proved for a function that transfers 1 wei out. |
| `Examples/RedTeam/Calculus/SpecInvariantNoCtor.lean` | Red-team witness: with an implicit constructor nothing owes the `invariant`; `ensures \result == 5` is proved under `invariant a == 5` while the deployed contract (`uint a = 4`) returns `4`. |
| `Examples/RedTeam/Calculus/SpecOverload.lean` | Red-team witness: `spec!{h}` of an overloaded `h` is the first overload's; the second's `ensures false` is never owed; no theorem shown false. |
| `Examples/RedTeam/Calculus/SpecReturnShadow.lean` | Red-team witness: for a named return `b` shadowing a state variable, `ensures b == \old(b) + 1` reads `b` as the return and `\old(b)` as the state variable, and is proved beside `assignable \nothing`; no theorem shown false. |
| `Examples/RedTeam/Evm/Dup17.lean` | Red-team witness: `rows.push(one)` of a 16-word static value is in the compiler fragment and compiles to `DUP17`, which the abstract machine runs and the EVM does not have; no false theorem. |
| `Examples/RedTeam/Frontend/QuotedInvariant.lean` | Executable witness of quoted loop-invariant constant substitution; typed admission controls and fixed-byte value inequality. |
| `Examples/RedTeam/Frontend/ConstantWrapViaIR.lean` | Witness: via IR solc decides a constant's overflow once for all uses; the import decides per use (`f()` fails, solc returns 44). |
| `Examples/RedTeam/Frontend/IndexedEmitLegacy.lean` | Witness: legacy solc evaluates an indexed event argument first; the import keeps source order (12 against 21). |
| `Examples/RedTeam/Frontend/NamedArgsViaIR.lean` | Witness: via IR solc evaluates named arguments as written; the import puts them in parameter order (123 against 231). |
| `Examples/RedTeam/Frontend/AttachedCallLegacy.lean` | Witness: legacy solc evaluates an attached library call's arguments before its receiver; the import runs the receiver first (12 against 21). |
| `Examples/RedTeam/Frontend/FallbackInvariant.lean` | Witness: a `fallback` that breaks the contract invariant gets no obligation; `get`'s specification is proved, and `get()` after the fallback fails its `assert`. |
| `Examples/RedTeam/Frontend/ForcedBalanceInvariant.lean` | Witness: an invariant `address(this).balance == 0` is assumed at entry and `get`'s specification proved; forced ether makes `get()` fail its `assert` under solc. |
| `Examples/RedTeam/StorageLayout/BoolPacking.lean` | Concrete full-word/solc mismatches for adjacent booleans, fixed and dynamic boolean arrays, packed structs and the following field. External metadata reproduced by `check-solc.cjs` and `Layout.sol` beside the module. |
| `Examples/RedTeam/StorageLayout/ReferenceChecks.lean` | Executable independent Keccak vectors for dynamic arrays, mappings inside mapped structs, packed boolean array base and ERC-7201 namespace; reference runner `check-reference.py`. |
| `Examples/RedTeam/Statement.lean` | Unfrozen draft candidate for `Solidity.Goals.soundnessRedTeam` (corpus closure): `RedTeamCorpusClosed` asserts every catalogued red-team finding (42 modules, each with its family, kind and the exact types of its named witnesses) holds, proved by `redTeamCorpusClosed`; `uncovered` lists the 13 modules with only evaluation or metaprogramming evidence; `#red_team_census` checks the two lists partition the imported corpus. No module imports it (only the generated root); binds no goal. |
| `Examples/RedTeam/Source/Run.lean` | Red-team harness: source text through the checked parser, `elaborate`, `deploy` and `runTx` in the toy environment; the outcomes and the log data. |
| `Examples/RedTeam/Source/AnonymousEvent.lean` | Red-team witness: `emit` of an anonymous event records four selector bytes where solc logs empty data and no topics; logs are not observations, no theorem refuted here. |
| `Examples/RedTeam/Source/BaseArgOrder.lean` | Red-team witness: base-constructor arguments run in source order (`a = 1`, `b = 2`) where solc runs `B`'s first (`a = 2`, `b = 1`), both pipelines; a second text differs under legacy only; no theorem refuted here. |
| `Examples/RedTeam/Source/ConstructorBalance.lean` | Red-team witness: `address(this).balance` in a payable constructor reads 0 where solc reads the deployment's value; no theorem refuted here. |
| `Examples/RedTeam/Source/IndexedEventOrder.lean` | Red-team witness: under legacy `emit E(f(), g())` with indexed parameters runs `f` first where solc runs the indexed arguments first, right to left; no theorem refuted here. |
| `Examples/RedTeam/Source/GetterIndexRevert.lean` | Red-team witness: a public array getter past the end reverts with `Panic(0x32)` where solc reverts with no data, both pipelines; no theorem refuted here. |
| `Examples/RedTeam/Source/ConstructorSelfPayment.lean` | Red-team witness: `transfer`/`send` to `address(this)` in a constructor debits the contract and credits nothing, where solc keeps the balance; no theorem refuted here. |
| `Examples/RedTeam/Source/StructSignature.lean` | Red-team witness: a function with a struct parameter is dispatched on the selector of `b(tuple)`, so the call with solc's `b((uint8,bool))` reverts; no theorem refuted here. |
| `Examples/RedTeam/Statements/InFragmentNames.lean` | Witness: `Shrink.Lowering.InFragment` (premise of `loweringBySimulation`/`V2`) is name matching alone; a compilation with no entries is `Accepted`. |
| `Examples/RedTeam/Statements/BackendTotalZeroBound.lean` | Witness: `compilerTotal`'s conclusion holds at array bound `L = 0` for a dynamic-array contract while every input is refused. |
| `Examples/RedTeam/Statements/GoalPinsUnsat.lean` | Witness: `goalPinsCorrect` is false as stated (`Laws.check_exact` parses as `(Observed → check = out) ↔ CheckGraph`); also the pin graph of a folded definition ignores its body. |
| `Examples/RedTeam/Syntax/LiteralFolding.lean` | Red-team witness: literal expressions with `%`, `**` or `<<` run as `uint256` arithmetic (`7 % 2 / 2 * 2` returns `0`, `2 ** 256 - 1` reverts) where solc folds them exactly (`1`, `2^256 - 1`). |
| `Examples/RedTeam/Syntax/NegNegPrinter.lean` | Red-team witness: the program and clause printers write `-(-y)` as `--y`, a Solidity pre-decrement; runs of both programs from `y := 3` disagree. |
| `Examples/RedTeam/Trust/ExternBoundary.lean` | Controlled kernel/native disagreement exposing the source trust lint's missing external-implementation inventory; no false theorem. Companion Node test pins the weak lint and stronger census boundaries. |
| `Examples/RedTeam/Trust/HeadlineAxioms.lean` | Exact registered headline/endpoint type checks and transitive axiom queries; intrinsic model and instruction-list boundary only. |
| `Examples/RedTeam/Trust/AxiomInjectionLint.lean` | Checker-coverage witness: programmatic declaration injection (`.axiomDecl` via `addDecl`, `addDeclWithoutChecking`) adds an unchecked logical dependency from safe elaboration code with no `scripts/check-trust.mjs` finding, so the fast `checks`/`gate.sh` path (which runs the lint, not `AxiomAudit`) stays green; companion Node test pins the lint blindness and that `#print axioms` is the real guard. No false theorem. |
| `Examples/RedTeam/Typing/AddressRange.lean` | Red team: `address a = 2^200; address b = a + 1;` (both rejected by solc) elaborate and run to an address above `2^160`. |
| `Examples/RedTeam/Typing/BytesIntMix.lean` | Red team: implicit `uint8`↔`bytes1`, a short hex literal at `bytes2` and `bytes1 + bytes1` (all rejected by solc) elaborate and run. |
| `Examples/RedTeam/Typing/ConstantWrite.lean` | Red team: assignments to a `constant` and to an `immutable` outside the constructor (rejected by solc) elaborate and change the values. |
| `Examples/RedTeam/Typing/EnumConversions.lean` | Red team: implicit enum↔`uint` conversions and `E(5)` (rejected by solc) elaborate; the last runs to a panic. |
| `Examples/RedTeam/Typing/Mutability.lean` | Red team: a `view` body writing storage, a `pure` body reading it and `msg.value` in a non-payable function (rejected by solc) elaborate and run. |
| `Examples/RedTeam/Typing/NarrowRootWrite.lean` | Red team: widths live outside `Ty`, so the typed statement `s = 300;` at a `uint8` root is a `Stmt` and its run leaves `s > 255`. |
| `Examples/Panic/Origins.lean` | Typed panic-origin regressions V1 erases the cause of a panic. |
