# Examples
`Examples/Chains/` ([derivation rules](../../.claude/rules/derivations.md)): calculus-order printed chains; fresh names via `open scoped Solidity.Scoped`.

| Module | Its examples |
|---|---|
| `Examples/Chains/Storage.lean` | Storage writes and reads, roots, rebinding, index, `push`/`pop`, nonsimple paths, side effects in receiver and index. |
| `Examples/Tactics/CheckedBlock.lean` | `checked { … }`: an underflow refuted inside the block and valid outside it, what the block writes, guards discharged by the closer, `&&` and a loop's condition in evaluation order, a narrow type's `assert`; `ignoringOverflow { … }`: a diamond that holds only with the overflow assumed away. |
| `Examples/Tactics/Bytes.lean` | `bytesN`, `bytes` and `string` as solc runs them, on the elaborator's reading (`docs/semantic-gaps.md`, "Bytes and strings"): literals left-aligned, comparison, bitwise operators, indexing (out of range reverts), `.length`, conversions between sizes and to `uintM`, implicit widening; in state variables, mapping keys and values, parameters and returns. |
| `Examples/Tactics/Hashing.lean` | `keccak256` (one byte string hashed twice), `abi.encode`/`abi.encodePacked` layouts proved, `abi.decode`, the `concat`s and a dynamic encoding run (`#run`), a `mapping(string => uint)` keyed by the hash (`docs/semantic-gaps.md`, "Hashing and the ABI"). |
| `Examples/Tactics/HashingNames.lean` | `Names` (`mapping(string => uint) ids`), §3's contract of `Examples/Tactics/Hashing.lean`, light so that `Examples/DecisionHashes.lean` does not import the hashing examples. |
| `Examples/Tactics/AbiFeatures.lean` | Kernel ERC-7201/byte-roundtrip proofs, ABI layouts, type rejection and malformed decoder input regressions. |
| `Examples/Tactics/AbiFeaturesImport.lean` | Exact-solc-0.8.38 source fixture, namespace/ABI/recovery runs and a deliberately false assertion. |
| `Examples/Tactics/Recovery.lean` | Kernel generator/address reductions and valid/high-s/invalid/boundary recovery vectors. |
| `Examples/Tactics/ComputedRevert.lean` | Exact execution certificates for computed reasons, alias writes, empty payloads and eager require arguments; nested catch executable guards and rejected assembly imports. |
| `Examples/Tactics/FunctionTypes.lean` | Internal function types on the elaborator's reading (`docs/semantic-gaps.md`, "Function types"): a value is its function's tag, a call through it a dispatch over the functions of its signature; in locals, parameters, returns, state variables and struct members; reference arguments (memory/storage arrays, nonrecursive structs) dispatched by reference with aliasing runs; tuple assignments with several value returns and struct memory returns through function values, non-name callees included; an unassigned value reverts when called, `delete`, `==`; external address/selector projection, guarded cancellation and overflow-rejection regressions. |
| `Examples/Tactics/MemoryReturns.lean` | Several returns with memory ones (`CallRet.rets`, `RetBinders.snocMem`): kernel-checked runs of a value and a memory return, two memory returns with aliasing of a returned parameter, the unassigned default, a rebound target, two fresh objects, `bytes memory`, an omitted target, a narrow element, the same through function values named and not (`fnTupleDispatch`), two calculus proofs of the value target, the printed program; storage returns among several, a target of another element width, a mismatched return location and a narrow element through a function value refused. |
| `Examples/Tactics/CleanTail.lean` | Dirty array tails (O6): `Tokens.dangling` reachable and not clean, a push recycling a dirty slot (`reused_slot_retains_value`), runs that repair it, and the boundaries refuted (`leaveDirty_boundary_rejected`, `interruptRepair_callback_boundary_rejected`). |
| `Examples/Tactics/TailMode.lean` | The option of O6: `tokens.push()` read back proved under `ValidTail .clean` by `sol_prove` and `sol_decide` (`pushRead_clean`, `pushRead_clean_box`, `pushAlias_clean`), refuted under `.solc` at `Tokens.dangling` (`pushRead_solc_refuted`), and a dirty write of the program read back under either (`recycledWrite_solc`); as a contract's invariant (`Prog.exposesNone` decided, `pushRead_reachable`). |

`Examples/Tactics/`: `⊨ᶠ dl!{ … }` via `sol_symex; sol_close` or `sol_decide`, `⊢ φ` via one `apply` per taclet, and runs:

| Module | What it shows |
|---|---|
| `Examples/Tactics/Aggregates.lean` | Inline common typing, snapshot timing, aliasing, tuple captures, negative admission and kernel execution checks. |
| `Examples/Tactics/AggregatesImport.lean` | Pinned Solidity 0.8.38 aggregate fixture, imported nonvacuity runs and a symbolic literal proof. |
| `Examples/Tactics/AggregateSlices.lean` | Stable slice identities, endpoint/index effects, binary schedules and catchable bounds panic. |
| `Examples/Tactics/Lifetime.lean` | Escrow lifetime safety, concrete payment/refund witnesses and persistent settlement possibility; rollback, time, payment, fresh-memory, exhaustion and failed-deployment regressions. |
| `Examples/Tactics/ContractWorldSource.lean` | Restricted complete source new/try-new and linked storage-field mutation fragments, with environment-admission and positive/negative regressions. |
| `Examples/Tactics/TransientWorld.lean` | Kernel controls for delegate-owned transient cells, distinct instances, transaction reset and rollback of successful descendants. |
| `Solkey/QuantifiedDiamond.lean` | Separately pinned legacy/viaIR scalar quantified-loop imports, all eight obligations retained. |
| `Examples/Tactics/AllLeftLater.lean` | Quantified premises at a later universal index, a program local and an anonymised invariant-loop counter, through the public strategy and closer; proved and unavailable guard cases. |
| `Examples/Tactics/ArrayScans.lean` | Pinned-solc unsigned and signed ABI array scans, later loop-counter instances, box safety and a diamond termination proof with a supplied variant. |
| `Examples/Tactics/Rigid.lean` | A memory-writing diamond loop proved by bounded rigid branch pruning; forty self-doublings refuse before exponential substitution, contradictory unused premises conservatively retain both branches, and a division-by-zero prefix stays invalid. |
| `Examples/Tactics/OpenLoops.lean` | The original pinned-solc open-loop source and its three-row nested-memory binomial; the retained nine-row obligation is in `Examples/Tactics/OpenLoops/RowsNine.lean`, in the H109 slow library. |
| `Examples/Tactics/Nonlinear.lean` | Symbolic/strict/coefficient multiplication order for both signs, four-variable product bounds, compound and difference squares, budget/noise regressions and checked Solidity multiplication order. |
| `Examples/Tactics/CallbackStrategy.lean` | The strategy with callbacks: `withdrawSafe`, a value call, a `try` with and without `noCallback`, a gas-limited send then a `try`, an `if` on a condition that is not a local, a loop unwound and a payment's operand captured where they call back (`ProvesC.capture`, `ProvesC.loopExit`), by `sol_prove`; `sol_derive?`'s walks pinned. |
| `Examples/Tactics/Nonvacuity.lean` | A normally returning program's true result proved and false result refuted and unprovable; strict primitive capture realizability and delayed landed-binder macro regressions. |
| `Examples/Benchmark/*.lean` | solkey's benchmark contracts with their `@custom:key` clauses proved (`Counter`, `SimpleStorage`, `Mapping`, `Purchase`, `Coin`, `EtherWallet`, `ERC20`), and `Syntax`, which pins what elaborates away (units, casts, events, errors, enums, struct constructors, modifiers). |
| `Syntax/Numeric.lean` | Typed value composition for checked signed power, with distinct signed base and unsigned exponent. |
| `Examples/DecisionHash*` | The closer's decision on leaves with hashes: mapping keys, kinds, mixed and five-string families, quantifiers, updates and kernel checks. |
| `Examples/Tactics/StaticStorageCompatibility.lean` | Inhabited conditional frame, changed balance, reentry refusal and malformed decoder controls; no opaque static preservation assertion. |
