# Model and Solidity differences

Source/tests define operational behavior. These caveats prevent a model proof
from being mistaken for unrestricted chain correctness. The approved full-scope
target remains [coverage-plan.md](coverage-plan.md); gaps are work, not exclusions.

| Area | Boundary to retain |
|---|---|
| Failures | `assert` panic is rejected by both modalities. Ordinary arithmetic/index failures can collapse to revert, which box accepts. Exact catch payload support is local, not universal error equivalence. |
| Exhaustion | Both modalities accept model exhaustion; a diamond is not automatically successful execution or gas-bounded termination. |
| Allocation/length | Mathematical storage lengths and admitted allocations need not obey all solc `2^64` allocation limits; capacity and layout bridges remain explicit premises. |
| Layout view: slot `bytes` | `Solidity.Yul.Layout.geometry` keeps the plain length in the head slot and all data at `keccak(slot)`, with a data footprint of every reachable slot (`2^251`). solc's short/long encoding (`2 * length + 1`, short data in the head slot) is not modeled: it cannot hold a length of `2^255` or more, which `Shrink.Layout.Fits` admits. The view does not describe compiled storage of `bytes`/`string`. |
| Layout view: nested memory | `Solidity.Yul.Layout.geometry` places nested static aggregates inline and a nested dynamic array or `bytes` as a two-word header (length, data address) at a location with nonzero `offset`; solc stores one pointer word per nested reference. Writes through such a header are refused. Only objects with word members at offset 0 (`memoryShapeLayout`) match solc memory. |
| Constructors | Initial balance is modeled from `msg.value`; pre-existing balance at a predictable deployment address can invalidate this simplification. |
| Address zero | The model assumes no code at zero; the assumption is not proved from an arbitrary world. |
| Payments/callbacks | Funding and acceptance are explicit; stipend policy is not a proof of gas adequacy. Full-gas calls may re-enter. |
| Static frames and call depth | `callAddr` checks a nonzero value in a static frame before the 1024 depth limit, in EVM `CALL` order (`WriteInStaticContext` before `generic_call`'s depth check). In a static frame at depth 1024 a value call aborts the frame; only a call that passes that check meets the ordinary depth failure (`Examples/StaticCallOrder.lean`). Gas is not modeled. |
| Hashes/precompiles | Computation/vectors do not establish external-precompile equivalence or collision resistance. Keep any hash/layout premises. |
| Specifications | Storage frames can be stronger than the pinned SolKey synthesizer. Ledger/length frame permissions remain separately supported or refused; no implicit frame coverage. |
| Specification arithmetic | A clause's `+`, `-`, `*`, `/`, `%` are Solidity's checked operations at the operands' type (`Calculus/SurfaceSpec.lean`; arithmetic next to a ledger entry `net(a)` is KeY's): an overflowing term halts, and a relation or an `==` with one halting side is false (`==` of two halting sides holds). SolKey's `SpecCompiler` (pin `8f0bb7a5`) emits KeY's `+`, `-`, `*`, `div`, `mod` on the unbounded sort `int` (`intHeader.key`, `intDiv.key`), and bounds a `uint` parameter below only. So a clause true over the integers can be false here: OpenZeppelin's `ceilDiv` and `average` (SolKey's `contracts/real-world/OZMath.sol`) are refuted by the interpreter at `a = 2²⁵⁶ - 1` and are true of the same values over `Int`; `tryAdd` is proved here and holds for every argument over `Int` (`Examples/Tactics/SpecArithReading.lean`). Where no intermediate leaves its type's range, the readings agree on `+`, `-`, `*` and on `/`, `%` of nonnegative operands with a nonzero divisor. They also differ without overflow on signed `/`, `%` (Lean truncates, `Int.tdiv`/`Int.tmod`; KeY's `div`/`mod` are Euclidean: `-7 / 2` is `-3` against `-4`) and on a zero divisor (Lean halts; KeY's `div(a, 0)` is unspecified). Aligning them is a semantic change, not made. |

## Fixed differential findings (H10233)

Two deltas found by the differential fuzzer against solc 0.8.38 and EthereumJS
now agree (`scripts/differential/regressions/fuzzer-findings.lean.test.mjs`):

- Inside `unchecked`, a signed `a /= b` wraps as `a = a / b` does: the minimum
  divided by `-1` is the minimum (fixture
  `scripts/differential/findings/arithmetic-4e92529160f1e59a9b05e27c.json`;
  Solidity documentation, "Checked or Unchecked Arithmetic"). The elaborator's
  compound-assignment arm (`Syntax/Elab/Arms.lean`, `wrapsOpAssign`) reads it
  through `narrowWrapNode` under `unchecked`, and the lowering decoder's checkedness
  component reads `/=` with the operator table of `/` (its `Mode.compound`,
  commit `3c99bc9055`, followed the earlier model and is removed).
- A checked signed `a ** n` whose magnitude reaches `2^256` reverts with
  `Panic(0x11)`, not empty data (fixtures `arithmetic-{c7ce6c47,eb1d3fa7,95ea63a8,
  53236b68,f0515df3,3fab9cb6,e681b46d,cef229ac}*.json`; Solidity documentation,
  "Panic via assert and Error via require", code `0x11`). Where failure data is
  observable, the elaborator's hoist of a checked signed `**`
  (`Syntax/Elab/Arms.lean`) emits the additive v2 guard
  `NumericV2.checkedSignedPower` (`panicStmt 0x11 (powerFits a b)`, exact by
  `NumericV2Correct`) before the unchanged v1 value `Val.checkedSignedPower`.
  The v1 value alone still fails with empty data, so a path that reaches it
  without the guard does not carry the payload: the elaborator's typing fallback
  (`Syntax/Elab/Values.lean`, used where failure data is not observed or an
  overflow guard is set) and the `Backend` signed-power passes
  (`Backend/Passes/StatefulPower.lean`, `Backend/Scalar/SignedPower.lean`).

## Evaluation order

Legacy and `.viaIR` presets select expression schedules, not every compiler
pipeline behavior. Preserve early reads before later effects and conditional
operand evaluation. Internal-call implicit-copy/effect interactions remain a
viaIR alignment gap (`copiesBeforeEffects`). Reference-source/target ordering
also has documented limits. Zero-modulus ADDMOD/MULMOD behavior differs between
the source failure abstraction and raw opcodes.

## Modifier placeholder frames

Legacy reuses parameter/return slots across placeholders; viaIR uses distinct
invocation slots while retaining shared referents. Unsupported storage-alias
return shapes remain refused. A finite matching trace is not a universal
compiler theorem.

## Dirty locals after assembly

Cleaning narrow integers/bools at a Solidity use can discard raw bits that a
later assembly read observes. Readback requires its actual no-later-raw-read
condition; it is not general Source/assembly correspondence.

## Overloads differing only in return types

Solc rejects them. Source elaboration can accept and select the first; the P9
whole-program checker refuses such units. Do not infer source validity solely
from elaboration success.

<a id="where-the-interpreter-follows-solc-not-key"></a>

<a id="remaining-deltas-documented-intentionally-out-of-scope"></a>

<a id="arrays-past-their-end"></a>

<a id="transfer"></a>
