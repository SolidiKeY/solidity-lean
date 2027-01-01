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

## Playground verdict boundaries

The witnesses in `Solidity/Examples/RedTeam/Hunt/PlaygroundVerdicts.lean`
concern the request-to-obligation translation and the information in a row.
The playground soundness claim concerns the obligation actually built; it does
not itself establish that the obligation captures every Solidity call. The
first three findings use requests derived from the pinned solc 0.8.34 AST;
the fourth uses hand-edited requests that solc does not produce. The row
results are checked evaluations of the runtime, while the named theorems below
are kernel-checked properties of captured formulas or readers. The file's EVM
comparisons are external executions, not Lean proofs of compiler equivalence.

- **Constants (`Constant`).** `uint constant X = 5` is translated as a
  storage root with its initializer retained separately, but the function
  obligation does not assume that initializer. Returning `X` under
  `ensures \result == 5` is refuted at `X = 0`, while returning literal `5`
  is proved. `named_wrong`, `named_declared`, and `literal_right` capture the
  distinction; the solc-compiled example returns 5.
- **Call facts (`Environment`).** The plain obligations omit the value bound
  `msg.value < 2^128`, payment credit to `address(this).balance`, and the
  `0 .. 2^160 - 1` range of an address parameter. Thus `supply`, `balance`,
  and `param` are refuted even though the corresponding call facts rule out
  the exhibited states or argument. `supply_wrong`, `balance_wrong`, and
  `param_wrong` witness the refutations; `supply_bounded`, `balance_credited`,
  and `param_in_range` show the respective restricted claims. The value bound
  is a chain-supply assumption, not an unrestricted EVM rule; an out-of-range
  address argument is rejected by the ABI decoder.
- **Vacuous precondition (`Vacuous`).** `requires false` and
  `ensures \result == 1` yields a `proved [specified]` row with an empty
  reason and no indication that the precondition is unsatisfiable. `no_entry`
  and `vacuous_holds` establish the vacuity; `control_wrong` refutes the same
  postcondition without the precondition. This is a valid partial claim, not
  evidence that the postcondition holds for an actual call.
- **Hand-edited AST (`Edited`).** A function returning `a` with
  `ensures \result == b` is refuted with structured solc documentation. If
  that documentation is replaced by a plain string, it is accepted as absent
  and the row becomes `proved [diamond]`; `plain_lost` and `node_read` explain
  the reader behavior. Separately, changing the identifier's
  `referencedDeclaration` from `a` to `b` while retaining the name `a` leaves
  the refuted row unchanged: `reference_ignored` shows that this identifier
  translation uses the name. These edited inputs are not solc output, so the
  examples do not assert that solc emits inconsistent references.

## Evaluation order

Legacy and `.viaIR` presets select expression schedules, not every compiler
pipeline behavior. Preserve early reads before later effects and conditional
operand evaluation. Internal-call implicit-copy/effect interactions remain a
viaIR alignment gap (`copiesBeforeEffects`). Reference-source/target ordering
also has documented limits. Zero-modulus ADDMOD/MULMOD behavior differs between
the source failure abstraction and raw opcodes.

## Memory structs that hold a mapping

`MappingCopy` in `Solidity/Examples/RedTeam/Hunt/DeleteCopies.lean` records a
program that Source accepts and solc refuses. With
`struct M { uint n; mapping(uint => uint) m; } M s;` the function body is
`s.n = 4; M memory k; s = k; return s.n;`.

- **Source.** The unit passes the static checker's predicate (`well_formed`) and
  elaborates (`accepted`, `body_eq`). `M` has no memory fields in the model,
  because its mapping has no memory type, so the object of `k` is empty and
  `s = k` writes no member. In the evaluated via-IR run `f` returns 4 and `s.n`
  is still 4 (`copy_writes_nothing`), although `k` was never written: copying a
  default `n` would leave 0.
- **One struct deeper.** With `struct W { M i; uint z; } W s;` the body
  `s.i.n = 4; s.z = 5; W memory k; s = k;` copies in part: `s.z` becomes 0 and
  `s.i.n` stays 4. Two `#guard` runs of the source text (`partialCopy`), legacy
  and via-IR, check this; it is not a theorem.
- **solc 0.8.38.** Both pipelines refuse both programs at the declaration of
  `k`, with TypeError 4061: "Type struct T.M memory is only valid in storage
  because it contains a (nested) mapping." (`T.W` in the second program). The
  difference is therefore acceptance, not two results of a compiled copy; solc
  has no run to compare.

The typed `sol[D]{ … }` front end refuses `M memory m;` as solc does. The witness
covers local declarations only, not parameters or returns of such a type. The
gap is open: Source neither refuses the declaration nor requires a mapping-free
type in the rule for this copy (`Typed.assignCopy`).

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
