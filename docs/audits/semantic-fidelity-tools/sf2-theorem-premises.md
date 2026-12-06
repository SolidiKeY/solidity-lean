# Finish-line theorem premises and input filters

Audit target: `203da071f130006167665108435788785007c44e`. This is a read-only semantic audit: no Lean, goal, plan, premise, semantics or registration changes. The explicit H7586 restriction takes precedence over the generic instruction to state `soundnessRedTeam`; that goal and `lowerLoopsCorrect` remain `Unstated`.

## Method and evidence boundary

Read definitions and proof text with `rg`; use master history with `git log -S/-p` to distinguish introduction from narrowing. Solidity meaning is judged against external specifications, never inferred from agreement between this repository's compiler and interpreter. Existing red-team/differential witnesses and documented deviations are reused, not counted as new findings without an additional hidden bug.

`docs/audits/direction.md`, `docs/audits/prior-art-lowering.md` and `docs/solc-alignment.md` supply previous scope analysis. The requested `docs/audits/semantic-fidelity.md` is absent at the assigned base and has no path history in the fetched master: its contents are UNVERIFIABLE. Absence of a discovered counterexample does not establish semantic fidelity.

Axioms boundary: the repository pins Lean 4.24.0, but no Lean/Lake executable was found on PATH. This audit builds nothing. Existing `#print axioms` assertions are source evidence, not newly executed kernel checks. Runtime axiom verification is UNVERIFIABLE; no RUNTIME_GATE_PASS is claimed.

## External semantic reference

[Solidity 0.8.30 control structures](https://github.com/ethereum/solidity/blob/v0.8.30/docs/control-structures.rst): lines 13–16 give usual while/do/for/break/continue/return semantics; lines 525–566 require checked overflow by default, lexical unchecked wrapping, no inheritance by called functions, and division-by-zero checks even in unchecked blocks; lines 633–643 enumerate panic codes. A bounded source horizon is not Solidity gas and syntactic output acceptance alone is not source-to-bytecode correctness.

## Inventory status

This checkpoint establishes the audit boundary. Detailed component inventories, history, findings, clean checks and finder/skeptic adjudication follow in subsequent commits. This document is not yet a completed exhaustive audit.

## Loop family boundary

`Solidity/Goals/Finish.lean:projectFinished` conjoins all seven components; it supplies no new premise. `Solidity/Goals/Loops.lean:lowerLoopsCorrect` remains opaque `Unstated`, introduced by `98942e2bf` when goals were split. It is not a theorem proved by assuming false.

`Solidity/Correctness/Lowering/Loops/Statement.lean:LoopFamilyCorrect` conjoins `NormalFamilyCorrect` and `ReturnFamilyCorrect`. These are explicitly family theorems, not the finish-line producer theorem. The family statements were introduced by `106fdcedae5c020360af76a1dacefdfc36897b76`.

- `NormalFamilyCorrect`: arbitrary shape, Source environment/context, return types, mutability/loop/unchecked flags, intrinsic contract/context, context map, Boolean position pair, shape-specific extra data, fresh names and output; requires `Accepts`, exactly output equality with the constructed family program. Shapes: while-break, for-break, while-continue, do-break, while-reset, do-continue.
- `Pair`: Boolean Source indices `i/a`, Boolean target slot types `hi/ha`, and map equations `mapI/mapA`. No distinctness assumption is present. Fresh names are unconstrained intrinsic names.
- `Endpoint`: arbitrary Source globals/frame/fuel/placeholder count/optional placeholder, initial Source/target state and value relation R; requires related initial locals, Boolean reflection (`R v b → v = bool b`) and a related false literal at every heap type. Concludes existence of normal Source and successful target results, related final locals, unchanged target globals and an empty Source journal at the shape's horizon offset. Neither global storage correspondence nor physical gas is claimed.
- `ReturnFamilyCorrect`: four shapes (while-return, do-return, return-flag, while-return-then), arbitrary typed contexts, context map, pair, extra data and fresh names. It directly selects the constructed target program, embedding and witness; `RetAccepts` is an equality predicate used separately for producer samples, not an additional premise of this theorem.
- `RetEndpoint`: the same three relation premises as `Endpoint`; empty return-type list; Source result may be return or normal, distinguished by a Boolean target witness. It preserves locals/global facts at a fixed horizon offset.
- Shape extras are arbitrary unreachable update/condition/tail syntax for the for-break/do-break/continue cases. Their freedom is justified by break/continue short-circuiting, not an assumption that an executed expression is correct. The small concrete producer witnesses are `Loops.Correct.whileBreak_actual` and the other `*_actual` declarations, not universal producer success.

`Solidity/Goals/Loops.lean:loweringKernelTotal` (introduced `e4aebfc31dbf39f73a9ac2da05379b7cbc8544b8`) universally quantifies `[FreshNames]`, then asserts the defining-equation fixpoint, existence of natural-number decreasing measures, and exact helper equations. These are conclusions, not semantic admission premises. `LoweringKernelContractive` assumes recursive functions agree below n to prove equality of one unfolding at n. The kernel contract explicitly preserves refusals and does not claim Solidity behavioral correctness.
