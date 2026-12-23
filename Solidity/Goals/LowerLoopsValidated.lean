import Solidity.Tools.Goal
import Solidity.Correctness.Lowering.Loops.Family

/-! The plan goal `lowerLoopsValidated` (`ab12-validated-lower-loops`): translation
validation for `lowerLoops` in the shape of `Optimizer.Validator`
(`Solidity/Optimizer/Pass.lean`), one module per goal.

## Why it stays `Unstated`

A faithful statement must name its checker. The candidate "∃ V : Validator, V is
sound for `Loops.Endpoint`, its wrapper refuses rejected proposals, and V accepts
the actual producer samples" is met by the classical oracle
`validate i o := decide (Refines i o)` (`Classical.propDecidable`) together with the
existing per-sample `Loops.Coverage.*_actual` theorems: it asks for no checker. No
Prop can demand that `validate` reduce in the kernel, so the statement has to be
about a concrete checker constant. No concrete checker is landed: both measured
checkers fail the size rule (below), so the goal stays unstated.

## The measured checkers (not kept)

Two checkers were built and measured against the acceptance rule of
docs/audits/direction.md: checker plus proofs at least 3x smaller than the
per-scenario proofs they replace. Neither meets it. Sizes are code lines, with
comments and blanks excluded.

**Family reconstruction** (lane commit `b3caf532`,
module `Solidity.Correctness.Lowering.Validate.Check` there). `check k p x names output`
rebuilds `k.lowered p x names` and compares it with `output` by proof-carrying
comparators (`Option (PLift (a = b))`, structural, no fuel) on the fragment the
family emits. Proved: `check = true → Accepts`; `Accepts → check = true` when the
intrinsic extra data (the `forBreak` update, the `doBreak` condition) lies in the
comparators' fragment; a refused output is not accepted; accepted outputs reach
`Endpoint` through `normalFamily_correct`. Axioms `propext`, `Classical.choice`,
`Quot.sound`. Completeness is conditional: `Accepts` compares an arbitrary
update `Prog` and condition `Val`, so unconditional completeness needs an
equality decision for the whole intrinsic syntax, and the comparators cover only
the family fragment.

* Kernel check: the eight actual producer outputs of `Loops.Correct` are
  accepted and three negative controls (another shape's output, a missing
  update, swapped fresh names) refused, all by `rfl`; type checking takes about
  0.76 s in total for the eleven checks.
* Size: 157 lines (comparators 59, checker and soundness 15, completeness 45,
  refusal and endpoint 8, samples and controls 30). It replaces the ten kernel
  acceptance and refusal theorems of `Loops.Correct` (`*_accepts`,
  `whileBreak_refuses_for`, `forBreak_refuses_missing_update`: 35 lines, plus 10
  `#print axioms` lines). The Source typings, `*_source` and `*_actual` stay.
  The checker is 3.5x larger, not 3x smaller.

**Parameter reading** (commit `aecf7296`, in master's history; its
`Validate/` files were removed later).
Proof-carrying comparators (fuel 64) on the intrinsic and the resolved Source
fragment, reading the parameters from the input and output. Kernel check of the
seven normal-family samples 1.41 s. Benchmark corpus
(`Solidity/Examples/Benchmark`): 0 of 45 loops accepted (one meets the lexical
precondition, `SolcVerify/DoWhile` `f3`, but it is `uint` with no jump). Size 266
lines (comparators 130, interface 41, family check 95) against at most 121 lines
of per-sample proofs replaced: 2.2x larger.

**Why no checker of this kind can pass.** `Accepts` is an equation with the
family member, already decided per sample by `rfl` in O(1) lines, so a checker
removes about four lines per sample and adds a fixed cost of comparators and
their completeness proofs. Passing would need at least 3x their size in
replaced proofs, which only the per-shape endpoint proofs (840 lines) offer, and
a syntactic checker reuses those rather than replacing them; replacing them
would take a semantic (simulation) validator.

**Semantic validator (H12026, measured before building).** A v2 goal with a
checker that runs Source and target semantically has to keep
`normalFamily_correct`, a ∀-statement that `Total/Boundary`, `Total/Versions`
and `Total/Support` use, and that `Total/Contract` requires as part of
`Loops.LoopFamilyCorrect`. Its
completeness is therefore proved over free contexts, slots and names. The
kernel cannot evaluate a run there (`TEnv.get b (σ.setLocal j v)` with `j`, `b`
possibly equal), so the checker needs a verified, alias-aware symbolic
executor. What such a checker can replace, in code lines:

* The G19 Source leaves (707 lines) cannot be removed: the
  `Backend/StructuredFlow` compilers use them.
* `Loops/Horizon` (119) cannot be removed: the return family uses it.
* The per-shape endpoint glue (177) stays shape-specific, because each shape
  takes its own G19 leaf.
* That leaves the per-shape target-run lemmas (WhileBreak 41, ForBreak 66,
  WhileContinue 94, DoBreak 34, WhileReset 85, DoContinue 26: 346 lines) and
  the 45 acceptance lines, 391 in all.
* The 3x rule then allows at most 130 lines for the executor, its soundness
  over `Stmt.run`/`TLoop`, its symbolic completeness for the six shapes, and
  the samples and controls (30 lines alone above). The syntactic checker,
  without any semantics, already took 157. Not attempted further; the v2 goal
  is not created.
-/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Correctness.Lowering.Validate.lowerLoopsValidated_proof "ab12-validated-lower-loops"]
def lowerLoopsValidated : Prop := Unstated

end Solidity.Goals
