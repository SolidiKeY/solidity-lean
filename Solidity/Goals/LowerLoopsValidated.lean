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

The acceptance rule of docs/audits/direction.md asks for a checker that, with its proofs,
is at least 3x smaller than the per-scenario proofs it replaces. Two were built and
measured, in code lines without comments and blanks; neither meets the rule.

* **Family reconstruction** (lane commit `b3caf532`) rebuilds `k.lowered p x names` and
  compares it with the output: 157 lines, to replace 45. Its `rfl` checks accept the eight
  producer outputs of `Loops.Correct` and refuse three negative controls. Its completeness
  covers only the fragment that the family emits.
* **Parameter reading** (commit `aecf7296`, in master's history) reads the parameters from
  input and output: 266 lines, to replace at most 121. It accepted 0 of the 45 loops of
  `Solidity/Examples/Benchmark`.

A syntactic checker removes about four lines per sample, since `Accepts` is already decided
per sample by `rfl`, and it reuses the per-shape endpoint proofs instead of replacing them.

A semantic validator was estimated and not built (H12026). It needs a verified, alias-aware
symbolic executor, since the kernel cannot evaluate a run over free contexts, slots and names.
It could replace 391 lines at most, so the rule allows it 130; the v2 goal is not created.
-/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Correctness.Lowering.Validate.lowerLoopsValidated_proof "ab12-validated-lower-loops"]
def lowerLoopsValidated : Prop := Unstated

end Solidity.Goals
