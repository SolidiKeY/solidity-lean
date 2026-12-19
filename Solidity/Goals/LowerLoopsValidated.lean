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
about a concrete checker constant, and the user chose not to land one (below).

## The measured checker (not kept)

Built on the lane branch at `aecf7296` (`Solidity/Correctness/Lowering/Validate/`):
proof-carrying comparators (`Option (PLift (a = b))`, fuel 64) on the intrinsic
fragment (`Prog`/`Stmt`/`Val`/`Simple`) and the resolved Source fragment
(`RStmt`/`RItems`/`RExpr`); untrusted parameter reading; soundness only through
`normalFamily_correct`; axioms `propext`, `Classical.choice`, `Quot.sound`.
Measurements at that commit:

* Kernel check: the seven actual normal-family producer samples
  (`Loops.Capture`, `Checker.IntrinsicProbe`) are accepted by `rfl`; type checking
  takes 1.41 s in total (about 0.2 s per sample). Swapped or corrupted outputs and
  exchanged source/destination are rejected, and the wrapper refuses them.
* Benchmark corpus (`Solidity/Examples/Benchmark`): 45 loops (29 `while`, 12 `for`,
  4 `do`). One meets the lexical precondition of the family (a pure `x = y` first
  test or statement, `SolcVerify/DoWhile` `f3`), but it is `uint` with no jump.
  Accepted: 0 of 45.
* Size (code lines, comments and blanks excluded): checker plus proofs 266
  (comparators 130, interface 41, family check 95). The per-scenario proofs they
  replace in `Loops/Correct.lean` (`*_accepts`, `*_source`, `*_actual`, names, pair,
  update program; Source typings kept as inputs, negative controls kept) come to at
  most 121. The checker is 2.2x larger, not 3x smaller (docs/audits/direction.md),
  so it is not kept; the per-shape endpoint proofs (840 lines) are reused, not
  replaced.
-/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Correctness.Lowering.Validate.lowerLoopsValidated_proof "ab12-validated-lower-loops"]
def lowerLoopsValidated : Prop := Unstated

end Solidity.Goals
