import Solidity.Correctness.Lowering.Validate.Basic
import Solidity.Correctness.Lowering.Loops.Correct

/-!
# The actual producer samples of the loop family

The seven normal-family samples of `Loops.Correct`: the resolved Source
statement from the actual Source typing, and the quoted output of the actual
`lowerLoops` and intrinsic elaboration (`Checker.IntrinsicProbe`,
`Loops.Capture`). `Samples.Accepted V E` says a validator accepts all seven.
-/
namespace Solidity.Correctness.Lowering.Validate.Samples

open Solidity.Lowering.V07 Loops Loops.Coverage Checker

/-- A sample: input and actual producer output over the probe contexts. -/
abbrev Sample (E : Source.Env) :=
  Input E [] false false false [.bool, .bool] IntrinsicProbe.C IntrinsicProbe.Γ ×
    Blk IntrinsicProbe.C IntrinsicProbe.Γ

def sample (E : Source.Env) (s : Source.RStmt E [] false .body [.bool, .bool] [.bool, .bool])
    (o : Blk IntrinsicProbe.C IntrinsicProbe.Γ) : Sample E :=
  (⟨WhileBreak.mapping, s⟩, o)

/-- `while (i = a) break;`, `for (i = a; ; ) break;`, `for (i = a; ; a = false) break;`,
`while (i = a) { a = false; continue; }`, `do { i = a; break; } while (c);`,
`while (i = a) a = false;`, `do { i = a; continue; } while (false);`. -/
def all (E : Source.Env) : List (Sample E) :=
  [sample E (SourceAssociation.resolved E) IntrinsicProbe.actual.program,
   sample E (forBreakTyping E).toR Capture.forBreak,
   sample E (forBreakUpdateTyping E).toR Capture.forBreakUpdate,
   sample E (whileContinueTyping E).toR Capture.whileContinue,
   sample E (doBreakTyping E).toR Capture.doBreak,
   sample E (whileResetTyping E).toR Capture.whileReset,
   sample E (doContinueTyping E).toR Capture.doContinue]

/-- The validator accepts every sample. -/
def Accepted (V : Validator) (E : Source.Env) : Prop :=
  ∀ s ∈ all E, V.validate s.1 s.2 = true

end Solidity.Correctness.Lowering.Validate.Samples
