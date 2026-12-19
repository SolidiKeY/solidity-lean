import Solidity.Correctness.Lowering.Validate.Proof

/-- info: proved Solidity.Goals.lowerLoopsValidated ← Solidity.Correctness.Lowering.Validate.lowerLoopsValidated_proof plan ab12-validated-lower-loops -/
#guard_msgs in
#roadmap_goal Solidity.Goals.lowerLoopsValidated

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.Correctness.Lowering.Validate.lowerLoopsValidated_proof
  unless dependencies.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {dependencies}"

namespace Solidity.Correctness.Lowering.Validate.Checks

open Solidity.Lowering.V07 Loops Checker

/-- An input with a chosen output. -/
abbrev pairWith (E : Source.Env) (s : Samples.Sample E) (o : Blk IntrinsicProbe.C IntrinsicProbe.Γ) :
    Samples.Sample E := (s.1, o)

/-- Negative controls: a swapped or corrupted output is rejected. The `while`
input with the `for` output (initializer first), the guarded-update `for`
output without its update source, the `do`/`break` input with the `while`
output, and the `while` output with source and destination swapped. -/
example (E : Source.Env) : loops.validate (Samples.sample E (SourceAssociation.resolved E)
    Capture.forBreak).1 Capture.forBreak = false := rfl
example (E : Source.Env) : loops.validate (Samples.sample E (Coverage.doBreakTyping E).toR
    IntrinsicProbe.actual.program).1 IntrinsicProbe.actual.program = false := rfl
example (E : Source.Env) : loops.validate (Samples.sample E (Coverage.whileResetTyping E).toR
    Capture.whileContinue).1 Capture.whileContinue = false := rfl
/-- The `while`/`break` input with its source and destination exchanged. -/
example (E : Source.Env) : loops.validate (Samples.sample E
    (.whileLoop (.assign (.local (.there .here)) (.conv (.local .here) (.inl rfl))) .brk)
      IntrinsicProbe.actual.program).1 IntrinsicProbe.actual.program = false := rfl

/-- The wrapper refuses the rejected proposal: a producer emitting the `for`
output for the `while` input yields nothing. -/
example (E : Source.Env) :
    validated loops (fun _ => some Capture.forBreak)
      (Samples.sample E (SourceAssociation.resolved E) Capture.forBreak).1 = none := rfl

/-- … and keeps the accepted one. -/
example (E : Source.Env) :
    validated loops (fun _ => some IntrinsicProbe.actual.program)
      (Samples.sample E (SourceAssociation.resolved E) IntrinsicProbe.actual.program).1 =
      some IntrinsicProbe.actual.program := rfl

end Solidity.Correctness.Lowering.Validate.Checks
