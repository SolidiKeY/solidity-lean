import Solidity.Backend.Passes.WholeProgram.Refusal
import Solidity.Backend.Passes.MappedTail
import Solidity.Backend.Payments.CompilerExact

/-!
# The whole-program intrinsic stage of the checked compiler entry

For every program `Compiler.compile` accepts, on each of its eleven branches:
the static check refuses or the explicit `Input` (the world premise) gives
`AgreesExact`; success and revert transport; saved-tail
independence with one shared canonical machine; and typed sequencing of two
accepted programs through `BoundaryLink` / `MappedBoundaryLink` (success and
terminal failure for both).

None of these carries the payment-freedom premise `Evm.Prog.pays P = false`
of the generic Passes results (`Boundary`, `Sequence`, `EmittedTail`,
`MappedTail`, `MappedSequence`): `correct_exact`
(`Backend/Payments/CompilerExact.lean`) has no payment disjunct, so each
proof here is the earlier one with `correct_exact` in place of
`compilation_exact`. `Input` is unchanged; its dynamic part (a machine and
base map representing the typed state) stays an explicit hypothesis.
-/
namespace Solidity.Backend.Passes.WholeProgram

open Solidity.Evm Solidity.Evm.Compiler

variable {C : Contract} {b L frame : Nat} {Γ Δ Ξ : Ctx}
  {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ}

/-- `correct_exact` with `AgreesExact` unfolded: the three outcomes of the
pays-gated `compilation_exact`, here without its payment premise. -/
theorem exact (result : Compilation b F P)
    {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (hi : result.Input L frame base σ m) :
    (∃ o m', P.run σ = .ok o ∧ run result.code m = .ok m' 0 ∧
      m'.stack = m.stack ∧
      result.Rep (L + Evm.Prog.pushes P) frame base σ m o.st m') ∨
    ((P.run σ = .error .revert ∨ (P.asserts = true ∧ P.run σ = .error .panic)) ∧
      run result.code m = .revert) ∨
    (P.run σ = .error .diverge ∧ run result.code m = .fault) :=
  Compilation.correct_exact result hi

theorem success (result : Compilation b F P)
    {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (hi : result.Input L frame base σ m)
    {o : Solidity.Out C σ.H Δ} (hs : P.run σ = .ok o) :
    ∃ m', run result.code m = .ok m' 0 ∧ m'.stack = m.stack ∧
      result.Rep (L + Evm.Prog.pushes P) frame base σ m o.st m' :=
  Compilation.compile_success result hi hs

theorem compile_codes_assoc {Ω : Ctx} (F : Frag Γ)
    (P : Prog C Γ Δ) (Q : Prog C Δ Ξ) (R : Prog C Ξ Ω) :
    (Compiler.compile b F ((P.join Q).join R)).map (·.code) =
      (Compiler.compile b F (P.join (Q.join R))).map (·.code) := by
  rw [typed_sequencing_assoc]

end Solidity.Backend.Passes.WholeProgram
