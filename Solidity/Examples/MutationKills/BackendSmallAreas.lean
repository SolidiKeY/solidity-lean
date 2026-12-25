import Solidity.Backend.TryCall.PanicEmitter
import Solidity.Backend.FunctionValues.Representation
import Solidity.Backend.Payments.Versioned
import Solidity.Backend.LabelExec.Fragment

/-!
# Mutation kills: compiled `try`, function values, payments and labels

Each theorem is about a definition of `Backend/TryCall/`, `Backend/FunctionValues/`,
`Backend/Payments/` or `Backend/LabelExec/` that one small change of the definition breaks,
where the modules using the definition still checked: as they are, or, where the docstring
says "repaired", after a repair of their proofs.  The docstrings name the change.
-/

namespace Solidity.MutationKillsBackendSmallAreas
open Solidity.Backend

/-! ## `Backend/TryCall/` -/

/-- The checked `revert`, the lowered branch and the panic site each need one workspace cell,
the caller's one local.
Mutants: `checkedRevert`, `checkedLowered` or `checked` asks for one cell more. -/
theorem workspace {C : Contract} (b : Nat) (F : Evm.Frag TryCall.PanicEmitter.Γ) :
    (TryCall.PanicEmitter.checkedRevert (C := C) b F).checked.need = 1 ∧
      (TryCall.PanicEmitter.checkedLowered (C := C) b F).checked.need = 1 ∧
      (TryCall.PanicEmitter.checked (C := C) b F).checked.need = 1 := ⟨rfl, rfl, rfl⟩

/-- The plan reserves one arena word per caller local and one more.
Mutant, repaired: `plan` reserves two more. -/
theorem arena_words {C : Contract} (b lo pointer : Nat) (F : Evm.Frag TryCall.PanicEmitter.Γ)
    (caller : State C TryCall.PanicEmitter.Γ) :
    (TryCall.PanicEmitter.plan b lo pointer F).arenaWords caller =
      TryCall.PanicEmitter.Γ.length + 1 := rfl

/-- The `Error` clause of a site may be any program, whatever scope it ends in.
Mutant: `Site` makes it end in the scope of the success clause. -/
theorem error_clause_scope {C : Contract} {Γ Δ : Ctx} (site : TryCall.Site C Γ)
    (clause : Prog C Γ Δ) :
    ({ site with errorEnd := Δ, error := clause } : TryCall.Site C Γ).error = clause := rfl

/-- The statement of a site that is not a self call is not a self call.
Mutant: `Site.statement` makes every call a self call. -/
theorem external_call {C : Contract} {Γ : Ctx} (site : TryCall.Site C Γ)
    (external : site.self = false) :
    site.statement = .tryCall site.call site.returnBinders site.ok site.error site.code
      site.panic site.other site.arguments site.callee false := by
  rw [TryCall.Site.statement, external]

/-! ## `Backend/FunctionValues/` -/

section
open Solidity.Source Solidity.Yul.Views
variable {D : Layout} {ps rs : List STy} {m : Option Source.Mutability}

/-- The packed field a scalar codec is for. -/
def fieldOf {τ : STy} {f : Field} (_ : ScalarCodec D τ f) : Field := f

/-- The word of a function value holds the codec's number in the codec's own field.
Mutant: `codec` is for the field at byte 8. -/
theorem word_field (value : Source.Val D (.fn true ps rs m)) :
    (fieldOf (FunctionValues.codec D ps rs m)).find (FunctionValues.encode value).val =
      ((FunctionValues.codec D ps rs m).encode value).val := by
  change ((FunctionValues.codec D ps rs m).encode value).val / 1 % 256 ^ 24 = _
  rw [Nat.div_one]
  exact Nat.mod_eq_of_lt ((FunctionValues.codec D ps rs m).encode value).isLt

/-- A word with a bit set above the low 192 represents no function value.
Mutant, repaired: `Represents` ignores those bits. -/
theorem high_bits_unrepresented (source : Source.Val D (.fn true ps rs m)) (word : Fin Evm.W)
    (high : 2 ^ 192 ≤ word.val) : ¬ FunctionValues.Represents source word := by
  rintro ⟨value, -, equal⟩
  have bound : value.number < 2 ^ 192 :=
    ((FunctionValues.codec D ps rs m).encode value.source).isLt
  omega

end

/-! ## `Backend/Payments/` -/

/-- Under V2 agreement the machine does not revert where the typed run succeeds.
Mutant, repaired: `AgreesV2` is the frozen agreement, which allows that at a payment. -/
theorem success_not_revert {C : Contract} {b L frame : Nat} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Prog C Γ Δ} {result : Evm.Compiler.Compilation b F P} {base : Nat → Fin Evm.W}
    {σ : State C Γ} {m : Evm.Machine} (h : result.AgreesV2 L frame base σ m)
    {o : Solidity.Out C σ.H Δ} (ok : P.run σ = .ok o) :
    Evm.run result.code m ≠ .revert := by
  intro reverted
  rcases h with ⟨_, _, -, run, -⟩ | ⟨failed | ⟨-, failed⟩, -⟩ | ⟨failed, -⟩
  · rw [reverted] at run; cases run
  all_goals rw [ok] at failed; cases failed

/-! ## `Backend/LabelExec/` -/

/-- A structured block has the shape from its input height to its output height.
Mutant: `Structured` swaps the two heights.  No other module uses `Structured`. -/
theorem structured_shape {input output : Nat} (s : LabelExec.Structured input output) :
    LabelExec.BlockShape s.1 input output := s.2

end Solidity.MutationKillsBackendSmallAreas

/-- info: 'Solidity.MutationKillsBackendSmallAreas.workspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.workspace
/-- info: 'Solidity.MutationKillsBackendSmallAreas.arena_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.arena_words
/-- info: 'Solidity.MutationKillsBackendSmallAreas.error_clause_scope' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.error_clause_scope
/-- info: 'Solidity.MutationKillsBackendSmallAreas.external_call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.external_call
/-- info: 'Solidity.MutationKillsBackendSmallAreas.word_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.word_field
/-- info: 'Solidity.MutationKillsBackendSmallAreas.high_bits_unrepresented' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.high_bits_unrepresented
/-- info: 'Solidity.MutationKillsBackendSmallAreas.success_not_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.success_not_revert
/-- info: 'Solidity.MutationKillsBackendSmallAreas.structured_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendSmallAreas.structured_shape
