import Solidity.Evm.Compiler
import Solidity.Backend.Passes.Bytes.FullMachine.Transport

/-!
# Environment words from the original intrinsic entry contract

Prerequisite for `Solidity.Goals.compilerTotal` under H3146/H3153. Extract
existing simulation facts without altering Input or requiring a physical Frame
identity bound. These are intrinsic/source value facts, not byte-entry premises.
The original simpleIn exclusion of selfBalance remains unchanged.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentInput

/-- Every existing compilation branch retains its original core simulation. -/
theorem input_sim {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) :
    Evm.Sim C L b F source machine := by
  cases r <;> first
    | exact input.1
    | exact input.1.core
    | exact input.state.core
    | exact input.1.legacy.core

/-- The represented own balance is bounded by the existing source uint.
This says nothing about unrepresented external ledger entries. -/
theorem own_balance_bound {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ}
    {b L : Nat} {source : Solidity.State C Γ} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine) :
    machine.bal machine.self < Evm.W := by
  have bounds := Scalar.uint_range source.selfBalance
  have funds := sim.funds
  change 0 ≤ source.selfBalance.val ∧ source.selfBalance.val < (Evm.W : Int) at bounds
  omega

/-- Execute the unchanged intrinsic instruction for every environment key.
Reuse simple_sim on its original domain; discharge the separate balance case
from funds, without broadening the existing compiler acceptance check. -/
theorem environment_run {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ}
    {b L : Nat} {source : Solidity.State C Γ} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine) (key : EnvKey) :
    ∃ word, Evm.ReprV .uint (source.envVal key) word ∧
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push word) 0 := by
  by_cases balance : key = .selfBalance
  · subst key
    refine ⟨.val (Evm.wmod (machine.bal machine.self)), ?_, rfl⟩
    apply Evm.ReprV.uint_of
    change source.selfBalance.val = ((machine.bal machine.self % Evm.W : Nat) : Int)
    rw [Nat.mod_eq_of_lt (own_balance_bound sim)]
    exact sim.funds
  · apply Evm.simple_sim sim (Simple.env (C := C) (Γ := Γ) key rfl)
    cases key <;> first | rfl | exact (balance rfl).elim

/-- The actual intrinsic result has exactly the independent scalar encoding. -/
theorem environment_word {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ}
    {b L : Nat} {source : Solidity.State C Γ} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine) (key : EnvKey) :
    ∃ word : Fin Evm.W,
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push (.val word)) 0 ∧
      BitVec.ofNat 256 word.val = Scalar.encodeValue .uint (source.envVal key) := by
  obtain ⟨word, repr, actual⟩ := environment_run sim key
  obtain ⟨value, bound, equal, rfl⟩ := repr.uint_inv
  refine ⟨⟨value, bound⟩, actual, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Scalar.encode_uint_toNat, equal,
    Int.toNat_natCast, Nat.mod_eq_of_lt (show value < 2^256 from bound)]

/-- No extra source or machine premise beyond the unchanged compiler Input. -/
theorem input_word {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (key : EnvKey) :
    ∃ word : Fin Evm.W,
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push (.val word)) 0 ∧
      BitVec.ofNat 256 word.val = Scalar.encodeValue .uint (source.envVal key) :=
  environment_word (input_sim r input) key

#print axioms input_sim
#print axioms own_balance_bound
#print axioms environment_run
#print axioms environment_word
#print axioms input_word

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentInput
