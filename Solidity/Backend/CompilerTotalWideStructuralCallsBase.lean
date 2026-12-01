import Solidity.Backend.CompilerTotalWideStructuralCallsSelectors
import Solidity.Backend.CompilerTotalWideStructuralCallsHeight
import Solidity.Backend.CompilerTotalWideStructuralMemoryConverse

/-! Independent recognition at depth zero, retaining the exact alias output. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b : Nat} {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}

theorem calls_zero_iff : MemoryCallsAtDepthSyntax b 0 K P L ↔
    ∃ out, callsAtHeight b 0 (AliasEnv.toFrag Γ K) P = some out ∧
      out.frag = AliasEnv.toFrag Δ L := by
  constructor
  · intro hs
    cases hs with | zero hp =>
      obtain ⟨out, ho, hf⟩ := hp.accepts
      exact ⟨Calls.plain out, by rw [callsAtHeight_zero, ho]; rfl, hf⟩
  · rintro ⟨out, ho, hf⟩
    rw [callsAtHeight_zero] at ho
    obtain ⟨child, hc, he⟩ := Option.map_eq_some_iff.mp ho
    cases he
    have hs := finiteMemoryProgSyntax_of P K child hc
    change child.frag = AliasEnv.toFrag Δ L at hf
    rw [hf, AliasEnv.ofFrag_toFrag] at hs
    exact .zero hs

/-- The zero-height public selector has exactly the independent zero-depth grammar.
The outer compiler push guard remains a separate obligation. -/
theorem calls_compile_zero_iff (hh : sourceCallHeight P = 0) :
    MemoryCallsAtDepthSyntax b 0 K P L ↔
      ∃ out, Calls.compile b (AliasEnv.toFrag Γ K) P = some out ∧
        out.frag = AliasEnv.toFrag Δ L := by
  rw [calls_compile_eq, hh]
  exact calls_zero_iff

theorem calls_zero_pushes_zero {F : Frag Γ} {out : Calls.Program b F P}
    (ho : callsAtHeight b 0 F P = some out) : Evm.Prog.pushes P = 0 := by
  rw [callsAtHeight_zero] at ho
  obtain ⟨child, _, _⟩ := Option.map_eq_some_iff.mp ho
  exact child.cert.pushes_zero

end Solidity.Backend.CompilerTotalWide.Structural
