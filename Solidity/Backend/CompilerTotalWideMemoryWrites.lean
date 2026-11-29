import Solidity.Backend.CompilerTotalWideMemoryValues
import Solidity.Backend.CompilerTotalWideMemoryShapes

/-! Exact finite-memory store recognition and preserved alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {b : Nat} {K : AliasEnv} {T : Ty}

theorem FiniteMemoryWriteSyntax.accepts {l : MLoc C Γ T} {v : MSrc C Γ T}
    (h : FiniteMemoryWriteSyntax K l v) :
    ∃ out, compileStmt b (AliasEnv.toFrag Γ K) (.assignMem l v) = some out := by
  cases h with
  | array hp hi hv =>
    rename_i p q i v
    obtain ⟨ptr, ep⟩ := hp.accepts b
    obtain ⟨ix, ei⟩ := hi.accepts b
    obtain ⟨val, ev⟩ := hv.accepts b
    cases q <;> dsimp only [compileStmt]
    · rw [ei, ev]; exact ⟨_, rfl⟩
    · rw [ep, ei, ev]; exact ⟨_, rfl⟩
  | field f hf hp hv =>
    rename_i s p q v
    obtain ⟨ptr, ep⟩ := hp.accepts b
    obtain ⟨val, ev⟩ := hv.accepts b
    cases q <;> dsimp only [compileStmt]
    · rw [ev]; exact ⟨_, rfl⟩
    · rw [ep, ev]; exact ⟨_, rfl⟩
  | reference f hf hp hv =>
    obtain ⟨ptr, ep⟩ := hp.accepts b
    obtain ⟨val, ev⟩ := hv.accepts b
    dsimp only [compileStmt]
    rw [ep, ev]
    exact ⟨_, rfl⟩

theorem memoryWriteSyntax_of_cert {l : MLoc C Γ T} {v : MSrc C Γ T}
    {G : Evm.Frag Γ} {code : List Evm.Instr}
    (h : StmtFrag b (AliasEnv.toFrag Γ K) G (.assignMem l v) code) :
    FiniteMemoryWriteSyntax K l v := by
  cases h with
  | write F dst hm i v index value hi hv =>
    exact .array (.local dst hm) (memoryValSyntax_of_cert hi) (memoryValSyntax_of_cert hv)
  | writeField F dst hm hf v value hv =>
    exact .field _ hf (.local dst hm) (memoryValSyntax_of_cert hv)
  | writePathArray F src pointer hp i v index value hi hv =>
    exact .array (pointerSyntax_of_cert hp) (memoryValSyntax_of_cert hi) (memoryValSyntax_of_cert hv)
  | writePathField F src pointer hp hf v value hv =>
    exact .field _ hf (pointerSyntax_of_cert hp) (memoryValSyntax_of_cert hv)
  | writeReference F dst src hf pointer value hp hv =>
    exact .reference _ hf (pointerSyntax_of_cert hp) (pointerSyntax_of_cert hv)

theorem memoryWrite_frag {l : MLoc C Γ T} {v : MSrc C Γ T} {F : Evm.Frag Γ}
    (out : CompiledStmt b F (.assignMem l v)) : out.frag = F := by
  cases out with | mk G code cert => cases cert <;> rfl

theorem finiteMemoryWriteSyntax_iff (l : MLoc C Γ T) (v : MSrc C Γ T) :
    FiniteMemoryWriteSyntax K l v ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignMem l v) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  constructor
  · intro h
    obtain ⟨out, ho⟩ := h.accepts (b := b)
    exact ⟨out, ho, memoryWrite_frag out⟩
  · rintro ⟨out, _, _⟩
    exact memoryWriteSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
