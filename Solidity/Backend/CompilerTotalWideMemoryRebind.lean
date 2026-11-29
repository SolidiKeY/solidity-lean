import Solidity.Backend.CompilerTotalWideMemoryCopyFields
import Solidity.Backend.CompilerTotalWideLeaves
import Solidity.Evm.MemoryCompile

/-! Exact finite-memory rebinding recognition with unchanged alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {b : Nat} {R : RefTy}

theorem FiniteMemoryRhsSyntax.accepts {r : MRhs C Γ R}
    (h : FiniteMemoryRhsSyntax b r) (F : Evm.Frag Γ) (dst : Idx Γ (.mem R)) :
    ∃ out, compileStmt b F (.rebindMem dst r) = some out := by
  cases h with
  | alias hp =>
    rename_i src
    obtain ⟨ptr, he⟩ := hp.accepts b
    cases R
    case array E =>
      cases E <;> cases src <;> dsimp only [compileStmt]
      all_goals first | exact ⟨_, rfl⟩ | rw [he]; exact ⟨_, rfl⟩
    all_goals cases src <;> dsimp only [compileStmt]
    all_goals first | exact ⟨_, rfl⟩ | rw [he]; exact ⟨_, rfl⟩
  | newArray p hn hb hi =>
    have he := simpleSyntax_iff _ |>.mp hi
    dsimp only [compileStmt]
    rw [dif_pos hb, dif_pos he]
    exact ⟨_, rfl⟩
  | copyStruct root hr hm hb hs =>
    obtain ⟨loads, he⟩ := hs.accepts b F root hr
    have hp := hs.primitive
    dsimp only [compileStmt]
    rw [dif_pos hb, dif_pos hp, he]
    exact ⟨_, rfl⟩

theorem memoryRebindSyntax_of_cert {r : MRhs C Γ R} {F G : Evm.Frag Γ}
    {dst : Idx Γ (.mem R)} {code : List Evm.Instr}
    (h : StmtFrag b F G (.rebindMem dst r) code) : FiniteMemoryRhsSyntax b r := by
  cases h with
  | rebind F dst src hm => exact .alias (.local src hm)
  | rebindPath F dst src code hp => exact .alias (pointerSyntax_of_cert hp)
  | reallocate F p dst n hb hn => exact .newArray p _ hb ((simpleSyntax_iff n).mpr hn)
  | rebindCopyStruct F s dst root hr hm hb hp loads plan =>
    exact .copyStruct root hr hm hb (copyFieldsSyntax_of_cert plan)

theorem memoryRebind_frag {r : MRhs C Γ R} {F : Evm.Frag Γ}
    {dst : Idx Γ (.mem R)} (out : CompiledStmt b F (.rebindMem dst r)) : out.frag = F := by
  cases out with | mk G code cert => cases cert <;> rfl

theorem finiteMemoryRebindSyntax_iff (r : MRhs C Γ R) (F : Evm.Frag Γ)
    (dst : Idx Γ (.mem R)) : FiniteMemoryRhsSyntax b r ↔ ∃ out,
    compileStmt b F (.rebindMem dst r) = some out ∧ out.frag = F := by
  constructor
  · intro h
    obtain ⟨out, ho⟩ := h.accepts F dst
    exact ⟨out, ho, memoryRebind_frag out⟩
  · rintro ⟨out, _, _⟩
    exact memoryRebindSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
