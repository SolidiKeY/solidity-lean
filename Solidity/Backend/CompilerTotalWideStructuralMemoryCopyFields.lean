import Solidity.Backend.CompilerTotalWideStructuralMemoryShapes
import Solidity.Evm.MemoryStructCopyCode

/-! Exact independent field grammar for storage-to-memory copy loads. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx}

theorem finiteCopyFieldsSyntax_iff (b : Nat) (F : Evm.Frag Γ) {s : Name}
    (root : Name) (hr : C.rootType root = some (.ref (.struct s))) (fs : List (Name × Ty)) :
    FiniteCopyFieldsSyntax C s fs ↔ ∃ out, compileCopyLoads b F root hr fs = some out := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨_, rfl⟩
    | cons f p hf hfit _ ih =>
      obtain ⟨out, ho⟩ := ih
      have hv : Evm.valIn F (copyMember root hr f hf) = true := by
        simp only [copyMember, Evm.valIn, Evm.locIn, Evm.spathIn, Bool.and_true,
          decide_eq_true hfit]
      dsimp only [compileCopyLoads]
      rw [dif_pos hf, dif_pos hv, ho]
      exact ⟨_, rfl⟩
  · rintro ⟨⟨code, cert⟩, -⟩
    induction cert with
    | nil => exact .nil
    | cons f p hf he _ ih =>
      exact .cons f p hf (by simpa only [copyMember, Evm.valIn, Evm.locIn,
        Evm.spathIn, Bool.and_true, decide_eq_true_eq] using he) ih

end Solidity.Backend.CompilerTotalWide.Structural
