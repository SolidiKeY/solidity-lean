import Solidity.Backend.CompilerTotalWideMemoryShapes
import Solidity.Evm.MemoryStructCopyCode

/-! Exact checked-copy-field recognition, retaining every ordered lookup and offset. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {s : Name}

theorem copyMemberIn_iff (F : Frag Γ) (root : Name)
    (hr : C.rootType root = some (.ref (.struct s))) (f : Name) {p : PrimTy}
    (hf : C.fieldType s f = some (.prim p)) :
    valIn F (copyMember root hr f hf) = true ↔ offset s f < W := by
  simp only [copyMember, valIn, locIn, spathIn, Bool.and_true, decide_eq_true_eq]

theorem FiniteCopyFieldsSyntax.primitive {fs : List (Name × Ty)}
    (h : FiniteCopyFieldsSyntax C s fs) : primitiveMembers fs = true := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => exact ih

theorem copyFieldsSyntax_of_cert {b : Nat} {F : Frag Γ} {root : Name}
    {hr : C.rootType root = some (.ref (.struct s))} {fs : List (Name × Ty)} {code : List Instr}
    (h : CopyLoads b F root hr fs code) : FiniteCopyFieldsSyntax C s fs := by
  induction h with
  | nil => exact .nil
  | cons f p hf he rest ih => exact .cons f p hf ((copyMemberIn_iff F root hr f hf).mp he) ih

theorem FiniteCopyFieldsSyntax.accepts {fs : List (Name × Ty)}
    (h : FiniteCopyFieldsSyntax C s fs) (b : Nat) (F : Frag Γ) (root : Name)
    (hr : C.rootType root = some (.ref (.struct s))) :
    ∃ out, compileCopyLoads b F root hr fs = some out := by
  induction h with
  | nil => exact ⟨_, rfl⟩
  | cons f p hf ho rest ih =>
    obtain ⟨out, hout⟩ := ih
    have he := (copyMemberIn_iff F root hr f hf).mpr ho
    simp only [compileCopyLoads, dif_pos hf, dif_pos he, hout]
    exact ⟨_, rfl⟩

theorem finiteCopyFieldsSyntax_iff (fs : List (Name × Ty)) (b : Nat) (F : Frag Γ)
    (root : Name) (hr : C.rootType root = some (.ref (.struct s))) :
    FiniteCopyFieldsSyntax C s fs ↔ ∃ out, compileCopyLoads b F root hr fs = some out := by
  constructor
  · exact fun h => h.accepts b F root hr
  · rintro ⟨out, _⟩
    exact copyFieldsSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
