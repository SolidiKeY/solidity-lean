import Solidity.Backend.CompilerTotalWideStructuralReferenceArraySyntax
import Solidity.Backend.CompilerTotalWideStructuralCoreOperands
import Solidity.Evm.MemoryRefArrayCompile

/-! Independent reference-pointer recognition, including fallible dynamic indexing.
Advances `compiler_structural_total_wide` without an execution-success premise. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

theorem ReferencePointerSyntax.accepts (b : Nat) {R : RefTy} {q : MPath C Γ (.ref R)}
    (h : ReferencePointerSyntax K q) :
    ∃ out, compileRefPtr b (AliasEnv.toFrag Γ K) q = some out := by
  induction h with
  | «local» i hm => exact ⟨_, rfl⟩
  | field hf hp ih =>
    obtain ⟨out, ho⟩ := ih
    change ∃ result, Option.bind (compileRefPtr b (AliasEnv.toFrag Γ K) _) _ = some result
    rw [ho]
    exact ⟨_, rfl⟩
  | index hp hi ih =>
    obtain ⟨out, ho⟩ := ih
    change ∃ result, Option.bind (compileRefPtr b (AliasEnv.toFrag Γ K) _) _ = some result
    rw [ho]
    simp only [Option.bind_some, hi.accepts, dif_pos]
    exact ⟨_, rfl⟩

theorem referencePointerSyntax_of_cert {b : Nat} {R : RefTy} {q : MPath C Γ (.ref R)}
    {code : List Evm.Instr} (h : RefPtrFrag b (AliasEnv.toFrag Γ K) q code) :
    ReferencePointerSyntax K q := by
  induction h with
  | «local» i hm => exact .local i hm
  | field q hf code hp ih => exact .field hf ih
  | index q code hp i hi ih => exact .index ih (coreValSyntax_of i hi)

theorem referencePointerSyntax_iff (b : Nat) {R : RefTy} (q : MPath C Γ (.ref R)) :
    ReferencePointerSyntax K q ↔ ∃ out, compileRefPtr b (AliasEnv.toFrag Γ K) q = some out :=
  ⟨fun h => h.accepts b, fun ⟨out, _⟩ => referencePointerSyntax_of_cert out.cert⟩

end Solidity.Backend.CompilerTotalWide.Structural
