import Solidity.Backend.CompilerTotalWideStructuralObjectSyntax
import Solidity.Backend.CompilerTotalWideStructuralCoreOperands
import Solidity.Evm.MemoryObjectValues

/-! Independent object-pointer recognition over dynamic and fixed indexing.
Advances `compiler_structural_total_wide` without an execution-success premise. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.Objects
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

theorem ObjectPointerSyntax.accepts (b : Nat) {R : RefTy} {q : MPath C Γ (.ref R)}
    (h : ObjectPointerSyntax K q) :
    ∃ out, compilePtr b (AliasEnv.toFrag Γ K) q = some out := by
  induction h with
  | «local» i hm => exact ⟨_, rfl⟩
  | field hf hp ih =>
    obtain ⟨out, ho⟩ := ih
    change ∃ result, Option.bind (compilePtr b (AliasEnv.toFrag Γ K) _) _ = some result
    rw [ho]
    exact ⟨_, rfl⟩
  | index a hp hi ih =>
    obtain ⟨out, ho⟩ := ih
    change ∃ result, Option.bind (compilePtr b (AliasEnv.toFrag Γ K) _) _ = some result
    rw [ho]
    simp only [Option.bind_some, hi.accepts, dif_pos]
    exact ⟨_, rfl⟩

theorem objectPointerSyntax_of_cert {b : Nat} {R : RefTy} {q : MPath C Γ (.ref R)}
    {code : List Evm.Instr} (h : PtrFrag b (AliasEnv.toFrag Γ K) q code) :
    ObjectPointerSyntax K q := by
  induction h with
  | «local» i hm => exact .local i hm
  | field q hf code hp ih => exact .field hf ih
  | index a q code hp i hi ih => exact .index a ih (coreValSyntax_of i hi)

theorem objectPointerSyntax_iff (b : Nat) {R : RefTy} (q : MPath C Γ (.ref R)) :
    ObjectPointerSyntax K q ↔ ∃ out, compilePtr b (AliasEnv.toFrag Γ K) q = some out :=
  ⟨fun h => h.accepts b, fun ⟨out, _⟩ => objectPointerSyntax_of_cert out.cert⟩

end Solidity.Backend.CompilerTotalWide.Structural
