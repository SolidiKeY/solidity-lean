import Solidity.Backend.CompilerTotalWideReferenceArraySyntax
import Solidity.Backend.CompilerTotalWideCoreOperands
import Solidity.Evm.MemoryRefArrayPaths

/-! Exact reference-pointer recognition, retaining the core index-expression boundary. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv} {b : Nat}

theorem referencePointerSyntax_of_cert {R : RefTy} {q : MPath C Γ (.ref R)}
    {code : List Evm.Instr} (h : RefPtrFrag b (AliasEnv.toFrag Γ K) q code) :
    ReferencePointerSyntax K q := by
  induction h with
  | «local» i hm => exact .local i hm
  | field parent hf code h ih => exact .field hf ih
  | index parent code h i hi ih => exact .index ih (coreValSyntax_of i hi)

theorem ReferencePointerSyntax.accepts {R : RefTy} {q : MPath C Γ (.ref R)}
    (h : ReferencePointerSyntax K q) (b : Nat) :
    ∃ out, compileRefPtr b (AliasEnv.toFrag Γ K) q = some out := by
  induction h with
  | «local» i hm => exact ⟨_, rfl⟩
  | field hf h ih =>
    rename_i s f R parent
    obtain ⟨out, ho⟩ := ih
    change ∃ result : CompiledRefPtr b (AliasEnv.toFrag Γ K) (.loc (.field parent _ hf)), (do
      let parent ← compileRefPtr b (AliasEnv.toFrag Γ K) _
      pure ⟨_, RefPtrFrag.field _ hf parent.code parent.cert⟩) = some result
    rw [ho]
    exact ⟨_, rfl⟩
  | index h hi ih =>
    rename_i R parent i
    obtain ⟨out, ho⟩ := ih
    change ∃ result : CompiledRefPtr b (AliasEnv.toFrag Γ K) (.loc (.index .dyn parent i)), (do
      let parent ← compileRefPtr b (AliasEnv.toFrag Γ K) _
      if hv : Evm.valIn (AliasEnv.toFrag Γ K) _ = true then
        pure ⟨_, RefPtrFrag.index _ parent.code parent.cert _ hv⟩
      else none) = some result
    rw [ho]
    dsimp only [bind, Option.bind]
    rw [dif_pos hi.accepts]
    exact ⟨_, rfl⟩

theorem referencePointerSyntax_iff (b : Nat) {R : RefTy} (q : MPath C Γ (.ref R)) :
    ReferencePointerSyntax K q ↔ ∃ out, compileRefPtr b (AliasEnv.toFrag Γ K) q = some out := by
  constructor
  · exact fun h => h.accepts b
  · rintro ⟨out, _⟩
    exact referencePointerSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
