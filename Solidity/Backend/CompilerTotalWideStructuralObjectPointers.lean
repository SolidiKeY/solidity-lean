import Solidity.Backend.CompilerTotalWideObjectSyntax
import Solidity.Backend.CompilerTotalWideCoreOperands
import Solidity.Evm.MemoryObjectPaths

/-! Exact object-pointer recognition over both array layouts, retaining the core index-expression boundary. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.Objects
variable {C : Contract} {Γ : Ctx} {K : AliasEnv} {b : Nat}

theorem objectPointerSyntax_of_cert {R : RefTy} {q : MPath C Γ (.ref R)}
    {code : List Evm.Instr} (h : PtrFrag b (AliasEnv.toFrag Γ K) q code) :
    ObjectPointerSyntax K q := by
  induction h with
  | «local» i hm => exact .local i hm
  | field parent hf code h ih => exact .field hf ih
  | index a parent code h i hi ih => exact .index a ih (coreValSyntax_of i hi)

theorem ObjectPointerSyntax.accepts {R : RefTy} {q : MPath C Γ (.ref R)}
    (h : ObjectPointerSyntax K q) (b : Nat) :
    ∃ out, compilePtr b (AliasEnv.toFrag Γ K) q = some out := by
  induction h with
  | «local» i hm => exact ⟨_, rfl⟩
  | field hf h ih =>
    rename_i s f R parent
    obtain ⟨out, ho⟩ := ih
    change ∃ result : CompiledPtr b (AliasEnv.toFrag Γ K) (.loc (.field parent _ hf)), (do
      let parent ← compilePtr b (AliasEnv.toFrag Γ K) _
      pure ⟨_, PtrFrag.field _ hf parent.code parent.cert⟩) = some result
    rw [ho]
    exact ⟨_, rfl⟩
  | index a h hi ih =>
    rename_i A R parent i
    obtain ⟨out, ho⟩ := ih
    change ∃ result : CompiledPtr b (AliasEnv.toFrag Γ K) (.loc (.index a parent i)), (do
      let parent ← compilePtr b (AliasEnv.toFrag Γ K) _
      if hv : Evm.valIn (AliasEnv.toFrag Γ K) _ = true then
        pure ⟨_, PtrFrag.index a _ parent.code parent.cert _ hv⟩
      else none) = some result
    rw [ho]
    dsimp only [bind, Option.bind]
    rw [dif_pos hi.accepts]
    exact ⟨_, rfl⟩

theorem objectPointerSyntax_iff (b : Nat) {R : RefTy} (q : MPath C Γ (.ref R)) :
    ObjectPointerSyntax K q ↔ ∃ out, compilePtr b (AliasEnv.toFrag Γ K) q = some out := by
  constructor
  · exact fun h => h.accepts b
  · rintro ⟨out, _⟩
    exact objectPointerSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
