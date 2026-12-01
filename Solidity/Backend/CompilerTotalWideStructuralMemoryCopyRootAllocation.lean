import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyAllocation
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyScalars

/-! Root-copy initialization in the storage-copy selector. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem memoryCopyCopyRebindSyntax_iff (b : Nat) (s : Name) (dst : Idx Γ (.mem (.struct s)))
    (root : Name) (hr : C.rootType root = some (.ref (.struct s)))
    (hm : (Ty.ref (.struct s)).mapFree = true) :
    MemoryCopyStmtSyntax b K (.rebindMem dst (.copy (.loc (.root root hr)) hm)) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.copy (.loc (.root root hr)) hm)) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | rebindMem _ hi =>
      cases hi with | copyStruct _ _ _ hb hf =>
        obtain ⟨loads, el⟩ := (finiteCopyFieldsSyntax_iff b (AliasEnv.toFrag Γ K) root hr _).mp hf
        dsimp only [compileStmt]
        rw [dif_pos hb, dif_pos hf.primitive, el]
        exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | rebindCopyStruct _ _ _ _ _ _ hb hp loads hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .rebindMem dst (.copyStruct root hr hm hb (finiteCopyFieldsSyntax_of_cert hc))

theorem memoryCopyCopyDeclSyntax_iff (b : Nat) (s : Name) (x : Var)
    (root : Name) (hr : C.rootType root = some (.ref (.struct s)))
    (hm : (Ty.ref (.struct s)).mapFree = true) :
    MemoryCopyStmtSyntax (Γ := Γ) b K
      (.declMem (.struct s) x (some (.copy (.loc (.root root hr)) hm)) rfl hm) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.struct s) x (some (.copy (.loc (.root root hr)) hm)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.struct s) :: Γ) L := by
  constructor
  · intro h
    cases h with | declMem _ _ _ _ _ hi =>
      cases hi with | explicit hi =>
        cases hi with | copyStruct _ _ _ hb hf =>
          obtain ⟨loads, el⟩ := (finiteCopyFieldsSyntax_iff b (AliasEnv.toFrag Γ K) root hr _).mp hf
          dsimp only [compileStmt]
          rw [dif_pos hb, dif_pos hf.primitive, el]
          exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | copyStruct _ _ _ _ _ _ hb hp loads hc =>
      change AliasEnv.toFrag (.mem (.struct s) :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declMem _ x _ rfl hm (.explicit (.copyStruct root hr hm hb (finiteCopyFieldsSyntax_of_cert hc)))

end Solidity.Backend.CompilerTotalWide.Structural
