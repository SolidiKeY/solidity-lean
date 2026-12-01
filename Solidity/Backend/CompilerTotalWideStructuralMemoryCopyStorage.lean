import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyScalars
import Solidity.Backend.CompilerTotalWideStructuralConstructionDefaults

/-! Exact memory-to-storage copy recognition, including output alias transitions. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

/-- Array copy invalidates exactly the fragile aliases. -/
theorem memoryCopyArraySyntax_iff (b : Nat) {p : PrimTy}
    (dst : Loc C Γ (.array (.prim p))) (src : MPath C Γ (.array (.prim p))) :
    MemoryCopyStmtSyntax b K (.assignFromMem dst src) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignFromMem dst src) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | arrayCopy hl hp =>
      obtain ⟨ptr, ep⟩ := hp.accepts b
      dsimp only [compileStmt]
      rw [dif_pos hl.accepts, ep]
      exact ⟨_, rfl, (AliasEnv.toFrag_after Γ K true).symm⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | copyArrayToStorage _ _ _ _ hp hl =>
      have ha := AliasEnv.toFrag_after Γ K true
      change AliasEnv.toFrag Γ (K.after true) = (AliasEnv.toFrag Γ K).dropFragile at ha
      change (AliasEnv.toFrag Γ K).dropFragile = AliasEnv.toFrag Γ L at hF
      rw [← ha] at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .arrayCopy (coreLocSyntax_of dst hl) (pointerSyntax_of_cert hp)

/-- Struct copy retains static-layout, primitive-field and word-size guards. -/
theorem memoryCopyStructSyntax_iff (b : Nat) {s : Name}
    (dst : Loc C Γ (.struct s)) (src : MPath C Γ (.struct s)) :
    MemoryCopyStmtSyntax b K (.assignFromMem dst src) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignFromMem dst src) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | structCopy hl hp hf hs hn =>
      obtain ⟨ptr, ep⟩ := hp.accepts b
      dsimp only [compileStmt]
      rw [dif_pos hl.accepts, dif_pos ((primitiveFieldsSyntax_iff _).mp hf),
        dif_pos hs, dif_pos hn, ep]
      exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | copyStructToStorage _ _ _ _ hp hl hf hs hn =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .structCopy (coreLocSyntax_of dst hl) (pointerSyntax_of_cert hp)
        ((primitiveFieldsSyntax_iff _).mpr hf) hs hn

end Solidity.Backend.CompilerTotalWide.Structural
