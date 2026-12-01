import Solidity.Backend.CompilerTotalWideStructuralMemoryScalars
import Solidity.Backend.CompilerTotalWideStructuralMemoryDefaults

/-! Default declarations allocate exactly the independently described finite shapes. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem finiteMemoryDefaultDeclSyntax_iff (b : Nat) (R : RefTy) (x : Var)
    (hd : (Ty.ref R).defaultOkS = true) (hm : (Ty.ref R).mapFree = true) :
    FiniteMemoryStmtSyntax (C := C) (Γ := Γ) b K (.declMem R x none hd hm) L ↔ ∃ out,
      compileStmt (C := C) b (AliasEnv.toFrag Γ K) (.declMem R x none hd hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem R :: Γ) L := by
  constructor
  · intro h
    cases h with | declMem _ _ _ _ _ hi =>
      cases hi with
      | array p hb =>
        dsimp only [compileStmt]; rw [dif_pos hb]
        exact ⟨_, rfl, rfl⟩
      | struct s hb hs =>
        obtain ⟨data, ed⟩ := (finiteDefaultCode_iff _).mp hs
        dsimp only [compileStmt]; rw [dif_pos hb]
        split
        · rename_i hc; simp only [ed, reduceCtorEq] at hc
        · exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | defaultArray _ p _ code hc =>
      change AliasEnv.toFrag (.mem (.array (.prim p)) :: Γ) (.stable :: K) =
        AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with | allocate _ _ _ _ hb hn =>
        exact .declMem (.array (.prim p)) x none hd hm (.array p hb)
    | allocateStruct _ s _ _ _ hb data hc =>
      change AliasEnv.toFrag (.mem (.struct s) :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declMem (.struct s) x none hd hm (.struct s hb ((finiteDefaultSyntax_iff _).mpr ⟨_, hc.1⟩))

end Solidity.Backend.CompilerTotalWide.Structural
