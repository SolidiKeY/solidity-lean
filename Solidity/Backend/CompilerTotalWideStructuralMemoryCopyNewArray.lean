import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyScalars

/-! Primitive-array allocation recognizes the existing length and base guards exactly. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem memoryCopyNewArrayRebindSyntax_iff (b : Nat) (p : PrimTy)
    (dst : Idx Γ (.mem (.array (.prim p)))) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.prim p)).newArrOk = true) :
    MemoryCopyStmtSyntax b K (.rebindMem dst (.newArr n hn)) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.newArr n hn)) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | rebindMem _ hr =>
      cases hr with | newArray _ _ hb hs =>
        dsimp only [compileStmt]
        rw [dif_pos hb, dif_pos ((simpleSyntax_iff n).mp hs)]
        exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | reallocate _ _ _ _ hb hs =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .rebindMem dst (.newArray p hn hb ((simpleSyntax_iff n).mpr hs))

theorem memoryCopyNewArrayDeclSyntax_iff (b : Nat) (p : PrimTy) (x : Var)
    (n : Simple C Γ .uint) (hn : (RefTy.array (.prim p)).newArrOk = true) :
    MemoryCopyStmtSyntax b K (.declMem (.array (.prim p)) x (some (.newArr n hn)) rfl rfl) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.array (.prim p)) x (some (.newArr n hn)) rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array (.prim p)) :: Γ) L := by
  constructor
  · intro h
    cases h with | declMem _ _ _ _ _ hi =>
      cases hi with | explicit hr =>
        cases hr with | newArray _ _ hb hs =>
          dsimp only [compileStmt]
          rw [dif_pos hb, dif_pos ((simpleSyntax_iff n).mp hs)]
          exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | allocate _ _ _ _ hb hs =>
      change AliasEnv.toFrag (.mem (.array (.prim p)) :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declMem _ x _ rfl rfl (.explicit (.newArray p hn hb ((simpleSyntax_iff n).mpr hs)))

end Solidity.Backend.CompilerTotalWide.Structural
