import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyAliasRebind

/-! Explicit aliases prepend exactly one stable entry for every supported pointer. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem memoryCopyAliasDeclSyntax_iff (b : Nat) (R : RefTy) (x : Var)
    (q : MPath C Γ (.ref R)) (hm : (Ty.ref R).mapFree = true) :
    MemoryCopyStmtSyntax b K (.declMem R x (some (.alias q)) rfl hm) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.declMem R x (some (.alias q)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem R :: Γ) L := by
  constructor
  · intro h
    cases h with | declMem _ _ _ _ _ hi =>
      cases hi with | explicit hr =>
        cases hr with | alias hp =>
          obtain ⟨ptr, ep⟩ := hp.accepts b
          rcases R with E | ⟨E, n⟩ | ⟨p, E⟩ | s
          all_goals try cases E
          all_goals cases hp with
          | «local» i hq =>
            exact ⟨⟨_, _, .declareAlias (AliasEnv.toFrag Γ K) x i hq⟩, rfl, rfl⟩
          | field parent hf hp =>
            refine ⟨⟨_, _, .declarePathAlias (AliasEnv.toFrag Γ K) x _ hm ptr.code ptr.cert⟩, ?_, rfl⟩
            change Option.bind (Evm.Memory.compilePtr b (.loc (.field parent _ hf))) _ = _
            rw [ep]; rfl
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | declareAlias _ _ src hq =>
      change AliasEnv.toFrag (.mem R :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declMem R x _ rfl hm (.explicit (.alias (.local src hq)))
    | declarePathAlias _ _ src _ code hp =>
      change AliasEnv.toFrag (.mem R :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declMem R x _ rfl hm (.explicit (.alias (pointerSyntax_of_cert hp)))

end Solidity.Backend.CompilerTotalWide.Structural
