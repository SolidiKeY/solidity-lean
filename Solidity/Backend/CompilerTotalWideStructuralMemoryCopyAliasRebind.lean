import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyScalars

/-! Alias rebinds accept exactly supported pointers, at every allocation base. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem memoryCopyAliasRebindSyntax_iff (b : Nat) {R : RefTy}
    (dst : Idx Γ (.mem R)) (q : MPath C Γ (.ref R)) :
    MemoryCopyStmtSyntax b K (.rebindMem dst (.alias q)) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.alias q)) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | rebindMem _ hr =>
      cases hr with | alias hp =>
        obtain ⟨ptr, ep⟩ := hp.accepts b
        rcases R with E | ⟨E, n⟩ | ⟨p, E⟩ | s
        all_goals try cases E
        all_goals cases hp with
        | «local» i hm => exact ⟨⟨_, _, .rebind (AliasEnv.toFrag Γ K) dst i hm⟩, rfl, rfl⟩
        | field parent hf hp =>
          refine ⟨⟨_, _, .rebindPath (AliasEnv.toFrag Γ K) dst _ ptr.code ptr.cert⟩, ?_, rfl⟩
          change Option.bind (Evm.Memory.compilePtr b (.loc (.field parent _ hf))) _ = _
          rw [ep]; rfl
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | rebind _ dst src hm =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .rebindMem dst (.alias (.local src hm))
    | rebindPath _ dst src code hp =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .rebindMem dst (.alias (pointerSyntax_of_cert hp))

end Solidity.Backend.CompilerTotalWide.Structural
