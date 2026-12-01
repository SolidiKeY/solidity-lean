import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyScalars

/-! Exact finite-memory writes, including local and nested pointer selectors. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem memoryCopyWriteSyntax_iff (b : Nat) {T : Ty}
    (l : MLoc C Γ T) (v : MSrc C Γ T) :
    MemoryCopyStmtSyntax b K (.assignMem l v) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignMem l v) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | write hw =>
      cases hw with
      | array hq hi hv =>
        obtain ⟨index, ei⟩ := hi.accepts b
        obtain ⟨value, ev⟩ := hv.accepts b
        obtain ⟨ptr, ep⟩ := hq.accepts b
        cases hq with
        | «local» i hm =>
          dsimp only [compileStmt]
          rw [ei]; rw [ev]
          exact ⟨_, rfl, rfl⟩
        | field parent hf hp =>
          dsimp only [compileStmt]
          rw [ep]; rw [ei]
          rw [ev]
          exact ⟨_, rfl, rfl⟩
      | field f hf hq hv =>
        obtain ⟨value, ev⟩ := hv.accepts b
        obtain ⟨ptr, ep⟩ := hq.accepts b
        cases hq with
        | «local» i hm =>
          dsimp only [compileStmt]; rw [ev]
          exact ⟨_, rfl, rfl⟩
        | field parent hg hp =>
          dsimp only [compileStmt]
          rw [ep]; rw [ev]
          exact ⟨_, rfl, rfl⟩
      | reference f hf hq hv =>
        obtain ⟨ptr, ep⟩ := hq.accepts b
        obtain ⟨value, ev⟩ := hv.accepts b
        dsimp only [compileStmt]
        rw [ep]; rw [ev]
        exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | write _ dst hm i v index value hi hv =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .write (.array (.local dst hm) (memoryValSyntax_of_cert hi) (memoryValSyntax_of_cert hv))
    | writeField _ dst hm hf v value hv =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .write (.field _ hf (.local dst hm) (memoryValSyntax_of_cert hv))
    | writePathArray _ src pointer hp i v index value hi hv =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .write (.array (pointerSyntax_of_cert hp) (memoryValSyntax_of_cert hi) (memoryValSyntax_of_cert hv))
    | writePathField _ src pointer hp hf v value hv =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .write (.field _ hf (pointerSyntax_of_cert hp) (memoryValSyntax_of_cert hv))
    | writeReference _ dst src hf pointer value hd hs =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .write (.reference _ hf (pointerSyntax_of_cert hd) (pointerSyntax_of_cert hs))

end Solidity.Backend.CompilerTotalWide.Structural
