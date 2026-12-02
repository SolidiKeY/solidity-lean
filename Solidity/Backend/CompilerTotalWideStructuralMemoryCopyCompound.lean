import Solidity.Backend.CompilerTotalWideStructuralMemoryUpdates
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyWrites

/-! Exact compound assignment for the storage-copy selector. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

/-- Compound assignment admits exactly the supported target and value grammars. -/
theorem memoryCopyOpAssignSyntax_iff (b : Nat) {p : PrimTy}
    (op : BinOp) (hop : op.hasCompoundAssign = true) (hp : p.isNumeric = true)
    (l : OpLoc C Γ p) (v : Val C Γ p) :
    MemoryCopyStmtSyntax b K (.opAssign op hop hp l v) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.opAssign op hop hp l v) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | opAssign _ _ _ ht hv =>
      cases ht with
      | «local» i =>
        obtain ⟨value, ev⟩ := (memoryCompoundSyntax op hop hp
          (.core (.simple (.local i))) hv).accepts b
        dsimp only [compileStmt]
        rw [ev]
        exact ⟨_, rfl, rfl⟩
      | array hptr hi =>
        obtain ⟨ptr, ep⟩ := hptr.accepts b
        obtain ⟨index, ei⟩ := (FiniteMemoryValSyntax.core (.simple hi)).accepts (K := K) b
        obtain ⟨value, ev⟩ := (memoryCompoundSyntax op hop hp
          (.readArray hptr (.core (.simple hi))) hv).accepts b
        cases hptr <;> dsimp only [compileStmt] <;> simp only [ep, ei, ev] <;> exact ⟨_, rfl, rfl⟩
      | field f hf hptr =>
        obtain ⟨ptr, ep⟩ := hptr.accepts b
        obtain ⟨value, ev⟩ := (memoryCompoundSyntax op hop hp (.field f hf hptr) hv).accepts b
        cases hptr <;> dsimp only [compileStmt] <;> simp only [ep, ev] <;> exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | compoundLocal _ _ _ _ dst _ _ hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with | assign _ _ _ _ hv =>
        exact .opAssign op hop hp (.local dst)
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
    | compoundMemory _ _ _ _ a src i _ _ hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with
      | write _ dst hm _ _ _ _ hi hv =>
        exact .opAssign op hop hp (.array (.local dst hm) (simpleSyntax_of_memory_cert hi))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
      | writePathArray _ _ _ hptr _ _ _ _ hi hv =>
        exact .opAssign op hop hp (.array (pointerSyntax_of_cert hptr) (simpleSyntax_of_memory_cert hi))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
    | compoundField _ _ _ _ src f hf _ _ hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with
      | writeField _ dst hm _ _ _ hv =>
        exact .opAssign op hop hp (.field f hf (.local dst hm))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
      | writePathField _ _ _ hptr _ _ _ hv =>
        exact .opAssign op hop hp (.field f hf (pointerSyntax_of_cert hptr))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2

end Solidity.Backend.CompilerTotalWide.Structural
