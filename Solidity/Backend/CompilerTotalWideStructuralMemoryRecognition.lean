import Solidity.Backend.CompilerTotalWideStructuralMemoryInitialization
import Solidity.Backend.CompilerTotalWideStructuralMemoryDeletes
import Solidity.Backend.CompilerTotalWideStructuralMemoryUpdates
import Solidity.Backend.CompilerTotalWideStructuralMemoryAllocationField

/-! Independent finite-memory syntax compiles with its exact alias-state transitions. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

mutual
theorem FiniteMemoryStmtSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {s : Stmt C Γ Δ} → FiniteMemoryStmtSyntax b K s L → ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .assignLocal i hv => (finiteMemoryAssignLocalSyntax_iff b i _).mp (.assignLocal i hv)
  | _, _, _, _, _, .declLocal p x v hv => (finiteMemoryDeclLocalSyntax_iff b p x v).mp (.declLocal p x v hv)
  | _, _, _, _, _, .rebindMem i hr => (finiteMemoryRebindSyntax_iff b i _).mp (.rebindMem i hr)
  | _, _, _, _, _, .declMem R x r hd hm hi => (finiteMemoryDeclSyntax_iff b R x r hd hm).mp (.declMem R x r hd hm hi)
  | _, _, _, _, _, .newArrayField f hf hn hb hp hs =>
    (finiteMemoryNewArrayFieldSyntax_iff b _ f hf _ hn).mp (.newArrayField f hf hn hb hp hs)
  | _, _, _, _, _, .write hw => (finiteMemoryWriteSyntax_iff b _ _).mp (.write hw)
  | _, _, _, _, _, .deleteMem hd hq => (finiteMemoryDeleteSyntax_iff b _ hd).mp (.deleteMem hd hq)
  | _, _, _, _, _, .opAssign op hop hp ht hv => (finiteMemoryOpAssignSyntax_iff b op hop hp _ _).mp (.opAssign op hop hp ht hv)
  | _, _, _, _, _, .incDec op hp ht => (finiteMemoryIncDecSyntax_iff b op hp _).mp (.incDec op hp ht)
  | _, _, _, _, _, .assignIncDec i op hp hs ht =>
    (finiteMemoryAssignIncDecSyntax_iff b i op hp _ hs).mp (.assignIncDec i op hp hs ht)
  | _, _, _, _, _, .storageWrite hl hv => (finiteMemoryStorageWriteSyntax_iff b _ _).mp (.storageWrite hl hv)
  | _, _, _, _, _, .require hc => (finiteMemoryRequireSyntax_iff b _).mp (.require hc)
  | _, _, _, _, _, .revert K => (finiteMemoryRevertSyntax_iff b).mp (.revert K)
  | _, _, _, _, _, .block hb => by
    obtain ⟨body, eb, hF⟩ := hb.accepts
    dsimp only [compileStmt]
    rw [eb]
    refine ⟨_, rfl, ?_⟩
    simpa only [hF] using (AliasEnv.toFrag_restrict _ _ _).symm
  | _, _, _, _, _, .ite hc ht he => by
    obtain ⟨cond, ec⟩ := hc.accepts b
    obtain ⟨left, et, hL⟩ := ht.accepts
    obtain ⟨right, ee, hR⟩ := he.accepts
    dsimp only [compileStmt]
    rw [ec]; rw [et]; rw [ee]
    refine ⟨_, rfl, ?_⟩
    simp only [hL, hR, AliasEnv.toFrag_meet, AliasEnv.toFrag_restrict]

theorem FiniteMemoryProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → FiniteMemoryProgSyntax b K P L → ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .nil K => ⟨_, rfl, rfl⟩
  | Γ, Δ, K, L, _, .cons hs hp => by
    obtain ⟨⟨F, code, cert⟩, eh, hF⟩ := hs.accepts
    dsimp only [CompiledStmt.frag] at hF
    subst F
    obtain ⟨tail, et, hG⟩ := hp.accepts
    dsimp only [compileProg]
    rw [eh]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
    exact ⟨_, rfl, hG⟩
end

end Solidity.Backend.CompilerTotalWide.Structural
