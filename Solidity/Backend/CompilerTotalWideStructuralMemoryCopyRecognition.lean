import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyInitialization
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyDeletes
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyUpdates
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyCompound
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyStorage

/-! Independent storage-copy syntax compiles with its exact alias-state transitions. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {b : Nat}

mutual
theorem MemoryCopyStmtSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {s : Stmt C Γ Δ} → MemoryCopyStmtSyntax b K s L → ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .assignLocal i hv => (memoryCopyAssignLocalSyntax_iff b i _).mp (.assignLocal i hv)
  | _, _, _, _, _, .declLocal p x v hv => (memoryCopyDeclLocalSyntax_iff b p x v).mp (.declLocal p x v hv)
  | _, _, _, _, _, .rebindMem i hr => (memoryCopyRebindSyntax_iff b i _).mp (.rebindMem i hr)
  | _, _, _, _, _, .declMem R x r hd hm hi => (memoryCopyDeclSyntax_iff b R x r hd hm).mp (.declMem R x r hd hm hi)
  | _, _, _, _, _, .write hw => (memoryCopyWriteSyntax_iff b _ _).mp (.write hw)
  | _, _, _, _, _, .deleteMem hd hq => (memoryCopyDeleteSyntax_iff b _ hd).mp (.deleteMem hd hq)
  | _, _, _, _, _, .opAssign op hop hp ht hv => (memoryCopyOpAssignSyntax_iff b op hop hp _ _).mp (.opAssign op hop hp ht hv)
  | _, _, _, _, _, .incDec op hp ht => (memoryCopyIncDecSyntax_iff b op hp _).mp (.incDec op hp ht)
  | _, _, _, _, _, .assignIncDec i op hp hs ht =>
    (memoryCopyAssignIncDecSyntax_iff b i op hp _ hs).mp (.assignIncDec i op hp hs ht)
  | _, _, _, _, _, .storageWrite hl hv => (memoryCopyStorageWriteSyntax_iff b _ _).mp (.storageWrite hl hv)
  | _, _, _, _, _, .arrayCopy hl hp => (memoryCopyArraySyntax_iff b _ _).mp (.arrayCopy hl hp)
  | _, _, _, _, _, .structCopy hl hp hf hs hn => (memoryCopyStructSyntax_iff b _ _).mp (.structCopy hl hp hf hs hn)
  | _, _, _, _, _, .require hc => (memoryCopyRequireSyntax_iff b _).mp (.require hc)
  | _, _, _, _, _, .revert K => (memoryCopyRevertSyntax_iff b).mp (.revert K)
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

theorem MemoryCopyProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → MemoryCopyProgSyntax b K P L → ∃ out,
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
