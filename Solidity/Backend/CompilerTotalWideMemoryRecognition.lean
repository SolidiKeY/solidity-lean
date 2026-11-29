import Solidity.Backend.CompilerTotalWideMemoryProgramSyntax
import Solidity.Backend.CompilerTotalWideMemoryDeclare
import Solidity.Backend.CompilerTotalWideMemoryDelete
import Solidity.Backend.CompilerTotalWideMemoryCompound
import Solidity.Backend.CompilerTotalWideMemoryCaptures

/-! Forward finite-memory recognition preserves exact source alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

mutual
theorem FiniteMemoryStmtSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} → {s : Stmt C Γ Δ} →
    FiniteMemoryStmtSyntax b K s L → ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .assignLocal i hv => by
    obtain ⟨value, ev⟩ := hv.accepts b
    dsimp only [compileStmt]
    rw [ev]; exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .declLocal p x v hv => by
    cases v with
    | none => exact ⟨_, rfl, rfl⟩
    | some v =>
      obtain ⟨value, ev⟩ := (hv v rfl).accepts b
      dsimp only [compileStmt]
      rw [ev]; exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .rebindMem i hr => (finiteMemoryRebindSyntax_iff _ _ i).mp hr
  | _, _, _, _, _, .declMem R x r hd hm hi =>
    (finiteMemoryDeclareSyntax_iff r _ x hd hm).mp hi
  | _, _, _, _, _, .newArrayField f hf hn hb hq hi => by
    obtain ⟨ptr, ep⟩ := hq.accepts b
    have he := (simpleSyntax_iff _).mp hi
    dsimp only [compileStmt]
    rw [dif_pos hb, dif_pos he, ep]; exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .write hw => (finiteMemoryWriteSyntax_iff _ _).mp hw
  | _, _, _, _, _, .deleteMem hd hq => (finiteMemoryDeleteSyntax_iff _ hd).mp hq
  | _, _, _, _, _, .opAssign op hop hp hl hv => (finiteMemoryCompoundSyntax_iff op hop hp _ _).mp ⟨hl, hv⟩
  | _, _, _, _, _, .incDec op hp hl => (finiteMemoryIncrementSyntax_iff op hp _).mp hl
  | _, _, _, _, _, .assignIncDec i op hp hs hl => (finiteMemoryCaptureSyntax_iff _ b i op hp hs).mp hl
  | _, _, _, _, _, .storageWrite hl hv => by
    obtain ⟨value, ev⟩ := hv.accepts b
    have he := hl.accepts
    dsimp only [compileStmt]
    rw [dif_pos he, ev]; exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .require hc => by
    obtain ⟨cond, ec⟩ := hc.accepts b
    dsimp only [compileStmt]
    rw [ec]; exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .revert _ => ⟨_, rfl, rfl⟩
  | Γ, _, _, _, _, .block hp => by
    obtain ⟨body, ep, hp⟩ := hp.accepts
    dsimp only [compileStmt]
    rw [ep]
    exact ⟨_, rfl, by simpa only [hp] using (AliasEnv.toFrag_restrict Γ _ _).symm⟩
  | Γ, _, _, _, _, .ite hc ht he => by
    obtain ⟨cond, ec⟩ := hc.accepts b
    obtain ⟨left, et, ht⟩ := ht.accepts
    obtain ⟨right, ee, he⟩ := he.accepts
    dsimp only [compileStmt]
    rw [ec, et, ee]
    refine ⟨_, rfl, ?_⟩
    simp only [ht, he, AliasEnv.toFrag_restrict, AliasEnv.toFrag_meet]

theorem FiniteMemoryProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} → {P : Prog C Γ Δ} →
    FiniteMemoryProgSyntax b K P L → ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .nil _ => ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .cons hs hp => by
    obtain ⟨⟨F, head, cert⟩, es, hs⟩ := hs.accepts
    dsimp only at hs
    subst F
    obtain ⟨tail, ep, hp⟩ := hp.accepts
    dsimp only [compileProg]
    rw [es]
    dsimp only [bind, Option.bind]
    rw [ep]
    exact ⟨_, rfl, hp⟩
end

end Solidity.Backend.CompilerTotalWide.Structural
