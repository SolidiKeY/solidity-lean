import Solidity.Backend.CompilerTotalWideStructuralMemoryLoops

/-! Scoped recognition reconciles intercepted finite scopes with the frozen union syntax. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

theorem FiniteMemoryProgSyntax.toLoopScopes {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}
    (h : FiniteMemoryProgSyntax b K P L) : MemoryLoopScopeProgSyntax b K P L := by
  revert K L
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil => intro K L h; cases h; exact .nil K
  case cons s P _ ih =>
    intro K L h
    cases h with | cons hs hp => exact .cons (.base (.finite hs)) (ih hp)

private theorem scopeBase_accepts {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (hs : MemoryLoopStmtSyntax b K s L)
    (he : LoopScopes.compileStmt b s (AliasEnv.toFrag Γ K) =
      (Loops.compileStmt b (AliasEnv.toFrag Γ K) s).bind (fun x => some ⟨x.frag, x.code, .base x.cert⟩)) :
    ∃ out, LoopScopes.compileStmt b s (AliasEnv.toFrag Γ K) = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  obtain ⟨out, ho, hf⟩ := hs.accepts
  rw [he, ho]; exact ⟨_, rfl, hf⟩

theorem MemoryLoopScopeStmtSyntax.accepts {Γ Δ : Ctx} (s : Stmt C Γ Δ) :
    ∀ K L, MemoryLoopScopeStmtSyntax b K s L → ∃ out,
      LoopScopes.compileStmt b s (AliasEnv.toFrag Γ K) = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  induction s using Solidity.Stmt.rec
    (motive_2 := fun Γ Δ P => ∀ K L, MemoryLoopScopeProgSyntax b K P L → ∃ out,
      LoopScopes.compileProg b P (AliasEnv.toFrag Γ K) = some out ∧ out.frag = AliasEnv.toFrag Δ L)
  case block body ih =>
    rename_i Γ₀ Γ₁
    intro K L hs
    have step {M} (hp : MemoryLoopScopeProgSyntax b K body M) : ∃ out,
        LoopScopes.compileStmt b (.block body) (AliasEnv.toFrag _ K) = some out ∧
        out.frag = AliasEnv.toFrag _ (AliasEnv.restrict Γ₀ Γ₁ M) := by
      obtain ⟨child, hc, hf⟩ := ih K M hp
      rw [LoopScopes.compileStmt_block, hc]
      refine ⟨_, rfl, ?_⟩
      simpa only [hf] using (AliasEnv.toFrag_restrict _ _ M).symm
    cases hs with
    | block hp => exact step hp
    | base hs => cases hs with | finite hs => cases hs with | block hp => exact step hp.toLoopScopes
  case ite c t e iht ihe =>
    rename_i Γ₀ Γ₁ Γ₂
    intro K L hs
    have step {M N} (hc : FiniteMemoryValSyntax K c)
        (ht : MemoryLoopScopeProgSyntax b K t M) (he : MemoryLoopScopeProgSyntax b K e N) : ∃ out,
        LoopScopes.compileStmt b (.ite c t e) (AliasEnv.toFrag _ K) = some out ∧
        out.frag = AliasEnv.toFrag _ ((AliasEnv.restrict Γ₀ Γ₁ M).meet (AliasEnv.restrict Γ₀ Γ₂ N)) := by
      obtain ⟨cond, ec⟩ := hc.accepts b
      obtain ⟨left, et, hf⟩ := iht K M ht
      obtain ⟨right, ee, hg⟩ := ihe K N he
      rw [LoopScopes.compileStmt_ite, ec]
      simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
      simp only [Option.bind_some]; rw [ee]
      refine ⟨_, rfl, ?_⟩
      simp only [hf, hg, AliasEnv.toFrag_meet, AliasEnv.toFrag_restrict]
    cases hs with
    | ite hc ht he => exact step hc ht he
    | base hs => cases hs with | finite hs => cases hs with | ite hc ht he => exact step hc ht.toLoopScopes he.toLoopScopes
  case nil => rename_i K L hs; cases hs; exact ⟨_, rfl, rfl⟩
  case cons =>
    rename_i s P ihs ihp K L hs
    cases hs with | cons hs hp =>
      obtain ⟨⟨F, code, cert⟩, eh, hf⟩ := ihs _ _ hs
      dsimp only [LoopScopes.CompiledStmt.frag] at hf
      subst F
      obtain ⟨tail, et, hg⟩ := ihp _ _ hp
      rw [LoopScopes.compileProg_cons, eh]
      simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
      exact ⟨_, rfl, hg⟩
  all_goals
    intro K L hs
    cases hs with | base hs => exact scopeBase_accepts hs rfl

theorem MemoryLoopScopeProgSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}
    (hs : MemoryLoopScopeProgSyntax b K P L) : ∃ out,
      LoopScopes.compileProg b P (AliasEnv.toFrag Γ K) = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  revert K L
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil => intro K L hs; cases hs; exact ⟨_, rfl, rfl⟩
  case cons s P _ ih =>
    intro K L h
    cases h with | cons hs hp =>
      obtain ⟨⟨F, code, cert⟩, eh, hf⟩ := MemoryLoopScopeStmtSyntax.accepts _ _ _ hs
      dsimp only [LoopScopes.CompiledStmt.frag] at hf
      subst F
      obtain ⟨tail, et, hg⟩ := ih hp
      rw [LoopScopes.compileProg_cons, eh]
      simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
      exact ⟨_, rfl, hg⟩

end Solidity.Backend.CompilerTotalWide.Structural
