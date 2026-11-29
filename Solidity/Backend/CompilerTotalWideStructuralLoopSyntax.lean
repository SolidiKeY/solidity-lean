import Solidity.Backend.CompilerTotalWideStructuralMemoryProgramSyntax

/-! Independent memory-loop domains. Loop bodies remain finite-memory programs;
scoped loops recurse only through their surrounding blocks and conditionals. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

inductive MemoryLoopStmtSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | finite {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ} :
      FiniteMemoryStmtSyntax b K s L → MemoryLoopStmtSyntax b K s L
  | loop {Γ Δ : Ctx} {K L : AliasEnv} (ann : LoopAnn C Γ) {c : Val C Γ .bool}
      {body : Prog C Γ Δ} : FiniteMemoryValSyntax K c → FiniteMemoryProgSyntax b K body L →
      AliasEnv.restrict Γ Δ L = K → MemoryLoopStmtSyntax b K (.loop ann c body) K

inductive MemoryLoopProgSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : MemoryLoopProgSyntax b K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      MemoryLoopStmtSyntax b K s L → MemoryLoopProgSyntax b L body M →
      MemoryLoopProgSyntax b K (.cons s body) M

mutual
inductive MemoryLoopScopeStmtSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | base {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ} :
      MemoryLoopStmtSyntax b K s L → MemoryLoopScopeStmtSyntax b K s L
  | block {Γ Δ : Ctx} {K L : AliasEnv} {body : Prog C Γ Δ} :
      MemoryLoopScopeProgSyntax b K body L →
      MemoryLoopScopeStmtSyntax b K (.block body) (AliasEnv.restrict Γ Δ L)
  | ite {Γ Γ₁ Γ₂ : Ctx} {K L M : AliasEnv} {c : Val C Γ .bool}
      {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} :
      FiniteMemoryValSyntax K c → MemoryLoopScopeProgSyntax b K t L →
      MemoryLoopScopeProgSyntax b K e M → MemoryLoopScopeStmtSyntax b K (.ite c t e)
        ((AliasEnv.restrict Γ Γ₁ L).meet (AliasEnv.restrict Γ Γ₂ M))

inductive MemoryLoopScopeProgSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : MemoryLoopScopeProgSyntax b K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      MemoryLoopScopeStmtSyntax b K s L → MemoryLoopScopeProgSyntax b L body M →
      MemoryLoopScopeProgSyntax b K (.cons s body) M
end

end Solidity.Backend.CompilerTotalWide.Structural
