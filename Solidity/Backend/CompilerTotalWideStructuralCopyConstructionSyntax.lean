import Solidity.Backend.CompilerTotalWideStructuralFixedSyntax

/-! Construction and fixed copies compose sequentially. A scope belongs only to
fixed-memory syntax: it does not recursively acquire the outer union language. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

inductive CopyConstructionStmtSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | construction {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ} :
      ConstructionStmtSyntax b K s L → CopyConstructionStmtSyntax b K s L
  | fixed {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ} :
      FixedMemoryStmtSyntax K s L → CopyConstructionStmtSyntax b K s L

inductive CopyConstructionProgSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : CopyConstructionProgSyntax b K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      CopyConstructionStmtSyntax b K s L → CopyConstructionProgSyntax b L body M →
      CopyConstructionProgSyntax b K (.cons s body) M

end Solidity.Backend.CompilerTotalWide.Structural
