import Solidity.Backend.CompilerTotalWideStructuralConstructionSyntax
import Solidity.Backend.CompilerTotalWideStructuralMemoryProgramSyntax

/-! Independent fixed-memory copy language. Dynamic destinations invalidate indexed
aliases; fixed and struct destinations preserve them. This family allocates no
memory, and its scopes contain only this family's statements. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

mutual
inductive FixedMemoryStmtSyntax :
    {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | array {Γ : Ctx} {K : AliasEnv} {p : PrimTy}
      {dst : Loc C Γ (.array (.prim p))} {src : MPath C Γ (.array (.prim p))} :
      CoreLocSyntax K false dst → MemoryPointerSyntax src →
      FixedMemoryStmtSyntax K (.assignFromMem dst src) (K.after true)
  | struct {Γ : Ctx} {K : AliasEnv} {s : Name}
      {dst : Loc C Γ (.struct s)} {src : MPath C Γ (.struct s)} :
      CoreLocSyntax K false dst → MemoryPointerSyntax src →
      PrimitiveFieldsSyntax (Semantics.structDef s) → Evm.static (.ref (.struct s)) = true →
      (Semantics.structDef s).length < Evm.W → FixedMemoryStmtSyntax K (.assignFromMem dst src) K
  | fixed {Γ : Ctx} {K : AliasEnv} {p : PrimTy} {n : Nat}
      {dst : Loc C Γ (.ref (.fixed (.prim p) n))} {src : MPath C Γ (.ref (.fixed (.prim p) n))} :
      CoreLocSyntax K false dst → MemoryPointerSyntax src → n < Evm.W →
      FixedMemoryStmtSyntax K (.assignFromMem dst src) K
  | copy {Γ : Ctx} {K : AliasEnv} {p : PrimTy} {n : Nat}
      {dst : Loc C Γ (.ref (.fixed (.prim p) n))} {src : MPath C Γ (.ref (.fixed (.prim p) n))} :
      CoreLocSyntax K false dst → MemoryPointerSyntax src → n < Evm.W →
      FixedMemoryStmtSyntax K (.assign dst (.copyMem src)) K
  | dynamic {Γ : Ctx} {K : AliasEnv} {p : PrimTy} {n : Nat}
      {dst : Loc C Γ (.array (.prim p))} {src : MPath C Γ (.ref (.fixed (.prim p) n))}
      (hn : n < Evm.W) : CoreLocSyntax K false dst → MemoryPointerSyntax src →
      FixedMemoryStmtSyntax K (.assign dst (.fixedCopyMem src (.dynamic hn))) (K.after true)
  | pad {Γ : Ctx} {K : AliasEnv} {p : PrimTy} {n k : Nat}
      {dst : Loc C Γ (.ref (.fixed (.prim p) k))} {src : MPath C Γ (.ref (.fixed (.prim p) n))}
      (hfit : n ≤ k) : CoreLocSyntax K false dst → MemoryPointerSyntax src → k < Evm.W →
      FixedMemoryStmtSyntax K (.assign dst (.fixedCopyMem src (.fixed k hfit))) K
  | require {Γ : Ctx} {K : AliasEnv} {c : Val C Γ .bool} :
      FiniteMemoryValSyntax K c → FixedMemoryStmtSyntax K (.require c) K
  | revert {Γ : Ctx} (K : AliasEnv) : FixedMemoryStmtSyntax K (.revert : Stmt C Γ Γ) K
  | block {Γ Δ : Ctx} {K L : AliasEnv} {body : Prog C Γ Δ} :
      FixedMemoryProgSyntax K body L →
      FixedMemoryStmtSyntax K (.block body) (AliasEnv.restrict Γ Δ L)
  | ite {Γ Γ₁ Γ₂ : Ctx} {K L M : AliasEnv} {c : Val C Γ .bool}
      {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} :
      FiniteMemoryValSyntax K c → FixedMemoryProgSyntax K t L → FixedMemoryProgSyntax K e M →
      FixedMemoryStmtSyntax K (.ite c t e)
        ((AliasEnv.restrict Γ Γ₁ L).meet (AliasEnv.restrict Γ Γ₂ M))

inductive FixedMemoryProgSyntax :
    {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : FixedMemoryProgSyntax K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      FixedMemoryStmtSyntax K s L → FixedMemoryProgSyntax L body M →
      FixedMemoryProgSyntax K (.cons s body) M
end

end Solidity.Backend.CompilerTotalWide.Structural
