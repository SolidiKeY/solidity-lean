import Solidity.Backend.CompilerTotalWideStructuralMemoryProgramSyntax
import Solidity.Evm.MemoryCalls

/-! Independent internal-call grammar over source frame expansion. Depth is the
source program's exact syntactic call height, never an arbitrary search cutoff.
The public source push guard is retained separately from recognition. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

mutual
def sourceStatementCallHeight {Γ Δ : Ctx} : Stmt C Γ Δ → Nat
  | .call _ _ _ body => sourceCallHeight body + 1
  | .block body => sourceCallHeight body
  | .ite _ t e => max (sourceCallHeight t) (sourceCallHeight e)
  | _ => 0

def sourceCallHeight {Γ Δ : Ctx} : Prog C Γ Δ → Nat
  | .nil => 0
  | .cons s P => max (sourceStatementCallHeight s) (sourceCallHeight P)
end

mutual
inductive MemoryCallsStmtSyntax (b : Nat) :
    Nat → {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | finite (n : Nat) {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ} :
      FiniteMemoryStmtSyntax b K s L → MemoryCallsStmtSyntax b (n + 1) K s L
  | block (n : Nat) {Γ Δ : Ctx} {K L : AliasEnv} {body : Prog C Γ Δ} :
      MemoryCallsAtDepthSyntax b (n + 1) K body L →
      MemoryCallsStmtSyntax b (n + 1) K (.block body) (AliasEnv.restrict Γ Δ L)
  | ite (n : Nat) {Γ Γ₁ Γ₂ : Ctx} {K L M : AliasEnv} {c : Val C Γ .bool}
      {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} : FiniteMemoryValSyntax K c →
      MemoryCallsAtDepthSyntax b (n + 1) K t L → MemoryCallsAtDepthSyntax b (n + 1) K e M →
      MemoryCallsStmtSyntax b (n + 1) K (.ite c t e)
        ((AliasEnv.restrict Γ Γ₁ L).meet (AliasEnv.restrict Γ Γ₂ M))
  | none (n : Nat) {Γ ps Γf : Ctx} {K L : AliasEnv} (f : Name)
      (args : Args C Γ ps) (body : Prog C ps Γf) :
      MemoryCallsAtDepthSyntax b n K (Evm.Memory.Calls.expandNone args body) L →
      MemoryCallsStmtSyntax b (n + 1) K (.call f args .none body) L
  | val (n : Nat) {Γ ps Γf : Ctx} {K L : AliasEnv} (f : Name)
      (args : Args C Γ ps) (p : PrimTy) (r : Var) (res : Option (Idx Γ (.val p)))
      (body : Prog C (.val p :: ps) Γf) :
      MemoryCallsAtDepthSyntax b n K (Evm.Memory.Calls.expandVal args p r res body) L →
      MemoryCallsStmtSyntax b (n + 1) K (.call f args (.val p r res) body) L
  | mem (n : Nat) {Γ ps Γf : Ctx} {K L : AliasEnv} (f : Name)
      (args : Args C Γ ps) (R : RefTy) (r : Var)
      (hd : (Ty.ref R).defaultOkS = true) (hm : (Ty.ref R).mapFree = true)
      (body : Prog C (.mem R :: ps) Γf) :
      MemoryCallsAtDepthSyntax b n K (Evm.Memory.Calls.expandMem args R r hd hm body) L →
      MemoryCallsStmtSyntax b (n + 1) K (.call f args (.mem R r hd hm) body)
        (.stable :: AliasEnv.restrict Γ (.mem R :: (ps ++ Γ)) L)

inductive MemoryCallsAtDepthSyntax (b : Nat) :
    Nat → {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | zero {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ} :
      FiniteMemoryProgSyntax b K P L → MemoryCallsAtDepthSyntax b 0 K P L
  | nil (n : Nat) {Γ : Ctx} (K : AliasEnv) :
      MemoryCallsAtDepthSyntax b (n + 1) K (.nil : Prog C Γ Γ) K
  | cons (n : Nat) {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {P : Prog C Δ Θ} :
      MemoryCallsStmtSyntax b (n + 1) K s L → MemoryCallsAtDepthSyntax b (n + 1) L P M →
      MemoryCallsAtDepthSyntax b (n + 1) K (.cons s P) M
end

/-- Public call-family syntax at exactly the intrinsic source call height. -/
def MemoryCallsProgSyntax (b : Nat) {Γ Δ : Ctx} (K : AliasEnv) (P : Prog C Γ Δ) (L : AliasEnv) : Prop :=
  MemoryCallsAtDepthSyntax b (sourceCallHeight P) K P L ∧ Evm.Prog.pushes P = 0

end Solidity.Backend.CompilerTotalWide.Structural
