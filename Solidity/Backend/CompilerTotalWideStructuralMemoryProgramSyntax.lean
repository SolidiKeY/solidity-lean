import Solidity.Backend.CompilerTotalWideStructuralCoreProgramSyntax
import Solidity.Backend.CompilerTotalWideStructuralMemoryShapes

/-! The complete independent statement/program grammar for the finite-memory
branch. It does not fall back to arbitrary core statements. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

mutual
inductive FiniteMemoryStmtSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | assignLocal {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (i : Idx Γ (.val p)) {v : Val C Γ p} :
      FiniteMemoryValSyntax K v → FiniteMemoryStmtSyntax b K (.assignLocal i v) K
  | declLocal {Γ : Ctx} {K : AliasEnv} (p : PrimTy) (x : Var) (v : Option (Val C Γ p)) :
      (∀ e ∈ v, FiniteMemoryValSyntax K e) →
      FiniteMemoryStmtSyntax b K (.declLocal p x v) (.stable :: K)
  | rebindMem {Γ : Ctx} {K : AliasEnv} {R : RefTy} (i : Idx Γ (.mem R)) {r : MRhs C Γ R} :
      FiniteMemoryRhsSyntax b r → FiniteMemoryStmtSyntax b K (.rebindMem i r) K
  | declMem {Γ : Ctx} {K : AliasEnv} (R : RefTy) (x : Var) (r : Option (MRhs C Γ R))
      (hd : (r.isSome || (Ty.ref R).defaultOkS) = true) (hm : (Ty.ref R).mapFree = true) :
      FiniteMemoryInitSyntax b r → FiniteMemoryStmtSyntax b K (.declMem R x r hd hm) (.stable :: K)
  | newArrayField {Γ : Ctx} {K : AliasEnv} {s : Name} {p : PrimTy}
      {q : MPath C Γ (.ref (.struct s))} (f : Name)
      (hf : C.fieldType s f = some (.array (.prim p))) {n : Simple C Γ .uint}
      (hn : (RefTy.array (.prim p)).newArrOk = true) :
      0 < b → MemoryPointerSyntax q → SimpleSyntax n →
      FiniteMemoryStmtSyntax b K (.assignNew (.mem (.field q f hf)) n hn) K
  | write {Γ : Ctx} {K : AliasEnv} {T : Ty} {l : MLoc C Γ T} {v : MSrc C Γ T} :
      FiniteMemoryWriteSyntax K l v → FiniteMemoryStmtSyntax b K (.assignMem l v) K
  | deleteMem {Γ : Ctx} {K : AliasEnv} {T : Ty} {q : MPath C Γ T} (hd : T.defaultOkS = true) :
      FiniteMemoryDeleteSyntax b K q → FiniteMemoryStmtSyntax b K (.deleteMem q hd) K
  | opAssign {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (op : BinOp)
      (hop : op.hasCompoundAssign = true) (hp : p.isNumeric = true)
      {l : OpLoc C Γ p} {v : Val C Γ p} : FiniteMemoryTargetSyntax l → FiniteMemoryValSyntax K v →
      FiniteMemoryStmtSyntax b K (.opAssign op hop hp l v) K
  | incDec {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (op : IncDec) (hp : p.isNumeric = true)
      {l : OpLoc C Γ p} : FiniteMemoryTargetSyntax l →
      FiniteMemoryStmtSyntax b K (.incDec op hp l) K
  | assignIncDec {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (i : Idx Γ (.val p))
      (op : IncDec) (hp : p.isNumeric = true) {l : OpLoc C Γ p} (hs : l.recvSimple = true) :
      FiniteMemoryCaptureSyntax l → FiniteMemoryStmtSyntax b K (.assignIncDec i op hp l hs) K
  | storageWrite {Γ : Ctx} {K : AliasEnv} {p : PrimTy} {l : Loc C Γ (.prim p)} {v : Val C Γ p} :
      CoreLocSyntax K false l → FiniteMemoryValSyntax K v →
      FiniteMemoryStmtSyntax b K (.assign l (.val v)) K
  | require {Γ : Ctx} {K : AliasEnv} {c : Val C Γ .bool} :
      FiniteMemoryValSyntax K c → FiniteMemoryStmtSyntax b K (.require c) K
  | revert {Γ : Ctx} (K : AliasEnv) : FiniteMemoryStmtSyntax b K (.revert : Stmt C Γ Γ) K
  | block {Γ Δ : Ctx} {K L : AliasEnv} {body : Prog C Γ Δ} :
      FiniteMemoryProgSyntax b K body L →
      FiniteMemoryStmtSyntax b K (.block body) (AliasEnv.restrict Γ Δ L)
  | ite {Γ Γ₁ Γ₂ : Ctx} {K L M : AliasEnv} {c : Val C Γ .bool}
      {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} :
      FiniteMemoryValSyntax K c → FiniteMemoryProgSyntax b K t L → FiniteMemoryProgSyntax b K e M →
      FiniteMemoryStmtSyntax b K (.ite c t e)
        ((AliasEnv.restrict Γ Γ₁ L).meet (AliasEnv.restrict Γ Γ₂ M))

inductive FiniteMemoryProgSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : FiniteMemoryProgSyntax b K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      FiniteMemoryStmtSyntax b K s L → FiniteMemoryProgSyntax b L body M →
      FiniteMemoryProgSyntax b K (.cons s body) M
end

end Solidity.Backend.CompilerTotalWide.Structural
