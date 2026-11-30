import Solidity.Backend.CompilerTotalWideStructuralConstructionSyntax
import Solidity.Backend.CompilerTotalWideStructuralMemoryProgramSyntax

/-! Independent memory-to-storage copy language. Shared operand shapes remain
finite-memory shapes, but struct defaults/deletion require primitive fields and
assignNew is absent. Scopes recurse into this language, not finite memory. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {Γ : Ctx}

inductive MemoryCopyInitSyntax (b : Nat) : {R : RefTy} → Option (MRhs C Γ R) → Prop where
  | explicit {R : RefTy} {r : MRhs C Γ R} :
      FiniteMemoryRhsSyntax b r → MemoryCopyInitSyntax b (some r)
  | array (p : PrimTy) : 0 < b → MemoryCopyInitSyntax b (none : Option (MRhs C Γ (.array (.prim p))))
  | struct (s : Name) : 0 < b → PrimitiveFieldsSyntax (Semantics.structDef s) →
      MemoryCopyInitSyntax b (none : Option (MRhs C Γ (.struct s)))

inductive MemoryCopyDeleteSyntax (b : Nat) (K : AliasEnv) : {T : Ty} → MPath C Γ T → Prop where
  | element {p : PrimTy} {q : MPath C Γ (.array (.prim p))} {i : Val C Γ .uint} :
      MemoryPointerSyntax q → FiniteMemoryValSyntax K i →
      MemoryCopyDeleteSyntax b K (.loc (.index .dyn q i))
  | field {s : Name} {p : PrimTy} {q : MPath C Γ (.ref (.struct s))} (f : Name)
      (hf : C.fieldType s f = some (.prim p)) : MemoryPointerSyntax q →
      MemoryCopyDeleteSyntax b K (.loc (.field q f hf))
  | array {p : PrimTy} {q : MPath C Γ (.array (.prim p))} :
      0 < b → MemoryPointerSyntax q → MemoryCopyDeleteSyntax b K q
  | struct {s : Name} {q : MPath C Γ (.ref (.struct s))} :
      0 < b → PrimitiveFieldsSyntax (Semantics.structDef s) → MemoryPointerSyntax q →
      MemoryCopyDeleteSyntax b K q

mutual
inductive MemoryCopyStmtSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | assignLocal {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (i : Idx Γ (.val p)) {v : Val C Γ p} :
      FiniteMemoryValSyntax K v → MemoryCopyStmtSyntax b K (.assignLocal i v) K
  | declLocal {Γ : Ctx} {K : AliasEnv} (p : PrimTy) (x : Var) (v : Option (Val C Γ p)) :
      (∀ e ∈ v, FiniteMemoryValSyntax K e) →
      MemoryCopyStmtSyntax b K (.declLocal p x v) (.stable :: K)
  | rebindMem {Γ : Ctx} {K : AliasEnv} {R : RefTy} (i : Idx Γ (.mem R)) {r : MRhs C Γ R} :
      FiniteMemoryRhsSyntax b r → MemoryCopyStmtSyntax b K (.rebindMem i r) K
  | declMem {Γ : Ctx} {K : AliasEnv} (R : RefTy) (x : Var) (r : Option (MRhs C Γ R))
      (hd : (r.isSome || (Ty.ref R).defaultOkS) = true) (hm : (Ty.ref R).mapFree = true) :
      MemoryCopyInitSyntax b r → MemoryCopyStmtSyntax b K (.declMem R x r hd hm) (.stable :: K)
  | write {Γ : Ctx} {K : AliasEnv} {T : Ty} {l : MLoc C Γ T} {v : MSrc C Γ T} :
      FiniteMemoryWriteSyntax K l v → MemoryCopyStmtSyntax b K (.assignMem l v) K
  | deleteMem {Γ : Ctx} {K : AliasEnv} {T : Ty} {q : MPath C Γ T} (hd : T.defaultOkS = true) :
      MemoryCopyDeleteSyntax b K q → MemoryCopyStmtSyntax b K (.deleteMem q hd) K
  | opAssign {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (op : BinOp)
      (hop : op.hasCompoundAssign = true) (hp : p.isNumeric = true)
      {l : OpLoc C Γ p} {v : Val C Γ p} : FiniteMemoryTargetSyntax l → FiniteMemoryValSyntax K v →
      MemoryCopyStmtSyntax b K (.opAssign op hop hp l v) K
  | incDec {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (op : IncDec) (hp : p.isNumeric = true)
      {l : OpLoc C Γ p} : FiniteMemoryTargetSyntax l →
      MemoryCopyStmtSyntax b K (.incDec op hp l) K
  | assignIncDec {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (i : Idx Γ (.val p))
      (op : IncDec) (hp : p.isNumeric = true) {l : OpLoc C Γ p} (hs : l.recvSimple = true) :
      FiniteMemoryCaptureSyntax l → MemoryCopyStmtSyntax b K (.assignIncDec i op hp l hs) K
  | storageWrite {Γ : Ctx} {K : AliasEnv} {p : PrimTy} {l : Loc C Γ (.prim p)} {v : Val C Γ p} :
      CoreLocSyntax K false l → FiniteMemoryValSyntax K v →
      MemoryCopyStmtSyntax b K (.assign l (.val v)) K
  | arrayCopy {Γ : Ctx} {K : AliasEnv} {p : PrimTy}
      {dst : Loc C Γ (.array (.prim p))} {src : MPath C Γ (.array (.prim p))} :
      CoreLocSyntax K false dst → MemoryPointerSyntax src →
      MemoryCopyStmtSyntax b K (.assignFromMem dst src) (K.after true)
  | structCopy {Γ : Ctx} {K : AliasEnv} {s : Name}
      {dst : Loc C Γ (.struct s)} {src : MPath C Γ (.struct s)} :
      CoreLocSyntax K false dst → MemoryPointerSyntax src →
      PrimitiveFieldsSyntax (Semantics.structDef s) → Evm.static (.ref (.struct s)) = true →
      (Semantics.structDef s).length < Evm.W → MemoryCopyStmtSyntax b K (.assignFromMem dst src) K
  | require {Γ : Ctx} {K : AliasEnv} {c : Val C Γ .bool} :
      FiniteMemoryValSyntax K c → MemoryCopyStmtSyntax b K (.require c) K
  | revert {Γ : Ctx} (K : AliasEnv) : MemoryCopyStmtSyntax b K (.revert : Stmt C Γ Γ) K
  | block {Γ Δ : Ctx} {K L : AliasEnv} {body : Prog C Γ Δ} :
      MemoryCopyProgSyntax b K body L →
      MemoryCopyStmtSyntax b K (.block body) (AliasEnv.restrict Γ Δ L)
  | ite {Γ Γ₁ Γ₂ : Ctx} {K L M : AliasEnv} {c : Val C Γ .bool}
      {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} :
      FiniteMemoryValSyntax K c → MemoryCopyProgSyntax b K t L → MemoryCopyProgSyntax b K e M →
      MemoryCopyStmtSyntax b K (.ite c t e)
        ((AliasEnv.restrict Γ Γ₁ L).meet (AliasEnv.restrict Γ Γ₂ M))

inductive MemoryCopyProgSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : MemoryCopyProgSyntax b K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      MemoryCopyStmtSyntax b K s L → MemoryCopyProgSyntax b L body M →
      MemoryCopyProgSyntax b K (.cons s body) M
end

end Solidity.Backend.CompilerTotalWide.Structural
