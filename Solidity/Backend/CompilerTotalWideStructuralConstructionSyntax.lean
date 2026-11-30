import Solidity.Backend.CompilerTotalWideStructuralObjectSyntax

/-! Independent construction shapes, preserving literal-zero allocation and the
reference-default selector's distinct type language. No builder certificate is a premise. -/
namespace Solidity.Backend.CompilerTotalWide.Structural

inductive PrimitiveFieldsSyntax : List (Name × Ty) → Prop where
  | nil : PrimitiveFieldsSyntax []
  | cons (f : Name) (p : PrimTy) {fs : List (Name × Ty)} :
      PrimitiveFieldsSyntax fs → PrimitiveFieldsSyntax ((f, .prim p) :: fs)

inductive ConstructionDefaultSyntax : RefTy → Prop where
  | array (E : Ty) : ConstructionDefaultSyntax (.array E)
  | struct (s : Name) : PrimitiveFieldsSyntax (Semantics.structDef s) → ConstructionDefaultSyntax (.struct s)
  | fixedPrimitive (p : PrimTy) (n : Nat) : ConstructionDefaultSyntax (.fixed (.prim p) n)
  | fixedReference {R : RefTy} (n : Nat) : ConstructionDefaultSyntax R →
      ConstructionDefaultSyntax (.fixed (.ref R) n)

variable {C : Contract} {Γ : Ctx}

/-- Source allocation shapes; a literal zero needs no element default. -/
inductive ConstructionNewSyntax : {E : Ty} → Simple C Γ .uint → Prop where
  | primitive (p : PrimTy) {n : Simple C Γ .uint} : SimpleSyntax n → ConstructionNewSyntax (E := .prim p) n
  | nested (E : Ty) {n : Simple C Γ .uint} : SimpleSyntax n → ConstructionNewSyntax (E := .array E) n
  | empty (E : Ty) : ConstructionNewSyntax (E := E) (.lit 0 rfl : Simple C Γ .uint)
  | reference (R : RefTy) {n : Simple C Γ .uint} : SimpleSyntax n → ConstructionDefaultSyntax R →
      ConstructionNewSyntax (E := .ref R) n

inductive ConstructionStmtSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | object {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ} :
      ObjectStmtSyntax K s L → ConstructionStmtSyntax b K s L
  | emptyArray {Γ : Ctx} {K : AliasEnv} (E : Ty) (x : Var)
      (hd : (Ty.ref (.array E)).defaultOkS = true) (hm : (Ty.ref (.array E)).mapFree = true) :
      0 < b → ConstructionStmtSyntax b K
        (.declMem (.array E) x none hd hm : Stmt C Γ (.mem (.array E) :: Γ)) (.stable :: K)
  | defaultRef {Γ : Ctx} {K : AliasEnv} (R : RefTy) (x : Var)
      (hd : (Ty.ref R).defaultOkS = true) (hm : (Ty.ref R).mapFree = true) :
      0 < b → ConstructionDefaultSyntax R → ConstructionStmtSyntax b K
        (.declMem R x none hd hm : Stmt C Γ (.mem R :: Γ)) (.stable :: K)
  | declareArray {Γ : Ctx} {K : AliasEnv} (E : Ty) (x : Var) {n : Simple C Γ .uint}
      (hn : (RefTy.array E).newArrOk = true) (hm : (Ty.ref (.array E)).mapFree = true) :
      0 < b → ConstructionNewSyntax (E := E) n → ConstructionStmtSyntax b K
        (.declMem (.array E) x (some (.newArr n hn)) rfl hm) (.stable :: K)
  | rebindArray {Γ : Ctx} {K : AliasEnv} {E : Ty} (i : Idx Γ (.mem (.array E)))
      {n : Simple C Γ .uint} (hn : (RefTy.array E).newArrOk = true) :
      0 < b → ConstructionNewSyntax (E := E) n →
      ConstructionStmtSyntax b K (.rebindMem i (.newArr n hn)) K

inductive ConstructionProgSyntax (b : Nat) :
    {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : ConstructionProgSyntax b K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      ConstructionStmtSyntax b K s L → ConstructionProgSyntax b L body M →
      ConstructionProgSyntax b K (.cons s body) M

end Solidity.Backend.CompilerTotalWide.Structural
