import Solidity.Backend.CompilerTotalWideStructuralCoreSyntax

/-! Independent object-family syntax. Both array layouts are supported, but
pointer/read indices remain core values and statements do not recurse into scopes. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {Γ : Ctx}

inductive ObjectPointerSyntax (K : AliasEnv) : {R : RefTy} → MPath C Γ (.ref R) → Prop where
  | local {R : RefTy} (i : Idx Γ (.mem R)) (hm : (Ty.ref R).mapFree = true) :
      ObjectPointerSyntax K (.var i hm)
  | field {s f : Name} {R : RefTy} {q : MPath C Γ (.ref (.struct s))}
      (hf : C.fieldType s f = some (.ref R)) : ObjectPointerSyntax K q →
      ObjectPointerSyntax K (.loc (.field q f hf))
  | index {A R : RefTy} (a : ArrTy A (.ref R)) {q : MPath C Γ (.ref A)} {i : Val C Γ .uint} :
      ObjectPointerSyntax K q → CoreValSyntax K i → ObjectPointerSyntax K (.loc (.index a q i))

inductive ObjectValSyntax (K : AliasEnv) : {p : PrimTy} → Val C Γ p → Prop where
  | core {p : PrimTy} {v : Val C Γ p} : CoreValSyntax K v → ObjectValSyntax K v
  | read {A : RefTy} {p : PrimTy} (a : ArrTy A (.prim p))
      {q : MPath C Γ (.ref A)} {i : Val C Γ .uint} :
      ObjectPointerSyntax K q → CoreValSyntax K i → ObjectValSyntax K (.readMem (.index a q i))
  | field {s f : Name} {p : PrimTy} {q : MPath C Γ (.ref (.struct s))}
      (hf : C.fieldType s f = some (.prim p)) : ObjectPointerSyntax K q →
      ObjectValSyntax K (.readMem (.field q f hf))
  | length {p : PrimTy} {E : Ty} {q : MPath C Γ (.array E)} (hp : p = .uint) :
      ObjectPointerSyntax K q → ObjectValSyntax K (.mlen q hp)
  | binop {p q : PrimTy} (op : BinOp) (ha : op.accepts p = true) (hr : op.ret p = q)
      {a b : Val C Γ p} : ObjectValSyntax K a → ObjectValSyntax K b →
      ObjectValSyntax K (.binop op ha hr a b)
  | unop {p q : PrimTy} (op : UnOp) (ha : op.accepts p = true) (hr : op.ret p = q)
      {a : Val C Γ p} : ObjectValSyntax K a → ObjectValSyntax K (.unop op ha hr a)
  | ternary {p : PrimTy} {c : Val C Γ .bool} {a b : Val C Γ p} :
      ObjectValSyntax K c → ObjectValSyntax K a → ObjectValSyntax K b →
      ObjectValSyntax K (.ternary c a b)

inductive ObjectSourceSyntax (K : AliasEnv) : {T : Ty} → MSrc C Γ T → Prop where
  | val {p : PrimTy} {v : Val C Γ p} : ObjectValSyntax K v → ObjectSourceSyntax K (.val v)
  | ref {R : RefTy} {q : MPath C Γ (.ref R)} : ObjectPointerSyntax K q → ObjectSourceSyntax K (.ref q)

inductive ObjectStmtSyntax : {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | rebind {Γ : Ctx} {K : AliasEnv} {R : RefTy} (i : Idx Γ (.mem R)) {q : MPath C Γ (.ref R)} :
      ObjectPointerSyntax K q → ObjectStmtSyntax K (.rebindMem i (.alias q)) K
  | alias {Γ : Ctx} {K : AliasEnv} (R : RefTy) (x : Var) {q : MPath C Γ (.ref R)}
      (hm : (Ty.ref R).mapFree = true) : ObjectPointerSyntax K q →
      ObjectStmtSyntax K (.declMem R x (some (.alias q)) rfl hm) (.stable :: K)
  | write {Γ : Ctx} {K : AliasEnv} {A : RefTy} {T : Ty} (a : ArrTy A T)
      {q : MPath C Γ (.ref A)} {v : MSrc C Γ T} {i : Val C Γ .uint} :
      ObjectPointerSyntax K q → ObjectSourceSyntax K v → CoreValSyntax K i →
      ObjectStmtSyntax K (.assignMem (.index a q i) v) K
  | field {Γ : Ctx} {K : AliasEnv} {s f : Name} {p : PrimTy}
      {q : MPath C Γ (.ref (.struct s))} (hf : C.fieldType s f = some (.prim p)) {v : Val C Γ p} :
      ObjectPointerSyntax K q → ObjectValSyntax K v →
      ObjectStmtSyntax K (.assignMem (.field q f hf) (.val v)) K
  | assign {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (i : Idx Γ (.val p)) {v : Val C Γ p} :
      ObjectValSyntax K v → ObjectStmtSyntax K (.assignLocal i v) K
  | declare {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (x : Var) {v : Val C Γ p} :
      ObjectValSyntax K v → ObjectStmtSyntax K (.declLocal p x (some v)) (.stable :: K)

inductive ObjectProgSyntax : {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : ObjectProgSyntax K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      ObjectStmtSyntax K s L → ObjectProgSyntax L body M → ObjectProgSyntax K (.cons s body) M

end Solidity.Backend.CompilerTotalWide.Structural
