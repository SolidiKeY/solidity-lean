import Solidity.Backend.CompilerTotalWideStructuralCoreSyntax

/-! Independent dynamic reference-array domain; no core-statement fallback. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {Γ : Ctx}

inductive ReferencePointerSyntax (K : AliasEnv) : {R : RefTy} → MPath C Γ (.ref R) → Prop where
  | local {R : RefTy} (i : Idx Γ (.mem R)) (hm : (Ty.ref R).mapFree = true) :
      ReferencePointerSyntax K (.var i hm)
  | field {s f : Name} {R : RefTy} {q : MPath C Γ (.ref (.struct s))}
      (hf : C.fieldType s f = some (.ref R)) : ReferencePointerSyntax K q →
      ReferencePointerSyntax K (.loc (.field q f hf))
  | index {R : RefTy} {q : MPath C Γ (.array (.ref R))} {i : Val C Γ .uint} :
      ReferencePointerSyntax K q → CoreValSyntax K i → ReferencePointerSyntax K (.loc (.index .dyn q i))

inductive ReferenceArrayStmtSyntax : {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → Prop where
  | rebind {Γ : Ctx} {K : AliasEnv} {R : RefTy} (i : Idx Γ (.mem R)) {q : MPath C Γ (.ref R)} :
      ReferencePointerSyntax K q → ReferenceArrayStmtSyntax K (.rebindMem i (.alias q)) K
  | reference {Γ : Ctx} {K : AliasEnv} {R : RefTy} {q : MPath C Γ (.array (.ref R))}
      {v : MPath C Γ (.ref R)} {i : Val C Γ .uint} :
      ReferencePointerSyntax K q → ReferencePointerSyntax K v → CoreValSyntax K i →
      ReferenceArrayStmtSyntax K (.assignMem (.index .dyn q i) (.ref v)) K
  | primitive {Γ : Ctx} {K : AliasEnv} {p : PrimTy} {q : MPath C Γ (.array (.prim p))}
      {v : Val C Γ p} {i : Val C Γ .uint} :
      ReferencePointerSyntax K q → CoreValSyntax K v → CoreValSyntax K i →
      ReferenceArrayStmtSyntax K (.assignMem (.index .dyn q i) (.val v)) K

inductive ReferenceArrayProgSyntax : {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : ReferenceArrayProgSyntax K (.nil : Prog C Γ Γ) K
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ} :
      ReferenceArrayStmtSyntax K s L → ReferenceArrayProgSyntax L body M →
      ReferenceArrayProgSyntax K (.cons s body) M

end Solidity.Backend.CompilerTotalWide.Structural
