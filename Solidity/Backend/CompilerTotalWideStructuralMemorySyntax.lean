import Solidity.Backend.CompilerTotalWideStructuralCoreSyntax

/-! Independent finite-memory operand domains. The legacy memory family has
narrower pointer and capture shapes than the object and reference-array families.
These definitions contain no compiler results or runtime-resource premises. -/
namespace Solidity.Backend.CompilerTotalWide.Structural

variable {C : Contract} {Γ : Ctx}

/-- Memory values extend core values, keeping storage indices in the core grammar. -/
inductive FiniteMemoryValSyntax (K : AliasEnv) : {p : PrimTy} → Val C Γ p → Prop where
  | core {p : PrimTy} {v : Val C Γ p} : CoreValSyntax K v → FiniteMemoryValSyntax K v
  | readArray {p : PrimTy} {b : MPath C Γ (.array (.prim p))} {i : Val C Γ .uint} :
      MemoryPointerSyntax b → FiniteMemoryValSyntax K i →
      FiniteMemoryValSyntax K (.readMem (.index .dyn b i))
  | length {p q : PrimTy} {b : MPath C Γ (.array (.prim q))} (hp : p = .uint) :
      MemoryPointerSyntax b → FiniteMemoryValSyntax K (.mlen b hp)
  | field {s : Name} {p : PrimTy} {b : MPath C Γ (.ref (.struct s))} (f : Name)
      (hf : C.fieldType s f = some (.prim p)) :
      MemoryPointerSyntax b → FiniteMemoryValSyntax K (.readMem (.field b f hf))
  | binop {p q : PrimTy} (op : BinOp) (ha : op.accepts p = true) (hr : op.ret p = q)
      {a b : Val C Γ p} : FiniteMemoryValSyntax K a → FiniteMemoryValSyntax K b →
      FiniteMemoryValSyntax K (.binop op ha hr a b)
  | unop {p q : PrimTy} (op : UnOp) (ha : op.accepts p = true) (hr : op.ret p = q)
      {a : Val C Γ p} : FiniteMemoryValSyntax K a → FiniteMemoryValSyntax K (.unop op ha hr a)
  | ternary {p : PrimTy} {c : Val C Γ .bool} {a b : Val C Γ p} :
      FiniteMemoryValSyntax K c → FiniteMemoryValSyntax K a → FiniteMemoryValSyntax K b →
      FiniteMemoryValSyntax K (.ternary c a b)

/-- Compound/increment targets: scalar locals and supported memory locations only. -/
inductive FiniteMemoryTargetSyntax : {p : PrimTy} → OpLoc C Γ p → Prop where
  | local {p : PrimTy} (i : Idx Γ (.val p)) : FiniteMemoryTargetSyntax (.local i)
  | array {p : PrimTy} {b : MPath C Γ (.array (.prim p))} {i : Simple C Γ .uint} :
      MemoryPointerSyntax b → SimpleSyntax i → FiniteMemoryTargetSyntax (.mindex .dyn b i)
  | field {s : Name} {p : PrimTy} {b : MPath C Γ (.ref (.struct s))} (f : Name)
      (hf : C.fieldType s f = some (.prim p)) :
      MemoryPointerSyntax b → FiniteMemoryTargetSyntax (.mfield b f hf)

/-- Captured increments additionally require a memory receiver to be a local variable. -/
inductive FiniteMemoryCaptureSyntax : {p : PrimTy} → OpLoc C Γ p → Prop where
  | local {p : PrimTy} (i : Idx Γ (.val p)) : FiniteMemoryCaptureSyntax (.local i)
  | array {p : PrimTy} (b : Idx Γ (.mem (.array (.prim p))))
      (hm : (Ty.ref (.array (.prim p))).mapFree = true) {i : Simple C Γ .uint} :
      SimpleSyntax i → FiniteMemoryCaptureSyntax (.mindex .dyn (.var b hm) i)
  | field {s : Name} {p : PrimTy} (b : Idx Γ (.mem (.struct s)))
      (hm : (Ty.ref (.struct s)).mapFree = true) (f : Name)
      (hf : C.fieldType s f = some (.prim p)) :
      FiniteMemoryCaptureSyntax (.mfield (.var b hm) f hf)

end Solidity.Backend.CompilerTotalWide.Structural
