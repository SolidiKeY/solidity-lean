import Solidity.Backend.CompilerTotalWideStructuralMemorySyntax

/-! Independent allocation, copy, write and deletion shapes for finite memory.
The positive-base checks below are the allocator's existing admission guards;
no capacity, frame-size or static-refusal premise is added. -/
namespace Solidity.Backend.CompilerTotalWide.Structural

mutual
/-- Finite defaults traverse struct fields, but never fixed/reference arrays or mappings. -/
inductive FiniteDefaultSyntax : Ty → Prop where
  | prim (p : PrimTy) : FiniteDefaultSyntax (.prim p)
  | array (p : PrimTy) : FiniteDefaultSyntax (.array (.prim p))
  | struct (s : Name) : FiniteDefaultFieldsSyntax (Semantics.structDef s) →
      FiniteDefaultSyntax (.ref (.struct s))
inductive FiniteDefaultFieldsSyntax : List (Name × Ty) → Prop where
  | nil : FiniteDefaultFieldsSyntax []
  | cons (f : Name) {T : Ty} {fs : List (Name × Ty)} :
      FiniteDefaultSyntax T → FiniteDefaultFieldsSyntax fs → FiniteDefaultFieldsSyntax ((f, T) :: fs)
end

/-- Root-struct copies check every actual field lookup and its word offset. -/
inductive FiniteCopyFieldsSyntax (C : Contract) (s : Name) : List (Name × Ty) → Prop where
  | nil : FiniteCopyFieldsSyntax C s []
  | cons (f : Name) (p : PrimTy) {fs : List (Name × Ty)} :
      C.fieldType s f = some (.prim p) → Evm.offset s f < Evm.W →
      FiniteCopyFieldsSyntax C s fs → FiniteCopyFieldsSyntax C s ((f, .prim p) :: fs)

variable {C : Contract} {Γ : Ctx}

/-- Explicit alias/new/copy initializers supported by this family. -/
inductive FiniteMemoryRhsSyntax (b : Nat) : {R : RefTy} → MRhs C Γ R → Prop where
  | alias {R : RefTy} {q : MPath C Γ (.ref R)} :
      MemoryPointerSyntax q → FiniteMemoryRhsSyntax b (.alias q)
  | newArray (p : PrimTy) {n : Simple C Γ .uint} (hn : (RefTy.array (.prim p)).newArrOk = true) :
      0 < b → SimpleSyntax n → FiniteMemoryRhsSyntax b (.newArr n hn)
  | copyStruct {s : Name} (root : Name) (hr : C.rootType root = some (.ref (.struct s)))
      (hm : (Ty.ref (.struct s)).mapFree = true) :
      0 < b → FiniteCopyFieldsSyntax C s (Semantics.structDef s) →
      FiniteMemoryRhsSyntax b (.copy (.loc (.root root hr)) hm)

/-- Default declarations are supported only for primitive arrays and finite structs. -/
inductive FiniteMemoryInitSyntax (b : Nat) : {R : RefTy} → Option (MRhs C Γ R) → Prop where
  | explicit {R : RefTy} {r : MRhs C Γ R} :
      FiniteMemoryRhsSyntax b r → FiniteMemoryInitSyntax b (some r)
  | array (p : PrimTy) : 0 < b → FiniteMemoryInitSyntax b (none : Option (MRhs C Γ (.array (.prim p))))
  | struct (s : Name) : 0 < b → FiniteDefaultSyntax (.ref (.struct s)) →
      FiniteMemoryInitSyntax b (none : Option (MRhs C Γ (.struct s)))

/-- Memory stores: primitive array elements and primitive/reference struct fields. -/
inductive FiniteMemoryWriteSyntax (K : AliasEnv) : {T : Ty} → MLoc C Γ T → MSrc C Γ T → Prop where
  | array {p : PrimTy} {q : MPath C Γ (.array (.prim p))} {i : Val C Γ .uint} {v : Val C Γ p} :
      MemoryPointerSyntax q → FiniteMemoryValSyntax K i → FiniteMemoryValSyntax K v →
      FiniteMemoryWriteSyntax K (.index .dyn q i) (.val v)
  | field {s : Name} {p : PrimTy} {q : MPath C Γ (.ref (.struct s))} (f : Name)
      (hf : C.fieldType s f = some (.prim p)) {v : Val C Γ p} :
      MemoryPointerSyntax q → FiniteMemoryValSyntax K v →
      FiniteMemoryWriteSyntax K (.field q f hf) (.val v)
  | reference {s : Name} {R : RefTy} {q : MPath C Γ (.ref (.struct s))}
      {v : MPath C Γ (.ref R)} (f : Name) (hf : C.fieldType s f = some (.ref R)) :
      MemoryPointerSyntax q → MemoryPointerSyntax v → FiniteMemoryWriteSyntax K (.field q f hf) (.ref v)

/-- Memory deletion retains alias knowledge; reference deletion may allocate a default. -/
inductive FiniteMemoryDeleteSyntax (b : Nat) (K : AliasEnv) : {T : Ty} → MPath C Γ T → Prop where
  | element {p : PrimTy} {q : MPath C Γ (.array (.prim p))} {i : Val C Γ .uint} :
      MemoryPointerSyntax q → FiniteMemoryValSyntax K i →
      FiniteMemoryDeleteSyntax b K (.loc (.index .dyn q i))
  | field {s : Name} {p : PrimTy} {q : MPath C Γ (.ref (.struct s))} (f : Name)
      (hf : C.fieldType s f = some (.prim p)) : MemoryPointerSyntax q →
      FiniteMemoryDeleteSyntax b K (.loc (.field q f hf))
  | array {p : PrimTy} {q : MPath C Γ (.array (.prim p))} :
      0 < b → MemoryPointerSyntax q → FiniteMemoryDeleteSyntax b K q
  | struct {s : Name} {q : MPath C Γ (.ref (.struct s))} :
      0 < b → FiniteDefaultSyntax (.ref (.struct s)) → MemoryPointerSyntax q →
      FiniteMemoryDeleteSyntax b K q

end Solidity.Backend.CompilerTotalWide.Structural
