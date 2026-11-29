import Solidity.Syntax.Scoped

/-! Source-only leaf grammars for structural compiler totality.
These definitions carry no emitted code, compiler result, machine state or
resource premise. Recognition proofs follow only after the new goal is stated. -/
namespace Solidity.Backend.CompilerTotalWide.Structural

variable {C : Contract} {Γ : Ctx}

/-- Simple source values, retaining the existing environment-read boundary. -/
inductive SimpleSyntax : {p : PrimTy} → Simple C Γ p → Prop where
  | lit {p : PrimTy} (n : Int) (h : p.inRange n = true) : SimpleSyntax (.lit n h)
  | bool (v : Bool) : SimpleSyntax (.bool v)
  | local {p : PrimTy} (i : Idx Γ (.val p)) : SimpleSyntax (.local i)
  | env {p : PrimTy} (k : EnvKey) (hp : p = .uint) (hk : k ≠ .selfBalance) :
      SimpleSyntax (.env k hp)

/-- Reference-valued memory paths through locals and struct fields.
Array-element paths require separate grammars in the families supporting them. -/
inductive MemoryPointerSyntax : {R : RefTy} → MPath C Γ (.ref R) → Prop where
  | local {R : RefTy} (i : Idx Γ (.mem R)) (hm : (Ty.ref R).mapFree = true) :
      MemoryPointerSyntax (.var i hm)
  | field {s f : Name} {R : RefTy} (parent : MPath C Γ (.ref (.struct s)))
      (hf : C.fieldType s f = some (.ref R)) (hp : MemoryPointerSyntax parent) :
      MemoryPointerSyntax (.loc (.field parent f hf))

/-- A stable path, an array-indexed path, or an unset/invalidated alias. -/
inductive AliasLife where
  | stable | indexed | unreadable
  deriving DecidableEq, Repr

end Solidity.Backend.CompilerTotalWide.Structural
