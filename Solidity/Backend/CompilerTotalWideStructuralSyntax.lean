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

/-- Source alias lifetime, independent of the compiler's fragment representation. -/
inductive AliasLife where
  | stable | indexed | unreadable deriving DecidableEq
/-- A free path cannot traverse an indexed alias; unreadable aliases are excluded. -/
inductive AliasReadable : Bool → AliasLife → Prop where
  | stable (free : Bool) : AliasReadable free .stable
  | indexed : AliasReadable false .indexed
/-- Shrinking storage invalidates indexed aliases, preserving the other lifetimes. -/
def AliasLife.afterShrink : AliasLife → AliasLife
  | .indexed => .unreadable
  | life => life

end Solidity.Backend.CompilerTotalWide.Structural
