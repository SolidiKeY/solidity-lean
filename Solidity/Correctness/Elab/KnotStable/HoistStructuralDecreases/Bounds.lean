import Solidity.Correctness.Elab.PowerBody
import Solidity.Correctness.Elab.KnotStable.HoistBranchConditional

/-! The raw-syntax side of the structural Hoist branch: which operands it
hoists, which expressions it returns, which statements it generates, and the
inequalities a potential owes for them. No knot or reached state occurs here. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabCaptureProof HoistBranchConditional

/-- The subexpressions a structural arm may hoist itself. The others (a target, a
call's arguments) are left to the generated statement or to the call's entry. -/
def operands : RawExpr → List RawExpr
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => [a]
  | .index a b | .binop _ a b => [a, b]
  | .ternary c a b | .modular _ c a b => [c, a, b]
  | .assign _ r => [r]
  | _ => []

/-- The ordinary call an accepted named-argument expression becomes. -/
inductive NamedCall (C : Contract) : RawExpr → RawExpr → Prop
  | intro {f : String} {ns : List String} {args : List RawExpr}
      (length : ns.length = ((C.structFields f).map (·.1)).length)
      (members : ((C.structFields f).map (·.1)).all ns.contains = true) :
      NamedCall C (.named f ns args)
        (.call f (((C.structFields f).map (·.1)).map fun g =>
          (lookupBy g (ns.zip args)).getD (.num 0)))

/-- `Hoisted C R e v`: `v` is a value expression the traversal of `e` may
return, when `R` relates each ordinary call to the expressions returned for it.
An overapproximation: operands may stay as written, and captures are atoms. -/
inductive Hoisted (C : Contract) (R : RawExpr → RawExpr → Prop) : RawExpr → RawExpr → Prop
  | refl (e) : Hoisted C R e e
  | atom {e v} : CaptureAtom v → Hoisted C R e v
  | call {f args v} : R (.call f args) v → Hoisted C R (.call f args) v
  | named {e c v} : NamedCall C e c → R c v → Hoisted C R e v
  | field {a a' f} : Hoisted C R a a' → Hoisted C R (.field a f) (.field a' f)
  | unop {op a a'} : Hoisted C R a a' → Hoisted C R (.unop op a) (.unop op a')
  | index {a a' b b'} : Hoisted C R a a' → Hoisted C R b b' →
      Hoisted C R (.index a b) (.index a' b')
  | binop {op a a' b b'} : Hoisted C R a a' → Hoisted C R b b' →
      Hoisted C R (.binop op a b) (.binop op a' b')
  | ternary {c c' a b} : Hoisted C R c c' → Hoisted C R (.ternary c a b) (.ternary c' a b)
  | modular {op a b c x y z a' b' c'} : x ∈ [a, b, c] → y ∈ [a, b, c] → z ∈ [a, b, c] →
      Hoisted C R x a' → Hoisted C R y b' → Hoisted C R z c' →
      Hoisted C R (.modular op a b c) (.modular op a' b' c')
  | opAssign {op l r} : Hoisted C R (.opAssign op l r) l

/-- `Generated C R e s`: a structural arm at `e` may elaborate the statement `s`.
Only a disjunction's or conjunction's left operand and a condition enter as the
traversal returned them; every other hoisted operand is captured first. An
overapproximation: a short circuit generates nothing when its right operand has
no effect, and a ternary's type `T` is arbitrary, so a potential meeting
`StructuralBounds` cannot charge for type syntax. -/
inductive Generated (C : Contract) (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | power {a b a' b' ss s} : CaptureAtom a' → CaptureAtom b' → PowerBody a' b' ss → s ∈ ss →
      Generated C R (.binop .pow a b) s
  | shortCircuit {op a b a' x s} : op.shortCircuits = true → Hoisted C R a a' →
      s ∈ shortCircuitBody op a' b x → Generated C R (.binop op a b) s
  | ternaryValue (c a b T x) : Generated C R (.ternary c a b) (.decl T x none)
  | ternaryMemory (c a b T x) : Generated C R (.ternary c a b) (.declMemory T x none)
  | ternaryIf {c c' a b x} : Hoisted C R c c' → Generated C R (.ternary c a b)
      (.ite c' [.assign (.name x) a] [.assign (.name x) b])
  | assign {l r v} : CaptureAtom v → Generated C R (.assign l r) (.assign l v)
  | opAssign {op l r} : l.hasIncDec = false → Generated C R (.opAssign op l r) (.opAssign op l r)

/-- The inequalities the structural Hoist branch needs of a potential `p` at the
one scope the traversal keeps. `operand` also covers a nested call, whose own
entry is not bounded here; `R` says which expressions calls may return. -/
structure StructuralBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : ElabV2.Call → ElabScope → Nat) (sc : ElabScope) : Prop where
  operand : ∀ e, ∀ a ∈ operands e, p (.hoist a) sc < p (.hoist e) sc
  named : ∀ e c, NamedCall C e c → p (.hoist c) sc < p (.hoist e) sc
  generated : ∀ e s, Generated C R e s → p (.stmt s) sc < p (.hoist e) sc

end Solidity.ElabAgree.HoistStructuralDecreases
