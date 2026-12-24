import Solidity.Correctness.Elab.KnotStable.HoistCallAssembly

/-!
# Inequalities for the Hoist arm at built-in calls

`BuiltinBounds R p` lists what a potential `p` owes the routes covered so far
(`#array`, byte literals, hashes) and the structural traversal of their
arguments: a strict decrease to every re-issued expression (`Request`) and to
every generated statement (`Generated`). Both relations are raw syntax; the
only parameter is `R e e'`, the raw expressions `e'` admitted as hoisted
values of `e`. This defines no `rankV3` and proves no part of
`Solidity.Goals.elabKernelTotal`; the call tail, encodings, decoding, slices
and the early built-ins are not covered.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabCaptureProof

/-- A syntax potential, the second component of `ElabV3.weightedRank`. -/
abbrev Potential := ElabV2.Call → ElabScope → Nat

/-- The operands an expression's hoisting may traverse. -/
def operands : RawExpr → List RawExpr
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a | .assign _ a => [a]
  | .index a b | .binop _ a b => [a, b]
  | .ternary a b c | .modular _ a b c => [a, b, c]
  | .call _ args => args
  | _ => []

/-- Expressions hoisted again while `e` is hoisted: operands, a named call with
any list of its arguments and zero defaults (production takes one per member), and `ecrecover`'s encoded input. -/
inductive Request : RawExpr → RawExpr → Prop
  | operand {e a : RawExpr} (h : a ∈ operands e) : Request e a
  | named (f : String) (ns : List String) (args args' : List RawExpr)
      (h : ∀ a ∈ args', a ∈ args ∨ a = .num 0) : Request (.named f ns args) (.call f args')
  | ecrecover (args : List RawExpr) :
      Request (.call "ecrecover" args) (.call "abi.encode" args)

/-- Statements elaborated while `e` is hoisted, by source family. -/
inductive Generated (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | power {a b x y : RawExpr} {ss : List RawStmt} {s : RawStmt} (hx : CaptureAtom x)
      (hy : CaptureAtom y) (body : PowerBody x y ss) (hs : s ∈ ss) :
      Generated R (.binop .pow a b) s
  | shortLeft {op : BinOp} {a a' : RawExpr} (b : RawExpr) (x : String)
      (short : op.shortCircuits = true) (h : R a a') :
      Generated R (.binop op a b) (.decl (.named "bool") x (some a'))
  | shortRight {op : BinOp} (a b : RawExpr) (x : String) (short : op.shortCircuits = true) :
      Generated R (.binop op a b) (.ite (if op == .and then .name x else .unop .not (.name x))
        [.assign (.name x) b] [])
  | conditional {c c' a b : RawExpr} {ss : List RawStmt} {s : RawStmt} (h : R c c')
      (body : ConditionalBody c' a b ss) (hs : s ∈ ss) : Generated R (.ternary c a b) s
  | assign {r r' v : RawExpr} (l : RawExpr) (h : R r r') (held : v = r' ∨ CaptureAtom v) :
      Generated R (.assign l r) (.assign l v)
  | opAssign (op : BinOp) (l r : RawExpr) : Generated R (.opAssign op l r) (.opAssign op l r)
  | array {T : RawTy} {args : List RawExpr} {x : String} {s : RawStmt}
      (hs : s ∈ inlineArrayBody T args x) : Generated R (.call "#array" args) s
  | bytes {f x : String} {args : List RawExpr} {bs : List Nat} {s : RawStmt}
      (literal : (RawExpr.call f args).bytesLit? = some bs) (hs : s ∈ bytesLiteralBody bs x) :
      Generated R (.call f args) s
  | hashBytes (kind : HashKind) {a a' : RawExpr} (x : String) (h : R a a') :
      Generated R (.call kind.toStr [a]) (.declMemory (.named "bytes") x (some a'))
  | recoverBytes {args : List RawExpr} {a' : RawExpr} (x : String)
      (h : R (.call "abi.encode" args) a') :
      Generated R (.call "ecrecover" args) (.declMemory (.named "bytes") x (some a'))
  | hashWord (kind : HashKind) (args : List RawExpr) (T x b g : String) :
      Generated R (.call kind.toStr args) (.decl (.named T) x (some (.field (.name b) g)))

/-- The strict inequalities a potential owes the covered routes, in one scope. -/
structure BuiltinBounds (R : RawExpr → RawExpr → Prop) (p : Potential) : Prop where
  request : ∀ sc e a, Request e a → p (.hoist a) sc < p (.hoist e) sc
  statement : ∀ sc e s, Generated R e s → p (.stmt s) sc < p (.hoist e) sc

/-- Every hoisted value of the knot is admitted by `R`. Trivial where `R` is
always true, which gives the statements for an arbitrary knot. -/
def OutputsWithin {C : Contract} [FreshNames] (R : RawExpr → RawExpr → Prop)
    (k : DecodeKnot C) : Prop :=
  ∀ e sc v, Out sc ((callBodyRec C k).hoist e) v → R e v.2

end Solidity.ElabAgree.HoistBuiltinDecreases
