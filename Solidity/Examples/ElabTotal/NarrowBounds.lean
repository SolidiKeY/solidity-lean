import Solidity.Syntax.Elab.NarrowBounds

/-! Producer checks for signed and unsigned narrow preprocessing and its height bounds. -/
namespace Solidity.Examples.ElabTotal.NarrowBounds
open ElabCallHeight ElabNarrowBounds
variable [FreshNames]

private def C0 : Contract := { vars := [] }
private def ctx (p : PrimTy) (n : Nat) : ECtx :=
  [("a", .val p n []), ("b", .val p n [])]
private def a : RawExpr := .name "a"
private def b : RawExpr := .name "b"
private def shown (r : Except String RawExpr) : String :=
  match r with
  | .ok e => e.toStr
  | .error m => "error: " ++ m
private def same (r : Except String RawExpr) (e : RawExpr) : Bool :=
  match r with
  | .ok out => reprStr out == reprStr e
  | .error _ => false

-- Checked arithmetic stays checked; wrapping unsigned arithmetic is truncated.
#guard same (narrowPure C0 false (ctx .uint 8) (.binop .add a b)) (.binop .add a b)
#guard same (narrowPure C0 true (ctx .uint 8) (.binop .addW a b))
  (.binop .mod (.binop .addW a b) (.num 256))
#guard same (narrowPure C0 false (ctx .int 8) (.binop .div a b)) (.binop .div a b)
#guard same (narrowPure C0 true (ctx .int 8) (.binop .div a b))
  (.call "int8" [.binop .div (.call "int" [a]) (.call "int" [b])])
#guard same (narrowPure C0 true (ctx .int 8) (.unop .neg a))
  (.call "int8" [.binop .subW (.num 0) (.call "uint" [a])])

-- The full-width quotient retains every duplicated occurrence of b.
private def fullQuotient : RawExpr :=
  let isM1 := RawExpr.binop .eqB b (.unop .neg (.num 1))
  .call "int" [.binop .mulW
    (.call "uint" [.binop .div a (.ternary isM1 (.unop .neg b) b)])
    (.ternary isM1 (.num (2 ^ 256 - 1)) (.num 1))]
#guard same (narrowPure C0 true (ctx .int 256) (.binop .div a b)) fullQuotient
#guard height fullQuotient == 8
#guard height (.binop .div a b) == 2

-- Calls and named arguments traverse nested operands.
#guard same (narrowPure C0 true (ctx .uint 8)
  (.named "f" ["x"] [.call "g" [.binop .addW a b]]))
  (.named "f" ["x"] [.call "g" [.binop .mod (.binop .addW a b) (.num 256)]])

-- Adjacent literal boundaries are accepted/refused by the unchanged producer.
#guard same (narrowPure C0 false (ctx .uint 8) (.binop .add a (.num 255)))
  (.binop .add a (.num 255))
#guard (shown (narrowPure C0 false (ctx .uint 8)
  (.binop .add a (.num 256)))).startsWith "error: 256 does not fit"
#guard same (narrowPure C0 false (ctx .int 8) (.binop .add a (.num 127)))
  (.binop .add a (.num 127))
#guard (shown (narrowPure C0 false (ctx .int 8)
  (.binop .add a (.num 128)))).startsWith "error: 128 does not fit"

-- Effectful signed quotient operands must not be duplicated.
#guard (shown (narrowPure C0 true (ctx .int 256)
  (.binop .div (.incDec .postInc a) b))).endsWith
  "inside `unchecked`: a signed quotient of an operand with an effect"
#guard same (narrowPure C0 false (ctx .int 256)
  (.binop .div (.incDec .postInc a) b)) (.binop .div (.incDec .postInc a) b)

private def mappingCtx : ECtx :=
  [("m", .alias (.mapping .uint (.prim .uint)) [("{}", 8)])]
#guard same (narrowPure C0 false mappingCtx (.index (.name "m") (.num 255)))
  (.index (.name "m") (.num 255))
#guard (shown (narrowPure C0 false mappingCtx
  (.index (.name "m") (.num 256)))).startsWith "error: 256 does not fit"

-- These forms are intentionally unchanged by narrowPure, even with refusing children.
private def refusing : RawExpr := .binop .add a (.num 256)
#guard same (narrowPure C0 false (ctx .uint 8) (.tuple [refusing])) (.tuple [refusing])
#guard same (narrowPure C0 false (ctx .uint 8) (.assign a refusing)) (.assign a refusing)
#guard same (narrowPure C0 false (ctx .uint 8) (.opAssign .add a refusing))
  (.opAssign .add a refusing)

/-- The published bound applies to any successful nested named-call preprocessing. -/
theorem named_bound (C : Contract) (unc : Bool) (Γ : ECtx)
    (f : String) (ns : List String) (es : List RawExpr) (out : RawExpr)
    (h : narrowPure C unc Γ (.named f ns es) = .ok out) :
    height out ≤ 11 * height (.named f ns es) :=
  narrowPure_height_le C unc Γ _ out h

-- The list export measures maximum height even when arguments are duplicated.
example (outs : List RawExpr)
    (h : [a, a].mapM (narrowPure C0 true (ctx .uint 8)) = .ok outs) :
    heights outs ≤ 11 := by
  simpa [heights, height, a, wrapOverhead] using
    narrowPure_heights_le C0 true (ctx .uint 8) [a, a] outs h

-- Q-NB-FRESH: producer outputs depend on the naming instance; bounds do not.
private def collisionCtx : ECtx :=
  [("tmp1", .val .uint 256 []),
   ("tmp01", .alias (.mapping .uint (.prim .uint)) [("[]", 8)])]
private def collision : RawExpr := .binop .addW
  (.index (.assign (.name "tmp01") (.name "tmp01")) (.num 0)) (.num 1)
private def customNames : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
#guard same (@narrowWrapNode C0 instFreshNames true collisionCtx collision)
  (.binop .mod collision (.num 256))
#guard same (@narrowWrapNode C0 customNames true collisionCtx collision) collision
#guard same (@narrowPure C0 instFreshNames true collisionCtx collision)
  (.binop .mod collision (.num 256))
#guard same (@narrowPure C0 customNames true collisionCtx collision) collision

example (out : RawExpr)
    (h : @narrowWrapNode C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ height collision + 10 :=
  @narrowWrapNode_height_le customNames C0 true collisionCtx collision out h

example (out : RawExpr)
    (h : @narrowPure C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ 11 * height collision :=
  @narrowPure_height_le customNames C0 true collisionCtx collision out h

-- The additive traversal interface accepts an arbitrary naming instance and
-- a local wrapper bound, independently of the unchanged default specialization.
example (C : Contract) (unc : Bool) (Γ : ECtx)
    (wrap : ∀ e out, narrowWrapNode C unc Γ e = .ok out → height out ≤ height e + 10)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ 11 * height e :=
  narrowPure_height_of_wrap_fresh C unc Γ wrap e out h

end Solidity.Examples.ElabTotal.NarrowBounds
