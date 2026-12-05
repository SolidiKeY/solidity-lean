import Solidity.Syntax.Elab.NarrowPreprocessingCompat

/-! Controls for the default-shape narrow bounds at custom and default fresh names. -/
namespace Solidity.Examples.ElabTotal.NarrowPreprocessingCompat
open ElabCallHeight ElabNarrowBounds ElabNarrowCompat

private def C0 : Contract := { vars := [] }
private def same [FreshNames] (r : Except String RawExpr) (e : RawExpr) : Bool :=
  match r with
  | .ok out => reprStr out == reprStr e
  | .error _ => false

-- `tmp1` is a fresh name under the custom prefixes and a user name by default,
-- so the two instances type the operand differently and produce different outputs.
private def collisionCtx : ECtx :=
  [("tmp1", .val .uint 256 []),
   ("tmp01", .alias (.mapping .uint (.prim .uint)) [("[]", 8)])]
private def collision : RawExpr := .binop .addW
  (.index (.assign (.name "tmp01") (.name "tmp01")) (.num 0)) (.num 1)
private def customNames : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
private def wrapped : RawExpr := .binop .mod collision (.num 256)

#guard same (@narrowPure C0 instFreshNames true collisionCtx collision) wrapped
#guard same (@narrowPure C0 customNames true collisionCtx collision) collision
#guard height wrapped ≤ 11 * height collision
#guard height wrapped ≠ height collision

-- Custom prefixes: the default-shape bounds hold although the output differs.
example (out : RawExpr)
    (h : @narrowWrapNode C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ height collision + 10 :=
  @narrowWrapNode_height_any customNames C0 true collisionCtx collision out h

example (out : RawExpr)
    (h : @narrowPure C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ 11 * height collision :=
  @narrowPure_height_any customNames C0 true collisionCtx collision out h

example (outs : List RawExpr)
    (h : [collision, collision].mapM (@narrowPure C0 customNames true collisionCtx) = .ok outs) :
    heights outs ≤ 11 * heights [collision, collision] :=
  @narrowPure_heights_any customNames C0 true collisionCtx _ outs h

-- A consumer premise in the default ten-level shape, discharged at custom names.
example : ∀ e out, @narrowWrapNode C0 customNames false collisionCtx e = .ok out →
    height out ≤ height e + 10 :=
  @narrowWrapNode_height_any customNames C0 false collisionCtx

-- A smaller wrapper overhead also lifts to the eleven-fold bound.
example (wrap : ∀ e out, @narrowWrapNode C0 customNames true collisionCtx e = .ok out →
      height out ≤ height e + 3) (out : RawExpr)
    (h : @narrowPure C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ 11 * height collision :=
  @narrowPure_height_of_wrap_le customNames C0 true collisionCtx 3 (by decide) wrap _ out h

-- Default instance: the arbitrary-name lemmas have exactly the default results' statements.
example : @narrowWrapNode_height_any instFreshNames = @ElabCallHeight.narrowWrapNode_height := rfl
example : @narrowPure_height_any instFreshNames = @ElabCallHeight.narrowPure_height := rfl

example (out : RawExpr)
    (h : @narrowPure C0 instFreshNames true collisionCtx collision = .ok out) :
    height out ≤ 11 * height collision :=
  @narrowPure_height_any instFreshNames C0 true collisionCtx collision out h

-- The constants agree with the `wrapOverhead` exports.
example : wrapOverhead + 1 = 11 := wrapFactor_eq

end Solidity.Examples.ElabTotal.NarrowPreprocessingCompat
