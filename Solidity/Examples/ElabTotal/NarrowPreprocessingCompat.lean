import Solidity.Syntax.Elab.NarrowPreprocessingCompat
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-! Controls for the default-shape narrow bounds at custom and default fresh names. -/
namespace Solidity.Examples.ElabTotal.NarrowPreprocessingCompat
open ElabCallHeight ElabNarrowBounds ElabNarrowCompat

private def C0 : Contract := { vars := [] }
private def same [FreshNames] (r : Except String RawExpr) (e : RawExpr) : Bool :=
  match r with
  | .ok out => reprStr out == reprStr e
  | .error _ => false

-- The custom scheme reads `tmp1` as generated and `tmp01` as ordinary.
-- Both schemes therefore select the distinct mapping local and wrap the addition.
private def collisionCtx : ECtx :=
  [("tmp1", .val .uint 256 []),
   ("tmp01", .alias (.mapping .uint (.prim .uint)) [("[]", 8)])]
private def collision : RawExpr := .binop .addW
  (.index (.assign (.name "tmp01") (.name "tmp01")) (.num 0)) (.num 1)
private def customNames : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
private def wrapped : RawExpr := .binop .mod collision (.num 256)

#guard same (@narrowPure C0 instFreshNames true collisionCtx collision) wrapped
#guard @Var.ofName customNames "tmp1" == .fresh "se" 1 &&
  @Var.ofName customNames "tmp01" == .user "tmp01"
#guard same (@narrowPure C0 customNames true collisionCtx collision) wrapped
#guard height wrapped ≠ height collision

-- The default-shape bounds also hold at custom prefixes.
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

-- The node-count bound at custom names, which no default-only lemma provides.
example (out : RawExpr)
    (h : @narrowPure C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ 22 * collision.nodes :=
  @narrowPure_nodes_height_any customNames C0 true collisionCtx collision out h

-- A consumer premise in the default ten-level shape, discharged at custom names.
example : ∀ e out, @narrowWrapNode C0 customNames false collisionCtx e = .ok out →
    height out ≤ height e + 10 :=
  @narrowWrapNode_height_any customNames C0 false collisionCtx

-- Default instance: the arbitrary-name lemmas have exactly the default results' statements.
example : @narrowWrapNode_height_any instFreshNames = @ElabCallHeight.narrowWrapNode_height := rfl
example : @narrowPure_height_any instFreshNames = @ElabCallHeight.narrowPure_height := rfl

example (out : RawExpr)
    (h : @narrowPure C0 instFreshNames true collisionCtx collision = .ok out) :
    height out ≤ 11 * height collision :=
  @narrowPure_height_any instFreshNames C0 true collisionCtx collision out h

-- Default instance: the node-count lemma is the MeasureV3 bound with its wrapper
-- premise discharged by the default result.
example : @narrowPure_nodes_height_any instFreshNames =
    fun C unc Γ => ElabV3.narrowPure_height_of_wrap C unc Γ
      (ElabCallHeight.narrowWrapNode_height C unc Γ) := rfl

-- The arbitrary-name exports' overhead constant is the default ten, so
-- `narrowWrapNode_height_le` and `narrowWrapNode_height_any` state the same bound.
example (out : RawExpr)
    (h : @narrowWrapNode C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ height collision + 10 :=
  wrapOverhead_eq ▸ @narrowWrapNode_height_le customNames C0 true collisionCtx collision out h

end Solidity.Examples.ElabTotal.NarrowPreprocessingCompat
