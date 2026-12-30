import Solidity.Syntax.Elab.NarrowBounds
import Solidity.Syntax.Elab.NarrowPreprocessingCompat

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

-- Q-NB-FRESH: a custom prefix keeps the ordinary padded name distinct.
private def collisionCtx : ECtx :=
  [("tmp1", .val .uint 256 []),
   ("tmp01", .alias (.mapping .uint (.prim .uint)) [("[]", 8)])]
private def collision : RawExpr := .binop .addW
  (.index (.assign (.name "tmp01") (.name "tmp01")) (.num 0)) (.num 1)
private def customNames : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
#guard same (@narrowWrapNode C0 instFreshNames true collisionCtx collision)
  (.binop .mod collision (.num 256))
#guard @Var.ofName customNames "tmp1" == .fresh "se" 1 &&
  @Var.ofName customNames "tmp01" == .user "tmp01"
#guard same (@narrowWrapNode C0 customNames true collisionCtx collision)
  (.binop .mod collision (.num 256))
#guard same (@narrowPure C0 instFreshNames true collisionCtx collision)
  (.binop .mod collision (.num 256))
#guard same (@narrowPure C0 customNames true collisionCtx collision)
  (.binop .mod collision (.num 256))

example (out : RawExpr)
    (h : @narrowWrapNode C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ height collision + 10 :=
  @narrowWrapNode_height_le customNames C0 true collisionCtx collision out h

example (out : RawExpr)
    (h : @narrowPure C0 customNames true collisionCtx collision = .ok out) :
    height out ≤ 11 * height collision :=
  @narrowPure_height_le customNames C0 true collisionCtx collision out h

-- Additive constructor controls: explicit word operators retain their producer semantics
-- in both modes; the mode flag is not a replacement for the operator constructor.
private def wordOps : List BinOp := [.addW, .subW, .mulW, .powW]
#guard [false, true].all fun unc => wordOps.all fun op =>
  same (narrowPure C0 unc (ctx .uint 8) (.binop op a b))
    (.binop .mod (.binop op a b) (.num 256))
#guard [false, true].all fun unc => [.addW, .subW, .mulW].all fun op =>
  same (narrowPure C0 unc (ctx .int 8) (.binop op a b))
    (.call "int8" [.binop op (.call "uint" [a]) (.call "uint" [b])])
#guard [false, true].all fun unc =>
  same (narrowPure C0 unc (ctx .int 8) (.binop .powW a b))
    (.call "int8" [.binop .powW (.call "uint" [a]) b])
#guard [false, true].all fun unc => [.uint, .int].all fun p =>
  [.add, .sub, .mul, .pow, .mod, .shr].all fun op =>
    same (narrowPure C0 unc (ctx p 8) (.binop op a b)) (.binop op a b)
#guard [false, true].all fun unc =>
  same (narrowPure C0 unc (ctx .uint 8) (.binop .shl a b))
    (.binop .mod (.binop .shl a b) (.num 256))
#guard [false, true].all fun unc =>
  same (narrowPure C0 unc (ctx .int 8) (.binop .shl a b))
    (.call "int8" [.binop .shl (.call "uint" [a]) b])
#guard [false, true].all fun unc => [.uint, .int].all fun p =>
  same (narrowPure C0 unc (ctx p 8) (.unop .bnot a))
    (.binop .subW (.num 255) a)
#guard same (narrowPure C0 false (ctx .int 8) (.unop .neg a)) (.unop .neg a)
#guard same (narrowPure C0 true (ctx .uint 8) (.unop .neg a)) (.unop .neg a)
#guard same (narrowPure C0 true (ctx .int 8) (.binop .div a (.num 2)))
  (.binop .div a (.num 2))
#guard same (narrowPure C0 true (ctx .int 256)
  (.binop .div a (.unop .neg (.num 1))))
  (.call "int" [.binop .subW (.num 0) (.call "uint" [a])])
#guard (shown (narrowPure C0 true (ctx .int 256)
  (.binop .div a (.incDec .postInc b)))).endsWith
  "inside `unchecked`: a signed quotient of an operand with an effect"

#guard [false, true].all fun unc =>
  same (narrowPure C0 unc (ctx .uint 8) (.binop .div a b)) (.binop .div a b)
#guard [false, true].all fun unc => wordOps.all fun op =>
  same (narrowPure C0 unc (ctx .uint 256) (.binop op a b)) (.binop op a b)
#guard (shown (narrowPure C0 false (ctx .uint 8)
  (.call "f" [a, refusing]))).startsWith "error: 256 does not fit"
#guard (shown (narrowPure C0 false (ctx .uint 8)
  (.named "f" ["x", "y"] [a, refusing]))).startsWith "error: 256 does not fit"

-- Exercise every other recursive arm with a child that actually changes.
private def wrapping : RawExpr := .binop .addW a b
private def wrapped : RawExpr := .binop .mod wrapping (.num 256)
private def containers : List (RawExpr → RawExpr) :=
  [fun e => .field e "x", fun e => .index e e,
   fun e => .ternary e e e, fun e => .incDec .postInc e,
   fun e => .newArr (.named "uint") e, fun e => .modular .addmod e e e,
   fun e => .call "f" [e, e], fun e => .named "f" ["x", "y"] [e, e]]
#guard containers.all fun mk =>
  same (narrowPure C0 true (ctx .uint 8) (mk wrapping)) (mk wrapped)
#guard containers.all fun mk =>
  (shown (narrowPure C0 false (ctx .uint 8) (mk refusing))).startsWith
    "error: 256 does not fit"

-- Empty, unequal-height and duplicate arguments use maximum, never summed height.
#guard heights ([] : List RawExpr) == 0
#guard heights [a, fullQuotient, a, fullQuotient] == 8
#guard heights [fullQuotient, fullQuotient] == height fullQuotient
#guard (([] : List RawExpr).mapM (narrowPure C0 true (ctx .int 256))).isOk
#guard same (narrowPure C0 true (ctx .int 256)
  (.named "f" ["x", "y"] [.binop .div a b, .call "g" [.binop .div a b]]))
  (.named "f" ["x", "y"] [fullQuotient, .call "g" [fullQuotient]])

/-- The empty argument list has zero maximum height after a successful run. -/
example (outs : List RawExpr)
    (h : ([] : List RawExpr).mapM (narrowPure C0 true (ctx .int 256)) = .ok outs) :
    heights outs ≤ 0 := by
  simpa [heights] using narrowPure_heights_le C0 true (ctx .int 256) [] outs h

/-- Unequal heights and duplicated division operands retain the list maximum bound. -/
example (outs : List RawExpr)
    (h : [a, .binop .div a b, .binop .div a b].mapM
      (narrowPure C0 true (ctx .int 256)) = .ok outs) :
    heights outs ≤ 22 := by
  simpa [heights, height, a, b, wrapOverhead] using
    narrowPure_heights_le C0 true (ctx .int 256)
      [a, .binop .div a b, .binop .div a b] outs h

-- Negative signed literals select distinct word-conversion branches.
#guard [false, true].all fun unc =>
  same (narrowPure C0 unc (ctx .int 8) (.binop .addW a (.unop .neg (.num 1))))
    (.call "int8" [.binop .subW (.call "uint" [a]) (.num 1)])
#guard [false, true].all fun unc =>
  same (narrowPure C0 unc (ctx .int 8) (.binop .subW a (.unop .neg (.num 1))))
    (.call "int8" [.binop .addW (.call "uint" [a]) (.num 1)])
#guard [false, true].all fun unc =>
  same (narrowPure C0 unc (ctx .int 8) (.binop .powW (.unop .neg (.num 1)) b))
    (.call "int" [.binop .powW (.num (2 ^ 256 - 1)) b])
#guard [false, true].all fun unc =>
  (shown (narrowPure C0 unc (ctx .int 8)
    (.binop .powW (.unop .neg (.num (2 ^ 255 + 1))) b))).startsWith
      "error: -57896044618658097711785492504343953926634992332820282019728792003956564819969 does not fit int"

-- Binary and unary traversal rewrite their children before the outer node.
#guard same (narrowPure C0 true (ctx .uint 8) (.binop .add wrapping wrapping))
  (.binop .add wrapped wrapped)
#guard same (narrowPure C0 true (ctx .uint 8) (.unop .neg wrapping))
  (.unop .neg wrapped)
#guard (shown (narrowPure C0 false (ctx .uint 8) (.unop .neg refusing))).startsWith
  "error: 256 does not fit"

-- Compose the delivered compatibility interface with the same arbitrary-name
-- producer runs checked above. These are height bounds, not output invariance
-- or bounds on the number of nodes in the rewritten expression.
/-- A successful wrapper and traversal retain both public bound interfaces. -/
example (C : Contract) (unc : Bool) (Γ : ECtx) (e wrapped out : RawExpr)
    (hw : narrowWrapNode C unc Γ e = .ok wrapped)
    (hp : narrowPure C unc Γ e = .ok out) :
    height wrapped ≤ height e + wrapOverhead ∧
    height wrapped ≤ height e + 10 ∧
    height out ≤ (wrapOverhead + 1) * height e ∧
    height out ≤ 11 * height e ∧ height out ≤ 22 * e.nodes := by
  exact ⟨narrowWrapNode_height_le C unc Γ e wrapped hw,
    ElabNarrowCompat.narrowWrapNode_height_any C unc Γ e wrapped hw,
    narrowPure_height_le C unc Γ e out hp,
    ElabNarrowCompat.narrowPure_height_any C unc Γ e out hp,
    ElabNarrowCompat.narrowPure_nodes_height_any C unc Γ e out hp⟩

/-- The compatibility list export agrees with the helper's maximum-height bound. -/
example (C : Contract) (unc : Bool) (Γ : ECtx) (es outs : List RawExpr)
    (h : es.mapM (narrowPure C unc Γ) = .ok outs) :
    heights outs ≤ (wrapOverhead + 1) * heights es ∧
    heights outs ≤ 11 * heights es := by
  exact ⟨narrowPure_heights_le C unc Γ es outs h,
    ElabNarrowCompat.narrowPure_heights_any C unc Γ es outs h⟩

/-- The delivered constant connects the two public presentations exactly. -/
example : wrapOverhead = 10 := ElabNarrowCompat.wrapOverhead_eq

end Solidity.Examples.ElabTotal.NarrowBounds
