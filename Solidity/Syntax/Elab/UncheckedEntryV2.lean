import Solidity.Syntax.Elab.Stmt

/-!
# Unchecked caller entry, v2

Additive entry helpers. The callback producer and its consumer contract are
under construction; these helpers alone are not a production or simulation
certificate. Existing elaboration and registered goals are unchanged.
-/
namespace Solidity.UncheckedEntryV2

/-- The arithmetic operators whose caller-mode execution wraps. -/
def wrapOp : BinOp → BinOp
  | .add => .addW
  | .sub => .subW
  | .mul => .mulW
  | .pow => .powW
  | op => op

/-- Change arithmetic spelling without evaluating or rejecting an expression.
Constant rational trees remain intact for the original elaborator to fold and
check at its original evaluation point. Increments retain their capture form. -/
def prepareExpr (e : RawExpr) : RawExpr :=
  Id.run (e.mapM fun e => pure <|
    if e.constRat?.isSome then e else
    match e with
    | .binop op a b => .binop (wrapOp op) a b
    | e => e)

/-- Normalize only this statement's evaluated expressions. `prepareList`
traverses ordinary blocks; explicit mode regions keep their separate entry.
Loop specifications are not program arithmetic and stay as written. -/
def prepareStmt (unchecked : Bool) (s : RawStmt) : RawStmt :=
  if !unchecked then s else
  match s with
  | .whileLoop a c b => .whileLoop a (prepareExpr c) b
  | .doWhile a b c => .doWhile a b (prepareExpr c)
  | .loop a c b => .loop a (prepareExpr c) b
  | .forLoop a i c u b => .forLoop a i (c.map prepareExpr) u b
  | s => Id.run (s.mapExprsM (pure ∘ prepareExpr))

/-- The entry prepass visits source blocks once, before elaborator-generated
helpers exist. Explicit mode regions keep their existing separate entry. In
particular compound assignments retain their capture protocol and operator. -/
def prepareList : List RawStmt → List RawStmt
  | [] => []
  | s :: ss =>
    let nested := match s with
      | .ite c t e => .ite c (prepareList t) (prepareList e)
      | .block b => .block (prepareList b)
      | .tryCall e g as rets ok err code pnc other =>
        .tryCall e g as rets (prepareList ok) (prepareList err) code
          (prepareList pnc) (prepareList other)
      | .whileLoop a c b => .whileLoop a c (prepareList b)
      | .doWhile a b c => .doWhile a (prepareList b) c
      | .loop a c b => .loop a c (prepareList b)
      | .forLoop a i c u b => .forLoop a (prepareList i) c (prepareList u) (prepareList b)
      | s => s
    prepareStmt true nested :: prepareList ss
termination_by ss => CalleeKernel.listWeight ss
decreasing_by
  all_goals simp_wf
  all_goals simp only [CalleeKernel.listWeight, CalleeKernel.stmtWeight]
  all_goals first
    | omega
    | (have := CalleeKernel.stmtWeight_pos ‹RawStmt›; omega)

/-- Select the prepass from the actual entry reader's mode. -/
def prepareEntry (unchecked : Bool) (ss : List RawStmt) : List RawStmt :=
  if unchecked then prepareList ss else ss

/-- Checked entry preserves the complete raw input, without traversing it. -/
theorem prepareEntry_checked (ss : List RawStmt) : prepareEntry false ss = ss := rfl

end Solidity.UncheckedEntryV2
