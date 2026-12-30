import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# The reserved statement weight as one structural recursion

`DispatchReserve.value` reads a statement three times: for the largest charge of an expression
(`LoopCodings.peak`), for the largest charge of a root, over the list that `RawStmt.flatMapDeep`
builds, and for the source loops (`ElabLoopMeasure.stmtCount`). `reading` returns the three numbers
from one structural recursion, and `statement` the value read off them.

* `reading_eq`: the numbers are the landed ones, for any charge `g` of expressions, any `roots` of a
  statement and any charge `root` of them. `readings_eq` is the same for a list of statements.
* `weight_eq` and `value_eq`: at the parameters of a scheme these are `Scheme.weight` and `value` at
  `.stmt`. The entries `.hoist` and `.callRet` of `value` have no form here.

The recursion builds no list from nested statements; at each statement it folds over that
statement's own `RawStmt.exprs` and `roots`. The definitions `Reading`, `Reading.beside`, `own`,
`reading`, `readings` and `statement` use raw syntax and their parameters only.

No rank is chosen and production is unchanged; `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StructuralWeight
open Semantics
open LoopCodings (most peak peaks)
open ElabLoopMeasure (stmtCount listCount)
open DispatchReserve (Scheme value)

/-! ## The recursion -/

/-- What one pass over a statement returns. -/
structure Reading where
  /-- The largest charge of an expression. -/
  exprs : Nat
  /-- The largest charge of a root. -/
  roots : Nat
  /-- The number of source loops. -/
  loops : Nat

/-- The reading of two parts of a statement: the larger charges, and the loops of both. -/
def Reading.beside (a b : Reading) : Reading :=
  ⟨max a.exprs b.exprs, max a.roots b.roots, a.loops + b.loops⟩

section Pass
variable (g : RawExpr → Nat) (roots : RawStmt → List RawExpr) (root : RawExpr → Nat)

/-- The reading of a statement without its blocks; `loops` is 1 for a source loop, otherwise 0. -/
def own (s : RawStmt) (loops : Nat) : Reading :=
  ⟨s.exprs.foldr (fun e n => max (g e) n) 0,
    (roots s).foldr (fun e n => max (root e) n) 0, loops⟩

mutual
/-- **One pass over a statement**, at a charge `g` of expressions and a charge `root` of the
expressions that `roots` lists for each statement. -/
def reading : RawStmt → Reading
  | .ite c t e => (own g roots root (.ite c t e) 0).beside ((readings t).beside (readings e))
  | .unchecked b => (own g roots root (.unchecked b) 0).beside (readings b)
  | .checked o b => (own g roots root (.checked o b) 0).beside (readings b)
  | .block b => (own g roots root (.block b) 0).beside (readings b)
  | .tryCall r f as rets ok err code pnc other =>
    (own g roots root (.tryCall r f as rets ok err code pnc other) 0).beside
      ((readings ok).beside ((readings err).beside ((readings pnc).beside (readings other))))
  | .whileLoop a c b => (own g roots root (.whileLoop a c b) 1).beside (readings b)
  | .doWhile a b c => (own g roots root (.doWhile a b c) 1).beside (readings b)
  | .loop a c b => (own g roots root (.loop a c b) 0).beside (readings b)
  | .forLoop a i c u b => (own g roots root (.forLoop a i c u b) 1).beside
      ((readings i).beside ((readings b).beside (readings u)))
  | s => own g roots root s 0
termination_by structural s => s
/-- One pass over a list of statements. -/
def readings : List RawStmt → Reading
  | [] => ⟨0, 0, 0⟩
  | s :: ss => (reading s).beside (readings ss)
termination_by structural ss => ss
end

/-- **The value of a statement**: its largest charge, and `unit` for each source loop. -/
def statement (unit : Nat) (s : RawStmt) : Nat :=
  let r := reading g roots root s
  max r.exprs r.roots + unit * r.loops

end Pass

/-! ## The landed numbers -/

variable {g root : RawExpr → Nat} {roots : RawStmt → List RawExpr}

private theorem most_fold (g : RawExpr → Nat) (es : List RawExpr) :
    es.foldr (fun e n => max (g e) n) 0 = most g es := by
  induction es <;> simp_all [most]

private theorem most_append (g : RawExpr → Nat) (xs ys : List RawExpr) :
    most g (xs ++ ys) = max (most g xs) (most g ys) := by
  induction xs <;> simp_all [most, Nat.max_assoc]

mutual
/-- **One pass returns the landed numbers**, whatever the charges and the roots are. -/
theorem reading_eq (s : RawStmt) : reading g roots root s =
    ⟨peak g s, most root (s.flatMapDeep roots), stmtCount s⟩ := by
  rw [RawStmt.flatMapDeep_eq, most_append]
  cases s <;>
    simp only [reading, own, Reading.beside, readings_eq, most_fold, peak, stmtCount,
      RawStmt.exprs, RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      most_append, most, Nat.max_zero, Nat.zero_max, Nat.zero_add] <;>
    simp only [Reading.mk.injEq, true_and] <;> omega
/-- The same for a list of statements. -/
theorem readings_eq (ss : List RawStmt) : readings g roots root ss =
    ⟨peaks g ss, most root (ss.flatMap (RawStmt.flatMapDeep roots)), listCount ss⟩ := by
  cases ss with
  | nil => rfl
  | cons s ss => simp only [readings, reading_eq s, readings_eq ss, Reading.beside, peaks,
      List.flatMap_cons, most_append, listCount]
end

/-- **The weight of any scheme**, read off one pass. -/
theorem weight_eq (R : Scheme) (s : RawStmt) : R.weight s =
    statement (ElabV3.exprPotential R.w) DispatchReserve.roots R.root 0 s := by
  simp only [statement, reading_eq, Scheme.weight, Nat.zero_mul, Nat.add_zero]

/-- **The value of any scheme at a statement**, read off one pass. -/
theorem value_eq (S : ElabScope → Scheme) (s : RawStmt) (sc : ElabScope) :
    value S (.stmt s) sc = statement (ElabV3.exprPotential (S sc).w) DispatchReserve.roots
      (S sc).root (S sc).unit s := by
  simp only [value, statement, reading_eq, Scheme.weight]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StructuralWeight.reading_eq' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reading_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StructuralWeight.weight_eq' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weight_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StructuralWeight.value_eq' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_eq

end Solidity.ElabKnotLaws.RankClosed.StructuralWeight
