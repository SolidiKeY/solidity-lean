import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# The reserved statement weight as one structural recursion

`DispatchReserve.value` reads a statement three times: for the largest charge of an expression
(`LoopCodings.peak`), for the largest charge of a root, over the list that `RawStmt.flatMapDeep`
builds, and for the source loops (`ElabLoopMeasure.stmtCount`). `reading` computes the three numbers
in one structural recursion that passes them along, and `statement` the value read off them.

* `reading_zero`: the numbers are the landed ones, for any charge `g` of expressions, any `roots` of a
  statement and any charge `root` of them. `reading_eq` and `readings_eq` are the same from any
  numbers passed in, for a statement and for a list of statements.
* `weight_eq` and `value_eq`: at the parameters of a scheme these are `Scheme.weight` and `value` at
  `.stmt`. The entries `.hoist` and `.callRet` of `value` have no form here.

The recursion builds no list from nested statements; at each statement it reads that
statement's own `RawStmt.exprs` and `roots`. The definitions `Reading`, `larger`, `own`, `reading`,
`readings` and `statement` use raw syntax and their parameters only.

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

section Pass
variable (g : RawExpr → Nat) (roots : RawStmt → List RawExpr) (root : RawExpr → Nat)

/-- The larger of `n` and the charges in a list. -/
def larger (g : RawExpr → Nat) : List RawExpr → Nat → Nat
  | [], n => n
  | e :: es, n => larger g es (max n (g e))

/-- A reading raised by a statement without its blocks; `loops` is 1 for a source loop, else 0. -/
def own (s : RawStmt) (loops : Nat) (r : Reading) : Reading :=
  ⟨larger g s.exprs r.exprs, larger root (roots s) r.roots, r.loops + loops⟩

mutual
/-- **One pass over a statement**, at a charge `g` of expressions and a charge `root` of the
expressions that `roots` lists for each statement: the reading `r` of what came before, raised by
the statement and the ones nested in it. -/
def reading : RawStmt → Reading → Reading
  | s@(.ite _ t e), r => readings e (readings t (own g roots root s 0 r))
  | s@(.unchecked b), r | s@(.checked _ b), r | s@(.block b), r | s@(.loop _ _ b), r =>
    readings b (own g roots root s 0 r)
  | s@(.tryCall _ _ _ _ ok err _ pnc other), r =>
    readings other (readings pnc (readings err (readings ok (own g roots root s 0 r))))
  | s@(.whileLoop _ _ b), r | s@(.doWhile _ b _), r => readings b (own g roots root s 1 r)
  | s@(.forLoop _ i _ u b), r => readings u (readings b (readings i (own g roots root s 1 r)))
  | s, r => own g roots root s 0 r
termination_by structural s => s
/-- One pass over a list of statements. -/
def readings : List RawStmt → Reading → Reading
  | [], r => r
  | s :: ss, r => readings ss (reading s r)
termination_by structural ss => ss
end

/-- **The value of a statement**: its largest charge, and `unit` for each source loop. -/
def statement (unit : Nat) (s : RawStmt) : Nat :=
  let r := reading g roots root s ⟨0, 0, 0⟩
  max r.exprs r.roots + unit * r.loops

end Pass

/-! ## The landed numbers -/

variable {g root : RawExpr → Nat} {roots : RawStmt → List RawExpr}

private theorem larger_eq (g : RawExpr → Nat) (es : List RawExpr) (n : Nat) :
    larger g es n = max n (most g es) := by
  induction es generalizing n <;> simp_all [larger, most, Nat.max_assoc]

private theorem most_append (g : RawExpr → Nat) (xs ys : List RawExpr) :
    most g (xs ++ ys) = max (most g xs) (most g ys) := by
  induction xs <;> simp_all [most, Nat.max_assoc]

mutual
/-- One pass raises the reading `r` it starts from by the landed numbers. -/
theorem reading_eq (s : RawStmt) (r : Reading) : reading g roots root s r =
    ⟨max r.exprs (peak g s), max r.roots (most root (s.flatMapDeep roots)),
      r.loops + stmtCount s⟩ := by
  rw [RawStmt.flatMapDeep_eq, most_append]
  cases s <;>
    simp only [reading, own, readings_eq, larger_eq, peak, stmtCount, RawStmt.exprs,
      RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil, most_append, most,
      Nat.max_zero, Nat.add_zero, Nat.max_assoc] <;>
    simp only [Reading.mk.injEq, true_and] <;> omega
/-- The same for a list of statements. -/
theorem readings_eq (ss : List RawStmt) (r : Reading) : readings g roots root ss r =
    ⟨max r.exprs (peaks g ss), max r.roots (most root (ss.flatMap (RawStmt.flatMapDeep roots))),
      r.loops + listCount ss⟩ := by
  cases ss with
  | nil => simp only [readings, peaks, List.flatMap_nil, most, listCount, Nat.max_zero, Nat.add_zero]
  | cons s ss => simp only [readings, reading_eq s, readings_eq ss, peaks, List.flatMap_cons,
      most_append, listCount, Nat.max_assoc, Nat.add_assoc]
end

/-- **One pass from nothing returns the landed numbers**, whatever the charges and the roots are. -/
theorem reading_zero (s : RawStmt) : reading g roots root s ⟨0, 0, 0⟩ =
    ⟨peak g s, most root (s.flatMapDeep roots), stmtCount s⟩ := by
  simp only [reading_eq, Nat.zero_max, Nat.zero_add]

/-- **The weight of any scheme**, read off one pass. -/
theorem weight_eq (R : Scheme) (s : RawStmt) : R.weight s =
    statement (ElabV3.exprPotential R.w) DispatchReserve.roots R.root 0 s := by
  simp only [statement, reading_zero, Scheme.weight, Nat.zero_mul, Nat.add_zero]

/-- **The value of any scheme at a statement**, read off one pass. -/
theorem value_eq (S : ElabScope → Scheme) (s : RawStmt) (sc : ElabScope) :
    value S (.stmt s) sc = statement (ElabV3.exprPotential (S sc).w) DispatchReserve.roots
      (S sc).root (S sc).unit s := by
  simp only [value, statement, reading_zero, Scheme.weight]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StructuralWeight.reading_zero' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reading_zero
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StructuralWeight.weight_eq' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weight_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StructuralWeight.value_eq' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_eq

end Solidity.ElabKnotLaws.RankClosed.StructuralWeight
