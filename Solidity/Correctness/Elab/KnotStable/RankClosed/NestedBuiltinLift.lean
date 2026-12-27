import Solidity.Correctness.Elab.KnotStable.RankClosed.LexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# The built-in bounds at a rank whose first component is itself a pair

`LexLift` lifts `BuiltinBoundsV2` to `pair d q` for `d` in `Nat`. Here `d` takes values in any
type with a well-founded relation, so it may be a pair: the rank `pair (pair c payment) q`.

* `bounds_iff`: the bounds at `pair d q`, exactly when each request and each generated statement
  `Falls`.
* `Steady`: `d` drops or is equal at each of them. It suffices beside the bounds of `q`
  (`bounds_of_steady`) and is necessary (`steady_of_bounds`); in `Nat` it is `LexLift.NoRise`
  (`steady_nat_iff`). `bounds_of_first`: the bounds of `d` alone suffice, whatever `q` is.
* `steady_payment`: `pair c payment` is `Steady` if neither `c` nor `payment` rises.
  `leading_drops`, `nested_drops`: a strict drop of `c` alone, at any call and scopes, is a drop of
  `pair c payment` and of the nested rank. `bounds_of_leading`: the same for all bounds at once.
* `nested_potential_bounds`, `nested_potential_early`: the statements of `RankOpen.bounds` and
  `RankOpen.early` at `pair (pair c payment) (potential C)`, for every output relation that implies
  `Within C`. **Both are conditional on `LexLift.NoRise` of `c` and of `payment`.**
* `nested_trans`: the order of the nested rank is `Transitive`.

Neither `NoRise` hypothesis is proved here, no leading component `c` is chosen, no route is
treated, and nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases RankCompose RankPotential
open StatementLexLift LoopPayment

variable {Q : RawExpr → RawExpr → Prop} {G : RawExpr → RawStmt → Prop}

/-! ## Any first component -/

section First
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {q : Call → ElabScope → Nat}

/-- **The bounds at the pair**, exactly when each request and each generated statement `Falls`. -/
theorem bounds_iff : BuiltinBoundsV2 Q G (pair d q) ↔
    (∀ sc e a, Q e a → Falls d q (.hoist a) sc (d (.hoist e) sc) (q (.hoist e) sc)) ∧
    (∀ sc e s, G e s → Falls d q (.stmt s) sc (d (.hoist e) sc) (q (.hoist e) sc)) :=
  ⟨fun B => ⟨fun sc e a h => rel_iff.mp (B.request sc e a h),
      fun sc e s h => rel_iff.mp (B.statement sc e s h)⟩,
    fun B => ⟨fun sc e a h => rel_iff.mpr (B.1 sc e a h),
      fun sc e s h => rel_iff.mpr (B.2 sc e s h)⟩⟩

/-- **The condition on the first component**: it `Stays` from an expression to the expressions `Q`
re-issues, and to the statements `G` generates, in one scope. -/
structure Steady (Q : RawExpr → RawExpr → Prop) (G : RawExpr → RawStmt → Prop)
    (d : Call → ElabScope → α) : Prop where
  request : ∀ sc e a, Q e a → Stays d (.hoist a) sc (d (.hoist e) sc)
  statement : ∀ sc e s, G e s → Stays d (.stmt s) sc (d (.hoist e) sc)

/-- Where `q` meets the bounds, `Steady` is all the pair asks of `d`. -/
theorem bounds_of_steady (w : Steady Q G d) (B : BuiltinBoundsV2 Q G q) :
    BuiltinBoundsV2 Q G (pair d q) :=
  bounds_iff.mpr ⟨fun sc e a h => .of_stays (w.request sc e a h) (B.request sc e a h),
    fun sc e s h => .of_stays (w.statement sc e s h) (B.statement sc e s h)⟩

/-- `Steady` is necessary, whatever `q` is. -/
theorem steady_of_bounds (B : BuiltinBoundsV2 Q G (pair d q)) : Steady Q G d :=
  ⟨fun sc e a h => ((bounds_iff.mp B).1 sc e a h).stays,
    fun sc e s h => ((bounds_iff.mp B).2 sc e s h).stays⟩

/-- **Where `d` drops strictly, nothing is asked of `q`**: the bounds of `d` are enough. -/
theorem bounds_of_first (B : BuiltinBoundsV2 Q G d) : BuiltinBoundsV2 Q G (pair d q) :=
  bounds_iff.mpr ⟨fun sc e a h => .first (B.request sc e a h),
    fun sc e s h => .first (B.statement sc e s h)⟩

end First

/-! ## `payment` behind a leading component in `Nat` -/

variable {c q : Call → ElabScope → Nat}

/-- In `Nat`, `Steady` is the condition of `LexLift`. -/
theorem steady_nat_iff : Steady Q G c ↔ LexLift.NoRise Q G c :=
  ⟨fun w => ⟨fun sc e a h => stays_nat_iff.mp (w.request sc e a h),
      fun sc e s h => stays_nat_iff.mp (w.statement sc e s h)⟩,
    fun w => ⟨fun sc e a h => stays_nat_iff.mpr (w.request sc e a h),
      fun sc e s h => stays_nat_iff.mpr (w.statement sc e s h)⟩⟩

/-- **`pair c payment` is `Steady`** if neither component rises. -/
theorem steady_payment (leading : LexLift.NoRise Q G c) (paid : LexLift.NoRise Q G payment) :
    Steady Q G (pair c payment) :=
  have first := steady_nat_iff.mpr leading
  have second := steady_nat_iff.mpr paid
  ⟨fun sc e a h => middle_stays (first.request sc e a h) (second.request sc e a h),
    fun sc e s h => middle_stays (first.statement sc e s h) (second.statement sc e s h)⟩

section Strict
variable {i j : Call} {sc sc' : ElabScope}

/-- A strict drop of `c` alone is a drop of `pair c payment`, at any calls and scopes. -/
theorem leading_drops (h : c i sc < c j sc') :
    WellFoundedRelation.rel (pair c payment i sc) (pair c payment j sc') :=
  rel_iff.mpr (.first h)

/-- **A strict drop of `c` alone is a drop of the nested rank**, whatever `payment` and `q` do. -/
theorem nested_drops (h : c i sc < c j sc') : WellFoundedRelation.rel
    (pair (pair c payment) q i sc) (pair (pair c payment) q j sc') :=
  rel_iff.mpr (.first (leading_drops h))

end Strict

/-- The bounds at the nested rank from those of `c` alone. -/
theorem bounds_of_leading (B : BuiltinBoundsV2 Q G c) :
    BuiltinBoundsV2 Q G (pair (pair c payment) q) :=
  bounds_of_first (bounds_of_first B)

/-- The bounds at the nested rank from those of `q`, where neither `c` nor `payment` rises. -/
theorem nested_bounds (leading : LexLift.NoRise Q G c) (paid : LexLift.NoRise Q G payment)
    (B : BuiltinBoundsV2 Q G q) : BuiltinBoundsV2 Q G (pair (pair c payment) q) :=
  bounds_of_steady (steady_payment leading paid) B

/-! ## The landed potential as the last component -/

variable {C : Contract} {R : RawExpr → RawExpr → Prop}

/-- **The statement of `RankOpen.bounds` at `pair (pair c payment) (potential C)`**, conditional on
`c` and `payment`. `Within C` compares weights only, so `paid` is a further demand on `R`. -/
theorem nested_potential_bounds (narrow : ∀ e a, R e a → Within C e a)
    (leading : LexLift.NoRise (MemberRequest C) (Generated R) c)
    (paid : LexLift.NoRise (MemberRequest C) (Generated R) payment) :
    BuiltinBoundsV2 (MemberRequest C) (Generated R) (pair (pair c payment) (potential C)) :=
  nested_bounds leading paid (LexLift.bounds_narrow narrow (potential_bounds C))

/-- **The statement of `RankOpen.early` at `pair (pair c payment) (potential C)`**, conditional on
`c` and `payment`. -/
theorem nested_potential_early (narrow : ∀ e a, R e a → Within C e a)
    (leading : LexLift.NoRise EarlyRequest (EarlyGenerated R) c)
    (paid : LexLift.NoRise EarlyRequest (EarlyGenerated R) payment) :
    BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) (pair (pair c payment) (potential C)) :=
  nested_bounds leading paid (LexLift.early_narrow narrow (potential_early C))

/-- **The order of the nested rank is transitive.** -/
theorem nested_trans : Transitive ((Nat × Nat) × Nat) :=
  LexLift.lex_trans LexLift.pair_trans Nat.lt_trans

/-- The two statements are the fields themselves; the other three stay hypotheses. -/
example [FreshNames] (narrow : ∀ e a, R e a → Within C e a)
    (leading : LexLift.NoRise (MemberRequest C) (Generated R) c)
    (paid : LexLift.NoRise (MemberRequest C) (Generated R) payment)
    (leading' : LexLift.NoRise EarlyRequest (EarlyGenerated R) c)
    (paid' : LexLift.NoRise EarlyRequest (EarlyGenerated R) payment)
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair c payment) (potential C))) C))
    (routes : OpenRoutes C (pair (pair c payment) (potential C))
      (knotWith (ElabV3.weightedRank C (pair (pair c payment) (potential C))) C))
    (stmt : StmtArmConditional.StmtSelectedDecreases C (pair (pair c payment) (potential C))) :
    RankOpen C R (pair (pair c payment) (potential C)) :=
  ⟨nested_potential_bounds narrow leading paid, nested_potential_early narrow leading' paid',
    outputs, routes, stmt⟩

/-- `nested_drops` at a request of a route, in the form `LowerV2` asks. -/
example {e a : RawExpr} {sc : ElabScope} (h : c (.hoist a) sc < c (.hoist e) sc) :
    LowerV2 C (pair (pair c payment) q) e sc (.hoist a) sc :=
  lowerV2_hoist (nested_drops h)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.bounds_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.bounds_of_steady' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_of_steady
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.steady_of_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms steady_of_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.bounds_of_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_of_first
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.steady_payment' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms steady_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.nested_drops' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms nested_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.bounds_of_leading' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_of_leading
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.nested_potential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_potential_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.nested_potential_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_potential_early
/-- info: 'Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift.nested_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms nested_trans

end Solidity.ElabKnotLaws.RankClosed.NestedBuiltinLift
