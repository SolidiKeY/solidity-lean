import Solidity.Correctness.Elab.KnotStable.TryDecreasesV2
import Solidity.Examples.ElabTotal.TryDecreases

/-! `tryCallV2` at two orders: `Nat × Nat`, lexicographic, and `Nat`, where it gives
the statement of the landed `tryCall`. `pair_try` has no hypothesis left, so
`TryBoundsV2` is satisfiable outside `Nat`; its potential only weighs `try` statements,
so this shows consistency, not a rank that serves any other arm, and it is not `rankV3`. -/
namespace Solidity.Examples.ElabTotal.TryDecreasesV2
open Semantics ElabV2 ElabAgree.StmtArmConditional ElabAgree.TryDecreases
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)

/-- The order found on pairs is the lexicographic one. -/
example (a b : Nat × Nat) :
    WellFoundedRelation.rel a b ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := Prod.lex_def

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}
  {p : Call → ElabScope → Nat} {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt} {sc : ElabScope}

/-- `tryCallV2` for every potential in pairs of natural numbers. -/
example {p : Call → ElabScope → Nat × Nat}
    (b : TryBoundsV2 C R p e g args rets ok err code pnc other sc
      (p (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)) (st memo) :
    StmtSelectedDecreasesAt C p (.tryCall e g args rets ok err code pnc other) sc st memo :=
  tryCallV2 b outputs st memo

/-- The statement of the landed `tryCall`, from `tryCallV2`. -/
theorem tryCall_of_V2 (b : TryBounds C R p e g args rets ok err code pnc other sc
      (p (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)) (st memo) :
    StmtSelectedDecreasesAt C p (.tryCall e g args rets ok err code pnc other) sc st memo :=
  tryCallV2 (tryBoundsV2_iff.mpr b) outputs st memo

/-- Its type is that of `tryCall`: the same arguments in the same order. -/
example : type_of% @tryCall_of_V2 = type_of% @tryCall := rfl

/-- The weight of version 1's control, in the second component. -/
noncomputable def pairWeight (i : Call) (sc : ElabScope) : Nat × Nat := (0, TryDecreases.weight i sc)

variable (C e g args rets ok err code pnc other sc)

/-- The bounds hold together at a potential in pairs, at every entry and for any `R`. -/
theorem pair_bounds (R : RawExpr → RawExpr → Prop) :
    TryBoundsV2 C R pairWeight e g args rets ok err code pnc other sc
      (pairWeight (.stmt (.tryCall e g args rets ok err code pnc other)) sc) :=
  have b := TryDecreases.weight_bounds C e g args rets ok err code pnc other sc R
  { operand := fun s' Γ h a ha i hi => Prod.Lex.right _ (b.operand s' Γ h a ha i hi)
    attempt := fun d x raw ts n h => Prod.Lex.right _ (b.attempt d x raw ts n h)
    check := fun t h => Prod.Lex.right _ (b.check t h)
    own := fun t h => Prod.Lex.right _ (b.own t h)
    clause := fun t h => Prod.Lex.right _ (b.clause t h)
    binder := fun T x n h => Prod.Lex.right _ (b.binder T x n h) }

/-- With this potential the decreases hold at every `try` entry, reader, state and memo. -/
theorem pair_try (st memo) :
    StmtSelectedDecreasesAt C pairWeight (.tryCall e g args rets ok err code pnc other) sc st memo :=
  tryCallV2 (pair_bounds C e g args rets ok err code pnc other sc fun _ _ => True)
    (fun _ _ _ _ => trivial) st memo

/-- info: 'Solidity.Examples.ElabTotal.TryDecreasesV2.tryCall_of_V2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tryCall_of_V2

/-- info: 'Solidity.Examples.ElabTotal.TryDecreasesV2.pair_try' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_try

end Solidity.Examples.ElabTotal.TryDecreasesV2
