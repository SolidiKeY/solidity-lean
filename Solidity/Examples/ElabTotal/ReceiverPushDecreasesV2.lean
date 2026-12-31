import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreasesV2
import Solidity.Examples.ElabTotal.ReceiverPushDecreases

/-! `receiverPushV2` at a potential in `Nat × Nat`, ordered lexicographically: `pair` meets
`ReceiverPushBoundsV2` at every output relation. The late copy decreases in the second component
only; the getter call decreases in the first while its second rises. This is consistency only, not
`rankV3`. The last example derives the statement of the landed `receiverPush` from version 2. -/
namespace Solidity.Examples.ElabTotal.ReceiverPushDecreasesV2
open Semantics ElabV2 ElabAgree ElabAgree.StmtArmConditional
open ElabAgree.ReceiverPushDecreases ElabAgree.ReceiverPushDecreasesV2
open ReceiverPushDecreases (cost request_free)

/-- A call statement costs `(1, 1)`, a memory declaration `(1, 0)`, a call `(0, 2)`. -/
def pair : Call → ElabScope → Nat × Nat
  | .stmt (.call _ _), _ => (1, 1)
  | .stmt (.declMemory ..), _ => (1, 0)
  | .callRet .., _ => (0, 2)
  | _, _ => (0, 0)

/-- Everything but a call statement is below one. -/
theorem pair_low {i : Call} {sc : ElabScope} (free : 0 = cost i sc) (r : RawExpr) (as) (sc') :
    WellFoundedRelation.rel (pair i sc) (pair (.stmt (.call r as)) sc') := by
  unfold pair
  split
  · cases free
  · exact Prod.Lex.right _ Nat.one_pos
  · exact Prod.Lex.left _ _ Nat.one_pos
  · exact Prod.Lex.left _ _ Nat.one_pos

theorem pair_bounds (C : Contract) [FreshNames] (R) : ReceiverPushBoundsV2 C R pair where
  first _ _ _ sc _ _ _ _ _ _ _ request := pair_low (request_free request sc) _ _ sc
  late _ _ _ _ _ _ _ := pair_low rfl _ _ _
  getter _ _ _ _ _ _ _ _ _ _ _ _ := pair_low rfl _ _ _
  pushed _ _ _ sc _ _ _ _ _ _ _ _ _ request := pair_low (request_free request sc) _ _ sc

/-- Every receiver-return push at a potential in `Nat × Nat`, with the trivial output relation. -/
theorem pair_selected (C : Contract) [FreshNames] (f args a sc st memo) :
    StmtSelectedDecreasesAt C pair (.call (.field (.call f args) "push") [a]) sc st memo :=
  receiverPushV2 (pair_bounds C fun _ _ => True) (fun _ _ _ _ => trivial) f args a sc st memo

/-- The statement of the landed `receiverPush`, from version 2 at `Nat`. -/
example {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} [FreshNames]
    (bounds : ReceiverPushBounds C R p)
    (out : HoistBuiltinDecreases.OutputsWithin R (knotWith (ElabV3.weightedRank C p) C))
    (f args a sc st memo) :
    StmtSelectedDecreasesAt C p (.call (.field (.call f args) "push") [a]) sc st memo :=
  receiverPushV2 (receiverPushBoundsV2_iff.mpr bounds) out f args a sc st memo

/-- info: 'Solidity.Examples.ElabTotal.ReceiverPushDecreasesV2.pair_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_selected
end Solidity.Examples.ElabTotal.ReceiverPushDecreasesV2
