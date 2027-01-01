import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySchemeLaws
import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2

/-!
# Hoisted outputs for the call tally

`calm_tally_zero` holds at every parameter bound because a calm expression only
calls written names. `outputsWithin_knotWith` combines this fact with the landed
weight bound. The relation supplies `CallTrailing.Outputs` in every observation
scope and `AnyHoistV2.WithinV2` at every weighted rank.
-/

namespace Solidity.ElabKnotLaws.RankClosed.CallTrailingOutputs

open Semantics ElabV2 ElabV3 ElabAgree.HoistBuiltinDecreases
open RankPotential (Within)
open CallTrailing (tally tallies params)
open OutputCodings (Silent hoisted_calm node_effects)

variable {C : Contract} {M : Nat}

mutual
/-- A calm expression has zero call tally at any parameter bound. -/
theorem calm_tally_zero (e : RawExpr) (calm : e.hasIncDec = false) : tally C M e = 0 := by
  cases e with
  | num | name | bool | env => rfl
  | field a | unop _ a | newArr _ a =>
    exact calm_tally_zero a (by simpa only [RawExpr.hasIncDec, RawExpr.any, Bool.false_or] using calm)
  | index a b | binop _ a b =>
    simp only [node_effects, Bool.or_eq_false_iff] at calm
    simp only [tally, calm_tally_zero a calm.1, calm_tally_zero b calm.2, Nat.max_self]
  | ternary a b c | modular _ a b c =>
    simp only [node_effects, Bool.or_eq_false_iff] at calm
    simp only [tally, calm_tally_zero a calm.1.1, calm_tally_zero b calm.1.2,
      calm_tally_zero c calm.2, Nat.max_self]
  | incDec | named | assign | opAssign => simp [RawExpr.hasIncDec, RawExpr.any] at calm
  | tuple args =>
    exact calm_tallies_zero args (by simpa [RawExpr.hasIncDec, RawExpr.any] using calm)
  | call f args =>
    simp only [RawExpr.hasIncDec, RawExpr.any, Bool.or_eq_false_iff] at calm
    have silent : Silent f := by
      unfold Silent
      cases hc : castTy? f <;> cases hb : bytesTy? f <;> simp_all
    have free (n : Nat) : CallTrailing.count f n = 0 :=
      if_pos (EntrySchemeLaws.silent_written silent)
    simp only [tally, free, calm_tallies_zero args (by simpa using calm.2), Nat.add_zero]

private theorem calm_tallies_zero (args : List RawExpr) (calm : ∀ a ∈ args, a.hasIncDec = false) :
    tallies C M args = 0 := by
  cases args with
  | nil => rfl
  | cons a args =>
    simp only [tallies, calm_tally_zero a (calm a (List.mem_cons_self ..)),
      calm_tallies_zero args (fun b hb => calm b (List.mem_cons_of_mem _ hb)), Nat.max_self]
end

/-- An output obeys the weight bound and cannot raise the call tally in any observation scope. -/
def Relation (C : Contract) (e a : RawExpr) : Prop :=
  Within C e a ∧ ∀ sc : ElabScope, tally C (params sc) a ≤ tally C (params sc) e

/-- The call and statement bounds can observe the relation in any scope. -/
theorem outputs (C : Contract) (sc : ElabScope) : CallTrailing.Outputs C (Relation C) sc :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2 sc⟩

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  [FreshNames]

/-- Every successful hoist satisfies the output relation independently of its run scope. -/
theorem outputsWithin_knotWith (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (Relation C) (knotWith μ C) := by
  intro e runScope out run
  refine ⟨RankPotential.outputsWithin_knotWith μ C e runScope out run, fun sc => ?_⟩
  rw [calm_tally_zero (C := C) (M := params sc) out.2 (hoisted_calm μ C e runScope out run)]
  exact Nat.zero_le _

/-- The same relation can be used by the V2 statement and call routes. -/
theorem withinV2 (p : Call → ElabScope → α) (C : Contract) :
    AnyHoistV2.WithinV2 C (Relation C) p :=
  outputsWithin_knotWith (weightedRank C p) C

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailingOutputs.calm_tally_zero' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calm_tally_zero
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailingOutputs.outputs' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailingOutputs.outputsWithin_knotWith' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_knotWith
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailingOutputs.withinV2' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withinV2

end Solidity.ElabKnotLaws.RankClosed.CallTrailingOutputs
