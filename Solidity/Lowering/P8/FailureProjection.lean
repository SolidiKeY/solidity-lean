import Solidity.Lowering.P8.FrozenInterface
import Solidity.Source.FailureResources

/-! Failure-plan operations on `FailureResources.Bound`; no P8a instance is built.
These reuse the transferred resource carrier, not a duplicate failure model.
A frozen `P8a.FailureProjection S` additionally needs the actual SourceSpec's
failure fields and NoFail contract; this module does not invent that instance. -/
namespace Solidity.Lowering.P8.SpecFailures
open Solidity.Roadmap
abbrev Resource := Source.FailureResources.Bound
abbrev Choices := Evm.FailurePoints

def points (resource : Resource) : Choices := resource.points
abbrev NoFail := Source.FailureResources.NoFail

theorem request_cut_not_noFail {p : Choices} {i balance cut : Nat}
    (h : p.tx i = .runs balance (some cut)) : ¬ NoFail p := by
  intro hn
  obtain ⟨other, hnone⟩ := hn.1 i
  rw [h] at hnone
  cases hnone

/-- A concrete plan with exactly one scheduled request cut. The other request
balances and all frame choices come from the existing failure-free plan. -/
def requestCut (horizon : Nat) (balances : Nat → Nat)
    (index balance cut : Nat) : Resource :=
  (horizon, { Source.FailureResources.noFailures balances with
    tx := fun i => if i = index then .runs balance (some cut)
      else .runs (balances i) none })

/-- The minimal diagonal uses no dropped requests, no request cuts and only
frame choices none/some 0. At coordinate n it disagrees with candidate n. -/
def frameDiagonal (extract : Nat → Choices) : Choices where
  tx _ := .runs 0 none
  frame n := match (extract n).frame n with
    | none => some 0
    | some _ => none

/-- A cut-at-zero plan with nonzero post-fee balance (not yet used by any theorem). No actual
Source execution is claimed to honor this plan before the resource decision. -/
def requestCutWitness : Resource := requestCut 3 (fun i => i + 1) 7 257 0


/-- The existing positive-balance cut-at-zero witness is genuinely failing. -/
theorem requestCutWitness_not_noFail : ¬ NoFail (points requestCutWitness) := by
  exact request_cut_not_noFail (i := 7) (balance := 257) (cut := 0) rfl

/-- info: 'Solidity.Lowering.P8.SpecFailures.requestCutWitness_not_noFail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms requestCutWitness_not_noFail


end Solidity.Lowering.P8.SpecFailures
