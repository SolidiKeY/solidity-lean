import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDeclaredNested

/-! # The aligned declared tail result at the reserved rank

`declaredResult` is `TailDeclaredNested.declaredResult` at the leading count and the payment that
reserve a charge for `#callValue` (`DispatchReserve.leading`, `DispatchReserve.payment`), before
`FreshCallValue.refined C`. Its premises are discharged as follows:

* `count_lead`: the count of calls at the charge `LeadingCount.lead sc` meets `TailCount`.
* `held_request`: neither reserved component rises. The head of the request is free, since `f` is
  not `#callValue`; a call of `#callValue` in a prepared argument is charged with its reserve on
  both sides, so an output bound at the reserved charges pays for it. This does not use the
  comparisons of the unreserved count and payment that the transfers offer.
* The last component drops by `RefinedPotential.refined_tailBoundsV2`, tie or not.

The bounds on the output relation `R` stay hypotheses, for `et3r-rank-open-discharge` to supply:
`keeps`, `keepLeading`, `keepPayment` and `within`. `Solidity.Goals.elabKernelTotal` is not proved. -/

namespace Solidity.ElabKnotLaws.RankClosed.TailDeclaredReserve
open Semantics ElabV2 ElabV3 ElabAgree HoistConditional HoistCallTailDecreases TailCodings
open DispatchReserve (Part held charge scheme_call scheme_light)
open RankPotential (Within)
open TailLexLift (pair boundsV2_mono)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {f : String}
  {args args' : List RawExpr}

/-- **The count premise at the scoped leading charge**: byte literals and declared names are free. -/
theorem count_lead (sc : ElabScope) : TailCount (Declared sc) (count (LeadingCount.lead sc)) :=
  (count_tail_iff _).mpr ⟨LeadingCount.lead_silent sc _ (.inr (.inl rfl)),
    fun _ => LeadingCount.lead_declared⟩

/-- **A component `held r u p` does not rise at the result request** of a call other than
`#callValue`, on prepared arguments, whatever the reserve `r`, the charges `u` and the part `p`, if
outputs do not raise it (`keep`). -/
theorem held_request {r : Nat} {u : ElabScope → String → Nat} {p : Part}
    (keep : ∀ e a, R e a → exprPotential (held r u p sc).w a ≤ exprPotential (held r u p sc).w e)
    (ordinary : f ≠ callValueName) (prepared : Prepared R args args')
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor resNew selfFrame : Bool) :
    DispatchReserve.value (held r u p) (.callRet f args' res w targets ctor resNew selfFrame) sc ≤
      DispatchReserve.value (held r u p) (.hoist (.call f args)) sc := by
  have free : (held r u p sc).head f = 0 := by simp only [held, scheme_call, if_neg ordinary]
  have low : exprPotentials (held r u p sc).w args' ≤ exprPotentials (held r u p sc).w args :=
    potentials_le _ _ _ fun b hb => by
      rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | out⟩
      · exact argument_le _ hb
      · exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)
      · exact Nat.le_trans (keep a b out) (argument_le _ ha)
  simp only [DispatchReserve.value, exprPotential, free]
  omega

/-- **The aligned result request lowers the reserved rank** under the guards of
`TailDeclaredReached.Bounds.declaredResult`. The first four hypotheses bound the output relation. -/
theorem declaredResult (keeps : Keeps (count (LeadingCount.lead sc)) R)
    (keepLeading : ∀ e a, R e a → exprPotential (DispatchReserve.leading sc).w a ≤
      exprPotential (DispatchReserve.leading sc).w e)
    (keepPayment : ∀ e a, R e a → exprPotential (DispatchReserve.payment sc).w a ≤
      exprPotential (DispatchReserve.payment sc).w e)
    (within : ∀ e a, R e a → Within C e a)
    (args' : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName) (declared : Declared sc f)
    (aligned : Aligned R args args') (prepared : Prepared R args args')
    (length : args'.length ≤ args.length)
    (shape : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    Lowers (pair (pair (DispatchReserve.value DispatchReserve.leading)
        (DispatchReserve.value DispatchReserve.payment)) (FreshCallValue.refined C))
      sc f args (.callRet f args' res w false false resNew false) :=
  TailDeclaredNested.declaredResult
    (u := charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call))
    (count_lead sc) keeps keepPayment args' res w resNew call ordinary declared aligned prepared
    length shape
    (fun _ => held_request keepLeading ordinary prepared ..)
    (fun _ => held_request keepPayment ordinary prepared ..)
    fun _ _ => (boundsV2_mono within (RefinedPotential.refined_tailBoundsV2 C)).declaredResult
      sc f args args' res w resNew call ordinary declared prepared length shape

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredReserve.declaredResult' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult

end Solidity.ElabKnotLaws.RankClosed.TailDeclaredReserve
