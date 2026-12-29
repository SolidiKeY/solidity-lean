import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDeclaredReachedPaymentCharges

/-! # The aligned declared tail result at the nested rank

`declaredResult` lifts the count and payment bounds for the aligned result request.
The transfers to the scoped rank components and the descent of the last component
on a tie are premises at that request. -/

namespace Solidity.ElabKnotLaws.RankClosed.TailDeclaredNested
open Semantics ElabV2 ElabAgree HoistConditional HoistCallTailDecreases TailCodings
open SlicePayment (cost paymentAt)
open TailLexLift (pair pays_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {g : RawExpr → Nat} {u : String → Nat}
  {leading payment : Call → ElabScope → Nat}
  {β : Type} [WellFoundedRelation β] {q : Call → ElabScope → β}

/-- The aligned result request lowers `pair (pair leading payment) q` under the
guards of `TailDeclaredReached.Bounds.declaredResult`. Either of the first two
components can pay for the request. When both tie, `q` must drop strictly. -/
theorem declaredResult (count : TailCount (Declared sc) g) (keeps : Keeps g R)
    (keepCost : ∀ e a, R e a → cost u a ≤ cost u e)
    (args' : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName) (declared : Declared sc f)
    (aligned : Aligned R args args') (prepared : Prepared R args args')
    (length : args'.length ≤ args.length)
    (shape : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) :
    let request := Call.callRet f args' res w false false resNew false
    let parent := Call.hoist (.call f args)
    (leadingTransfer : value g request ≤ value g parent → leading request sc ≤ leading parent sc) →
    (paymentTransfer : paymentAt u request sc ≤ paymentAt u parent sc →
      payment request sc ≤ payment parent sc) →
    (trailing : leading request sc = leading parent sc → payment request sc = payment parent sc →
      Lowers q sc f args request) →
    Lowers (pair (pair leading payment) q) sc f args request := by
  intro request parent leadingTransfer paymentTransfer trailing
  have leadingLe := leadingTransfer
    (TailCodings.declaredResult count keeps res w resNew call ordinary declared aligned length shape)
  apply pays_iff.mp
  rcases Nat.lt_or_eq_of_le leadingLe with leadingLt | leadingEq
  · exact .inl (pays_iff.mp (.inl leadingLt))
  have paymentLe := paymentTransfer (TailDeclaredReachedPaymentCharges.declaredResult keepCost
    res w resNew call ordinary declared aligned prepared length shape)
  rcases Nat.lt_or_eq_of_le paymentLe with paymentLt | paymentEq
  · exact .inl (pays_iff.mp (.inr ⟨leadingEq, paymentLt⟩))
  · exact .inr ⟨Prod.ext leadingEq paymentEq, trailing leadingEq paymentEq⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredNested.declaredResult' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult

end Solidity.ElabKnotLaws.RankClosed.TailDeclaredNested
