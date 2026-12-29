import Solidity.Correctness.Elab.KnotStable.RankClosed.Tail
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailPreparationPaymentCharges

/-! # Nested descent at call-tail preparation requests

`conversion`, `argument`, `lateCopy`, `valueResult`, and `base` assemble the comparisons
for their corresponding `TailLexLift.TailRequest` constructors at `pair (pair leading payment) q`.
The coding comparison and the sliced payment comparison are at the request's scope.
The transfers to the three rank components are inputs for `et3r-rank-open-discharge`.
The landed trailing bound supplies evidence for the transfer only when both earlier components tie.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailPreparationAssembly
open Semantics ElabV2 ElabAgree HoistCallTailDecreases CallArm
open RankPotential (Within potential)
open SlicePayment (paymentAt sliced)
open LoopPayment (hoistWeights)
open LoopPaymentCharges (OutputsKeep)
open StatementLexLift (Stays)
open TailLexLift (pair pays_iff requests_mono)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {i : Call} {g : RawExpr → Nat}
  {α β γ : Type} [WellFoundedRelation α] [WellFoundedRelation β] [WellFoundedRelation γ]
  {leading : Call → ElabScope → α} {payment : Call → ElabScope → β} {q : Call → ElabScope → γ}

local notation "charges" => sliced hoistWeights.call

/-- On a leading tie, transfer the sliced payment comparison at this request. -/
abbrev PaymentTransfer (leading : Call → ElabScope → α) (payment : Call → ElabScope → β)
    (sc : ElabScope) (f : String) (args : List RawExpr) (i : Call) : Prop :=
  leading i sc = leading (.hoist (.call f args)) sc →
    Stays (paymentAt charges) i sc (paymentAt charges (.hoist (.call f args)) sc) →
    Stays payment i sc (payment (.hoist (.call f args)) sc)

/-- On two ties, transfer the strict comparison at the landed potential. -/
abbrev TrailingTransfer (C : Contract) (leading : Call → ElabScope → α)
    (payment : Call → ElabScope → β) (q : Call → ElabScope → γ)
    (sc : ElabScope) (f : String) (args : List RawExpr) (i : Call) : Prop :=
  leading i sc = leading (.hoist (.call f args)) sc →
    payment i sc = payment (.hoist (.call f args)) sc →
    Lowers (potential C) sc f args i → Lowers q sc f args i

private theorem assemble (first : Stays leading i sc (leading (.hoist (.call f args)) sc))
    (middle : PaymentTransfer leading payment sc f args i)
    (last : TrailingTransfer C leading payment q sc f args i)
    (slicedBound : Stays (paymentAt charges) i sc (paymentAt charges (.hoist (.call f args)) sc))
    (potentialBound : Lowers (potential C) sc f args i) :
    Lowers (pair (pair leading payment) q) sc f args i := by
  apply pays_iff.mp
  rcases first with drop | firstTie
  · exact .inl (pays_iff.mp (.inl drop))
  rcases middle firstTie slicedBound with drop | middleTie
  · exact .inl (pays_iff.mp (.inr ⟨firstTie, drop⟩))
  exact .inr ⟨Prod.ext firstTie middleTie, last firstTie middleTie potentialBound⟩

/-- The selected conversion requests its operand or one of its structural requests. -/
theorem conversion {a : RawExpr} (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    (keepLeading : TailCodings.Keeps g R) (keepPayment : OutputsKeep charges R)
    (within : ∀ a b, R a b → Within C a b)
    (enters : Enters sc f [a]) (selected : (Conversion.select C sc f [a]).isSome = true)
    (r : Requests C R a i)
    (transferLeading : TailCodings.Paid g f [a] i →
      Stays leading i sc (leading (.hoist (.call f [a])) sc))
    (transferPayment : PaymentTransfer leading payment sc f [a] i)
    (transferTrailing : TrailingTransfer C leading payment q sc f [a] i) :
    Lowers (pair (pair leading payment) q) sc f [a] i :=
  assemble (transferLeading (TailCodings.conversion count keepLeading a i enters selected r))
    transferPayment transferTrailing
    (TailPreparationPaymentCharges.Sliced.conversion keepPayment enters selected r)
    ((Tail.tail_boundsV2 C).conversion sc f a i enters selected (requests_mono within r))

/-- An ordinary call requests preparation of an argument. -/
theorem argument {a : RawExpr} (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    (keepLeading : TailCodings.Keeps g R) (keepPayment : OutputsKeep charges R)
    (within : ∀ a b, R a b → Within C a b)
    (d : Dispatched C sc f args) (ordinary : f ≠ callValueName) (ha : a ∈ args)
    (r : Requests C R a i)
    (transferLeading : TailCodings.Paid g f args i →
      Stays leading i sc (leading (.hoist (.call f args)) sc))
    (transferPayment : PaymentTransfer leading payment sc f args i)
    (transferTrailing : TrailingTransfer C leading payment q sc f args i) :
    Lowers (pair (pair leading payment) q) sc f args i :=
  assemble (transferLeading (TailCodings.argument count keepLeading a i d ordinary ha r))
    transferPayment transferTrailing
    (TailPreparationPaymentCharges.Sliced.argument keepPayment d ordinary ha r)
    ((Tail.tail_boundsV2 C).argument sc f args a i d ordinary ha (requests_mono within r))

/-- The left-to-right late copy reads the captured name. -/
theorem lateCopy (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    (T y x) (d : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (order : C.evalOrder.binaryLeftToRight = true)
    (known : f = "constructor" ∨ sc.funs.any (·.1 == f) = true)
    (transferLeading : TailCodings.Paid g f args (.stmt (.declMemory T y (some (.name x)))) →
      Stays leading (.stmt (.declMemory T y (some (.name x)))) sc (leading (.hoist (.call f args)) sc))
    (transferPayment : PaymentTransfer leading payment sc f args (.stmt (.declMemory T y (some (.name x)))))
    (transferTrailing : TrailingTransfer C leading payment q sc f args (.stmt (.declMemory T y (some (.name x))))) :
    Lowers (pair (pair leading payment) q) sc f args (.stmt (.declMemory T y (some (.name x)))) :=
  assemble (transferLeading (TailCodings.lateCopy count T y x d ordinary order known))
    transferPayment transferTrailing
    (TailPreparationPaymentCharges.Sliced.lateCopy T y x d ordinary order known)
    ((Tail.tail_boundsV2 C).lateCopy sc f args T y x d ordinary order known)

/-- A function-value result request keeps the entire source argument list. -/
theorem valueResult {h rest} (x w) (v : ValueCall C sc f args h rest)
    (transferLeading : TailCodings.value g (.callRet f args (some x) w false false true false) ≤
      g (.call f args) → Stays leading (.callRet f args (some x) w false false true false) sc
        (leading (.hoist (.call f args)) sc))
    (transferPayment : PaymentTransfer leading payment sc f args
      (.callRet f args (some x) w false false true false))
    (transferTrailing : TrailingTransfer C leading payment q sc f args
      (.callRet f args (some x) w false false true false)) :
    Lowers (pair (pair leading payment) q) sc f args (.callRet f args (some x) w false false true false) :=
  assemble (transferLeading (TailCodings.valueResult h rest x w v)) transferPayment transferTrailing
    (TailPreparationPaymentCharges.Sliced.valueResult x w v)
    ((Tail.tail_boundsV2 C).valueResult sc f args h rest x w v)

/-- Array-base preparation descends through the field operand of the sole argument. -/
theorem base {b : RawExpr} (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    (keepLeading : TailCodings.Keeps g R) (keepPayment : OutputsKeep charges R)
    (within : ∀ a b, R a b → Within C a b)
    (d : Dispatched C sc callValueName [.field b "push"]) (r : Requests C R b i)
    (transferLeading : TailCodings.Paid g callValueName [.field b "push"] i →
      Stays leading i sc (leading (.hoist (.call callValueName [.field b "push"])) sc))
    (transferPayment : PaymentTransfer leading payment sc callValueName [.field b "push"] i)
    (transferTrailing : TrailingTransfer C leading payment q sc callValueName [.field b "push"] i) :
    Lowers (pair (pair leading payment) q) sc callValueName [.field b "push"] i :=
  assemble (transferLeading (TailCodings.base count keepLeading b i d r)) transferPayment transferTrailing
    (TailPreparationPaymentCharges.Sliced.base keepPayment d r)
    ((Tail.tail_boundsV2 C).base sc b i d (requests_mono within r))

end Solidity.ElabKnotLaws.RankClosed.TailPreparationAssembly
