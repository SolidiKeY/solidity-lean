import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailPreparationPayment

/-!
# Loop payment at call-tail preparation sites, at any charges of calls

The five bounds of `TailPreparationPayment`, under the same guards, for `SlicePayment.paymentAt u`:
the payment in which a call of `f` costs `u f`.

* `lateCopy`, `valueResult`: at every `u`.
* `conversion`, `argument`, `base`: where the marker of byte literals is free
  (`u bytesLitName = 0`), for outputs `R` that do not raise `cost u` (`keep`). They also take
  `RequestsStay u`, the general form of `LoopPayment.requests_stays`. It is a hypothesis: proved here
  at the landed charges only (`requestsStay_landed`).

`Sliced` states the five at `sliced hoistWeights.call`, which also charges `#slice`. The condition on
`u` is discharged there; `RequestsStay` and `keep` stay hypotheses. At `hoistWeights.call` the five
give back the landed bounds (the examples at the end). `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges
open Semantics ElabV2 ElabV3 ElabAgree HoistCallTailDecreases CallArm
open LoopPayment (hoistWeights payment OutputsKeep)
open SlicePayment StatementLexLift

variable {u : String → Nat} {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {i : Call}

/-- **The general form of `LoopPayment.requests_stays`**: where byte literals are free, no request of
an expression is charged more than the expression, for outputs that do not raise `cost u`. -/
def RequestsStay (u : String → Nat) : Prop :=
  u bytesLitName = 0 → ∀ (C : Contract) (R : RawExpr → RawExpr → Prop),
    (∀ e a, R e a → cost u a ≤ cost u e) → ∀ (sc sc' : ElabScope) (e : RawExpr) (i : Call),
      Requests C R e i → Stays (paymentAt u) i sc' (paymentAt u (.hoist e) sc)

/-- At the landed charges it is the landed theorem. -/
theorem requestsStay_landed : RequestsStay hoistWeights.call := by
  intro _ C R keep sc sc' e i r
  rw [paymentAt_landed]
  exact LoopPayment.requests_stays keep r

private theorem request_stays (requests : RequestsStay u) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) {e : RawExpr} (r : Requests C R e i)
    (le : cost u e ≤ cost u (.call f args)) :
    Stays (paymentAt u) i sc (paymentAt u (.hoist (.call f args)) sc) :=
  stays_nat_iff.mpr (Nat.le_trans
    (stays_nat_iff.mp (requests literal C R keep sc sc e i r)) le)

/-! ## The bounds -/

/-- The selected conversion requests only the operand and its structural requests. -/
theorem conversion (requests : RequestsStay u) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) {a : RawExpr} (_ : Enters sc f [a])
    (_ : (Conversion.select C sc f [a]).isSome = true) (r : Requests C R a i) :
    Stays (paymentAt u) i sc (paymentAt u (.hoist (.call f [a])) sc) :=
  request_stays requests literal keep r
    (part_potential_le (withCalls u) (.call f [a]) a List.mem_cons_self)

/-- The ordinary argument preparation requests are paid by the source call. -/
theorem argument (requests : RequestsStay u) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) {a : RawExpr} (_ : Dispatched C sc f args)
    (_ : f ≠ callValueName) (ha : a ∈ args) (r : Requests C R a i) :
    Stays (paymentAt u) i sc (paymentAt u (.hoist (.call f args)) sc) :=
  request_stays requests literal keep r (part_potential_le (withCalls u) (.call f args) a ha)

/-- The late copy reads only the captured name and contains no loop, so it is free at every `u`. -/
theorem lateCopy (T y x) (_ : Dispatched C sc f args) (_ : f ≠ callValueName)
    (_ : C.evalOrder.binaryLeftToRight = true)
    (_ : f = "constructor" ∨ sc.funs.any (·.1 == f) = true) :
    Stays (paymentAt u) (.stmt (.declMemory T y (some (.name x)))) sc
      (paymentAt u (.hoist (.call f args)) sc) :=
  stays_nat_iff.mpr (show 0 ≤ cost u (.call f args) from Nat.zero_le _)

/-- The result request keeps the entire source argument list, at every `u`. -/
theorem valueResult {h rest} (x w) (_ : ValueCall C sc f args h rest) :
    Stays (paymentAt u) (.callRet f args (some x) w false false true false) sc
      (paymentAt u (.hoist (.call f args)) sc) := by
  apply stays_nat_iff.mpr
  simp only [paymentAt, exprPotential]
  exact Nat.le_add_left _ _

/-- Preparing the array base descends through the field operand of the sole argument. -/
theorem base (requests : RequestsStay u) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) {b : RawExpr}
    (_ : Dispatched C sc callValueName [.field b "push"]) (r : Requests C R b i) :
    Stays (paymentAt u) i sc
      (paymentAt u (.hoist (.call callValueName [.field b "push"])) sc) :=
  request_stays requests literal keep r (Nat.le_trans
    (part_potential_le (withCalls u) (.field b "push") b List.mem_cons_self)
    (part_potential_le (withCalls u) (.call callValueName [.field b "push"])
      (.field b "push") List.mem_cons_self))

/-! ## With `#slice` charged as its copy -/
namespace Sliced

/-- `LoopPayment.hoistWeights.call`, but `#slice` costs what `#sliceCopy` does. -/
local notation "charges" => sliced hoistWeights.call

/-- **The condition on the charges**: byte literals are free. -/
theorem literal : charges bytesLitName = 0 := by decide

/-- `conversion` at these charges. -/
theorem conversion (requests : RequestsStay charges)
    (keep : ∀ e a, R e a → cost charges a ≤ cost charges e) {a : RawExpr} (enters : Enters sc f [a])
    (selected : (Conversion.select C sc f [a]).isSome = true) (r : Requests C R a i) :
    Stays (paymentAt charges) i sc (paymentAt charges (.hoist (.call f [a])) sc) :=
  TailPreparationPaymentCharges.conversion requests literal keep enters selected r

/-- `argument` at these charges. -/
theorem argument (requests : RequestsStay charges)
    (keep : ∀ e a, R e a → cost charges a ≤ cost charges e) {a : RawExpr}
    (d : Dispatched C sc f args) (ordinary : f ≠ callValueName) (ha : a ∈ args)
    (r : Requests C R a i) :
    Stays (paymentAt charges) i sc (paymentAt charges (.hoist (.call f args)) sc) :=
  TailPreparationPaymentCharges.argument requests literal keep d ordinary ha r

/-- `lateCopy` at these charges. -/
theorem lateCopy (T y x) (d : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (order : C.evalOrder.binaryLeftToRight = true)
    (known : f = "constructor" ∨ sc.funs.any (·.1 == f) = true) :
    Stays (paymentAt charges) (.stmt (.declMemory T y (some (.name x)))) sc
      (paymentAt charges (.hoist (.call f args)) sc) :=
  TailPreparationPaymentCharges.lateCopy T y x d ordinary order known

/-- `valueResult` at these charges. -/
theorem valueResult {h rest} (x w) (v : ValueCall C sc f args h rest) :
    Stays (paymentAt charges) (.callRet f args (some x) w false false true false) sc
      (paymentAt charges (.hoist (.call f args)) sc) :=
  TailPreparationPaymentCharges.valueResult x w v

/-- `base` at these charges. -/
theorem base (requests : RequestsStay charges)
    (keep : ∀ e a, R e a → cost charges a ≤ cost charges e) {b : RawExpr}
    (d : Dispatched C sc callValueName [.field b "push"]) (r : Requests C R b i) :
    Stays (paymentAt charges) i sc
      (paymentAt charges (.hoist (.call callValueName [.field b "push"])) sc) :=
  TailPreparationPaymentCharges.base requests literal keep d r

end Sliced

/-! ## The landed charges

Each bound of `TailPreparationPayment`, from the one above at `hoistWeights.call`. -/
section Landed

example (keep : OutputsKeep R) {a : RawExpr} (enters : Enters sc f [a])
    (selected : (Conversion.select C sc f [a]).isSome = true) (r : Requests C R a i) :
    Stays payment i sc (payment (.hoist (.call f [a])) sc) :=
  paymentAt_landed ▸ conversion requestsStay_landed (by decide) keep enters selected r

example (keep : OutputsKeep R) {a : RawExpr} (d : Dispatched C sc f args)
    (ordinary : f ≠ callValueName) (ha : a ∈ args) (r : Requests C R a i) :
    Stays payment i sc (payment (.hoist (.call f args)) sc) :=
  paymentAt_landed ▸ argument requestsStay_landed (by decide) keep d ordinary ha r

example (T y x) (d : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (order : C.evalOrder.binaryLeftToRight = true)
    (known : f = "constructor" ∨ sc.funs.any (·.1 == f) = true) :
    Stays payment (.stmt (.declMemory T y (some (.name x)))) sc
      (payment (.hoist (.call f args)) sc) :=
  paymentAt_landed ▸ lateCopy T y x d ordinary order known

example {h rest} (x w) (v : ValueCall C sc f args h rest) :
    Stays payment (.callRet f args (some x) w false false true false) sc
      (payment (.hoist (.call f args)) sc) :=
  paymentAt_landed ▸ valueResult x w v

example (keep : OutputsKeep R) {b : RawExpr}
    (d : Dispatched C sc callValueName [.field b "push"]) (r : Requests C R b i) :
    Stays payment i sc (payment (.hoist (.call callValueName [.field b "push"])) sc) :=
  paymentAt_landed ▸ base requestsStay_landed (by decide) keep d r

end Landed

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.requestsStay_landed' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requestsStay_landed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.conversion' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conversion
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.argument' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms argument
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.lateCopy' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lateCopy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.valueResult' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms valueResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.base' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.Sliced.conversion' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.conversion
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.Sliced.argument' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.argument
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.Sliced.lateCopy' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.lateCopy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.Sliced.valueResult' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.valueResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges.Sliced.base' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.base

end Solidity.ElabKnotLaws.RankClosed.TailPreparationPaymentCharges
