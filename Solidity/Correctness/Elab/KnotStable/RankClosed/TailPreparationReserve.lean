import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailPreparationAssembly

/-!
# Call-tail preparation requests at the reserved rank

`rank C` is `pair (pair (value leading) (value payment)) (refined C)`: the leading count and the sliced
loop payment, each with the reserve of `DispatchReserve.held` at `#callValue`, before
`FreshCallValue.refined C`. `conversion`, `argument`, `lateCopy`, `valueResult` and `base` are the
theorems of `TailPreparationAssembly` at this rank, each with its guards and without its transfers.

* The count premises of the assembly are at the unreserved charge `LeadingCount.lead sc` (`tailCount`,
  `Kept.total`), and its payment premise at `sliced hoistWeights.call` (`Kept.sliced`). The reserved
  components are bounded at the request itself, not from the unreserved bounds: that step
  (`DispatchReserve.transfer_reserve`) needs a bound on the reserve a request adds.
* No request of an argument is a result or holds a call statement (`requests_plain`), so there both
  components are the unreserved ones at the charge that holds the reserve.
* `valueResult` compares the head of the result with the charge of the call (`head_le`).
* Every parent is a hoist, so `RefinedPotential.transfer_hoist` gives the last component.

`Kept C R sc` holds what is assumed of the output relation `R`; `lateCopy` and `valueResult` do not
use it. It is proved for no knot here: that, and the use of the five results in `TailAlignedRoute`, is
for `et3r-rank-open-discharge`. `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailPreparationReserve
open Semantics ElabV2 ElabV3 ElabAgree HoistCallTailDecreases CallArm
open DispatchReserve (value held charge leading payment)
open FreshCallValue (refined)
open LoopPayment (hoistWeights)
open LoopPaymentCharges (OutputsKeep)
open OutputCodings (count)
open RankPotential (Within)
open SlicePayment (paymentAt sliced)
open StatementLexLift (Stays stays_nat_iff)
open TailLexLift (pair)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {i : Call}

/-- **The nested rank at the reserved components.** -/
noncomputable abbrev rank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value leading) (value payment)) (refined C)

/-- The charge of the leading count in `sc`, with its reserve of one at `#callValue`. -/
noncomputable abbrev leadCharge (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (LeadingCount.lead sc)

/-- The charge of the payment, with its reserve of three at `#callValue`. -/
noncomputable abbrev payCharge : String → Nat :=
  charge (· = callValueName) 3 (sliced hoistWeights.call)

/-- **What is assumed of a hoisted output** at the scope `sc`: no more weight, and no more of the leading
count and of the payment. Only the premises of `TailPreparationAssembly` need `total` and `sliced`; the
reserved components are bounded from `leading` and `payment`. `OutputRelation.outputsWithin_scoped` is about
the path count `OutputCodings.count`, not about the sum in `total`. -/
structure Kept (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop where
  within : ∀ a b, R a b → Within C a b
  /-- The unreserved charge summed over all calls, as `TailCodings.TailCount` asks. -/
  total : TailCodings.Keeps (TailCodings.count (LeadingCount.lead sc)) R
  /-- The reserved count, along one path. -/
  leading : TailCodings.Keeps (count (leadCharge sc)) R
  /-- The sliced payment, which `TailPreparationAssembly` asks. -/
  sliced : OutputsKeep (sliced hoistWeights.call) R
  /-- The payment with the reserve. -/
  payment : OutputsKeep payCharge R

/-! ## The conditions on the charges -/

/-- **The premise `TailCount` at the scoped leading charge**: byte literals and declared names are free. -/
theorem tailCount (sc : ElabScope) :
    TailCodings.TailCount (TailCodings.Declared sc) (TailCodings.count (LeadingCount.lead sc)) :=
  (TailCodings.count_tail_iff _).mpr
    ⟨LeadingCount.lead_other (by decide), fun _ known => LeadingCount.lead_declared known⟩

/-- The reserve keeps the conditions under which a request counts no more than its expression. -/
private theorem conditions (sc : ElabScope) : TryPushCodings.Conditions (count (leadCharge sc)) :=
  (DispatchReserve.reserved_passes
    (fun f written same => DispatchReserve.callable_written f written (.inl same)) sc).2

private theorem literal_free : payCharge bytesLitName = 0 :=
  (if_neg (by decide)).trans LoopPaymentCharges.charges_sliced.literal

/-- **The head of a call costs no more than the call**: as much at `#callValue`, and nothing at any
other name. -/
theorem head_le (r : Nat) (u : ElabScope → String → Nat) (p : DispatchReserve.Part) (f : String) :
    (held r u p sc).head f ≤ (held r u p sc).w.call f := by
  by_cases same : f = callValueName
  · subst same; exact Nat.le_of_eq DispatchReserve.held_enter.symm
  · rw [held, (DispatchReserve.scheme_call f).2, if_neg same]; exact Nat.zero_le _

/-! ## The requests of an argument -/

/-- **An argument requests a hoist, or a statement without a call statement in it.** -/
theorem requests_plain {a : RawExpr} (r : Requests C R a i) :
    (∃ e, i = .hoist e) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep DispatchReserve.roots = [] := by
  induction r with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated h =>
    refine .inr ⟨_, rfl, ?_⟩
    cases h with
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, DispatchReserve.roots]
    | assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, DispatchReserve.roots]

/-- The reserved leading count at a request of an argument, below a call that counts the argument. -/
private theorem leading_stays (kept : Kept C R sc) {a : RawExpr} (r : Requests C R a i)
    (le : count (leadCharge sc) a ≤ count (leadCharge sc) (.call f args)) :
    Stays (value leading) i sc (value leading (.hoist (.call f args)) sc) := by
  have low := Nat.le_trans (TryPushCodings.requests_le (conditions sc) kept.leading r) le
  refine stays_nat_iff.mpr ?_
  rcases requests_plain r with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
  · exact low
  · refine DispatchReserve.statement_le_iff.mpr ?_
    rw [none]
    simpa [held, DispatchReserve.scheme, LoopCodings.most] using low

/-- The reserved payment at a request of an argument, from the bound at the charge with the reserve. -/
private theorem payment_stays {a : RawExpr} (r : Requests C R a i)
    (low : Stays (paymentAt payCharge) i sc (paymentAt payCharge (.hoist (.call f args)) sc)) :
    Stays (value payment) i sc (value payment (.hoist (.call f args)) sc) := by
  rw [stays_nat_iff, (DispatchReserve.general _ _ _).2 (requests_plain r)]
  exact Nat.le_trans (stays_nat_iff.mp low) (DispatchReserve.general _ _ _).1

/-- The late copy reads a name, so it costs nothing at the reserved components. -/
private theorem copy_stays (r : Nat) (u : ElabScope → String → Nat) (p : DispatchReserve.Part)
    (T y x) (n : Nat) : Stays (value (held r u p)) (.stmt (.declMemory T y (some (.name x)))) sc n := by
  refine stays_nat_iff.mpr (DispatchReserve.statement_le_iff.mpr ?_)
  simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, RawStmt.exprs, DispatchReserve.roots, LoopCodings.peak,
    LoopCodings.most, ElabLoopMeasure.stmtCount, exprPotential,
    show (held r u p sc).w.atom = 0 from (DispatchReserve.scheme_light ..).atom]

/-- A drop of the landed potential below the hoist of a call is one of `refined C`. -/
private theorem trailing : TailPreparationAssembly.TrailingTransfer C (value leading) (value payment)
    (refined C) sc f args i := fun _ _ low => RefinedPotential.transfer_hoist low

/-! ## The five results -/

/-- **The selected conversion** requests its operand or one of its structural requests. -/
theorem conversion (kept : Kept C R sc) {a : RawExpr} (enters : Enters sc f [a])
    (selected : (Conversion.select C sc f [a]).isSome = true) (r : Requests C R a i) :
    Lowers (rank C) sc f [a] i :=
  TailPreparationAssembly.conversion (tailCount sc) kept.total kept.sliced kept.within enters selected r
    (fun _ => leading_stays kept r ((conditions sc).mem (e := .call f [a]) (.head _)))
    (fun _ _ => payment_stays r
      (TailPreparationPaymentCharges.conversion literal_free kept.payment enters selected r))
    trailing

/-- **An ordinary call** requests preparation of an argument. -/
theorem argument (kept : Kept C R sc) {a : RawExpr} (d : Dispatched C sc f args)
    (ordinary : f ≠ callValueName) (ha : a ∈ args) (r : Requests C R a i) :
    Lowers (rank C) sc f args i :=
  TailPreparationAssembly.argument (tailCount sc) kept.total kept.sliced kept.within d ordinary ha r
    (fun _ => leading_stays kept r ((conditions sc).mem (e := .call f args) ha))
    (fun _ _ => payment_stays r
      (TailPreparationPaymentCharges.argument literal_free kept.payment d ordinary ha r))
    trailing

/-- **The left-to-right late copy** reads the captured name, which costs nothing. -/
theorem lateCopy (T y x) (d : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (order : C.evalOrder.binaryLeftToRight = true)
    (known : f = "constructor" ∨ sc.funs.any (·.1 == f) = true) :
    Lowers (rank C) sc f args (.stmt (.declMemory T y (some (.name x)))) :=
  TailPreparationAssembly.lateCopy (tailCount sc) T y x d ordinary order known
    (fun _ => copy_stays ..) (fun _ _ => copy_stays ..) trailing

/-- **A function-value result** keeps the source arguments, and its head costs no more than the call. -/
theorem valueResult {h rest} (x w) (v : ValueCall C sc f args h rest) :
    Lowers (rank C) sc f args (.callRet f args (some x) w false false true false) :=
  TailPreparationAssembly.valueResult (g := TailCodings.count (LeadingCount.lead sc)) x w v
    (fun _ => stays_nat_iff.mpr (DispatchReserve.hoist_callRet_iff.mpr (head_le ..)))
    (fun _ _ => stays_nat_iff.mpr (DispatchReserve.hoist_callRet_iff.mpr (head_le ..)))
    trailing

/-- **Array-base preparation** descends through the field operand of the sole argument. -/
theorem base (kept : Kept C R sc) {b : RawExpr}
    (d : Dispatched C sc callValueName [.field b "push"]) (r : Requests C R b i) :
    Lowers (rank C) sc callValueName [.field b "push"] i :=
  TailPreparationAssembly.base (tailCount sc) kept.total kept.sliced kept.within d r
    (fun _ => leading_stays kept r (Nat.le_trans ((conditions sc).mem (e := .field b "push") (.head _))
      ((conditions sc).mem (e := .call callValueName [.field b "push"]) (.head _))))
    (fun _ _ => payment_stays r (TailPreparationPaymentCharges.base literal_free kept.payment d r))
    trailing

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationReserve.conversion' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conversion
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationReserve.argument' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms argument
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationReserve.lateCopy' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lateCopy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationReserve.valueResult' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms valueResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailPreparationReserve.base' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base

end Solidity.ElabKnotLaws.RankClosed.TailPreparationReserve
