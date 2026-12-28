import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValuePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-! # Payment at the clashing `#callValue` capture, at other charges of calls

The results of `FreshCallValuePayment` with `SlicePayment.paymentAt u` in place of
`LoopPayment.payment`, for charges `u` of calls that are zero at `callValueName`.

* `loop_le`: the generated call, in both result shapes, is charged no more than its parent.
  `free_of_loop_le`: where a result is assigned, that bound needs the condition on `u`.
* `lift_capturePays`, `reached_drop`: the capture decreases with `paymentAt u` between a leading
  component that meets `CaptureStays` and a trailing one that meets `CapturePays`.
* `sliced_loop_le`, `sliced_capturePays`, `sliced_refined_capturePays`, `sliced_reached_drop`: the
  same at `sliced hoistWeights.call`; the last three have the landed coding count in front.

The trailing `CapturePays` stays a hypothesis, except at `refined`, where it is landed. No final
potential is chosen, and `Solidity.Goals.elabKernelTotal` stays open. -/
namespace Solidity.ElabKnotLaws.RankClosed.FreshCallValuePaymentCharges
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open FreshCallValue LoopCodings
open ElabV3 (exprPotential exprPotentials argument_le)
open LoopPayment (hoistWeights payment)
open SlicePayment (withCalls cost stmtCost paymentAt paymentAt_landed sliced)
open StatementLexLift (pair rel_iff)
open FreshCallValuePayment (CaptureStays coding_stays)

variable [FreshNames]
variable {u : String → Nat} {C : Contract} {sc : ElabScope} {e : RawExpr} {as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

/-- Where `#callValue` is free, neither a statement call nor the assignment of its result is charged
more than the parent's arguments. -/
theorem loop_le (free : u callValueName = 0) :
    paymentAt u (.stmt (candidateCall res as callValueName)) sc ≤
      paymentAt u (.callRet callValueName (e :: as) res w false false rn sf) sc := by
  have args : most (cost u) as ≤ exprPotentials (withCalls u) (e :: as) :=
    most_le.mpr fun a ha => argument_le (withCalls u) (List.mem_cons_of_mem _ ha)
  have tail : exprPotentials (withCalls u) as ≤ exprPotentials (withCalls u) (e :: as) := by
    rw [exprPotentials]
    exact Nat.le_max_right _ _
  change stmtCost u (candidateCall res as callValueName) ≤ exprPotentials (withCalls u) (e :: as)
  rcases res with _ | ⟨x, q⟩ <;>
    simp [candidateCall, stmtCost, peak, RawStmt.exprs, most, ElabLoopMeasure.stmtCount,
      exprPotential, show (withCalls u).atom = 0 from rfl,
      show (withCalls u).call callValueName = 0 from free, args, tail]

/-- **The condition is necessary** where a result is assigned: the bound at one free receiver,
without further arguments, already makes `#callValue` free. -/
theorem free_of_loop_le {r : Var × PrimTy}
    (h : paymentAt u (.stmt (candidateCall (some r) [] callValueName)) sc ≤
      paymentAt u (.callRet callValueName [.num 0] (some r) w false false rn sf) sc) :
    u callValueName = 0 := by
  simpa [paymentAt, stmtCost, candidateCall, peak, RawStmt.exprs, most, ElabLoopMeasure.stmtCount,
    exprPotential, exprPotentials, show (withCalls u).atom = 0 from rfl,
    show (withCalls u).call callValueName = u callValueName from rfl] using h

/-- At the landed charges, `loop_le` is the landed bound. -/
example : payment (.stmt (candidateCall res as callValueName)) sc ≤
    payment (.callRet callValueName (e :: as) res w false false rn sf) sc :=
  paymentAt_landed ▸ loop_le (u := hoistWeights.call) (by decide)

variable {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
  {d : Call → ElabScope → α} {q : Call → ElabScope → β}

/-- A trailing decrease pays for the capture behind the leading charge and `paymentAt u`. -/
theorem lift_capturePays (free : u callValueName = 0) (leading : CaptureStays C d)
    (trailing : CapturePays C q) :
    CapturePays C (fun i sc => (pair d (paymentAt u) i sc, q i sc)) := by
  intro sc e as res w rn sf undeclared top selected
  have first := leading sc e as res w rn sf undeclared top selected
  have last := trailing sc e as res w rn sf undeclared top selected
  refine Prod.lex_def.mpr ?_
  rcases Nat.lt_or_eq_of_le (loop_le (sc := sc) (e := e) (as := as) (res := res) (w := w) (rn := rn)
    (sf := sf) free) with low | same
  · exact .inl (rel_iff.mpr (.of_stays first low))
  · exact first.imp (fun first => rel_iff.mpr (.first first)) fun first =>
      ⟨Prod.ext first same, last⟩

/-- A successful selection containing the self call decreases with `paymentAt u` in the middle. -/
theorem reached_drop (free : u callValueName = 0)
    (leading : CaptureStays C d) (trailing : CapturePays C q)
    (run : Returned (callValueSelect C e as res w rn) sc st memo (.inr (ss, Γ)) st₁ m₁)
    (self : candidateCall res as callValueName ∈ ss)
    (undeclared : Undeclared sc) (top : sc.top = false)
    (scalar : memoryCall C st.1 e res = false) :
    WellFoundedRelation.rel
      (pair d (paymentAt u) (.stmt (candidateCall res as callValueName)) sc,
        q (.stmt (candidateCall res as callValueName)) sc)
      (pair d (paymentAt u) (.callRet callValueName (e :: as) res w false false rn sf) sc,
        q (.callRet callValueName (e :: as) res w false false rn sf) sc) := by
  obtain ⟨_, _, _, ty, selects, _⟩ := self_run run self
  exact lift_capturePays free leading trailing sc e as res w rn sf undeclared top
    ⟨_, ty, selects, scalar⟩

/-! ## The charges that also count `#slice` -/

omit [FreshNames] in
/-- `#callValue` is free at `sliced hoistWeights.call`. -/
theorem sliced_free : sliced hoistWeights.call callValueName = 0 := by decide

/-- `loop_le` at `sliced hoistWeights.call`, without a condition. -/
theorem sliced_loop_le :
    paymentAt (sliced hoistWeights.call) (.stmt (candidateCall res as callValueName)) sc ≤
      paymentAt (sliced hoistWeights.call)
        (.callRet callValueName (e :: as) res w false false rn sf) sc :=
  loop_le sliced_free

/-- Lift a trailing capture inequality behind the landed coding count and the sliced payment. -/
theorem sliced_capturePays (trailing : CapturePays C q) :
    CapturePays C (fun i sc => (pair (CallCodings.count CallCodings.coding)
      (paymentAt (sliced hoistWeights.call)) i sc, q i sc)) :=
  lift_capturePays sliced_free (coding_stays C) trailing

/-- The clashing capture decreases at the coding count, the sliced payment and `refined`. -/
theorem sliced_refined_capturePays (C : Contract) :
    CapturePays C (fun i sc => (pair (CallCodings.count CallCodings.coding)
      (paymentAt (sliced hoistWeights.call)) i sc, refined C i sc)) :=
  sliced_capturePays (refined_pays C)

/-- `reached_drop` behind the landed coding count and the sliced payment. -/
theorem sliced_reached_drop (trailing : CapturePays C q)
    (run : Returned (callValueSelect C e as res w rn) sc st memo (.inr (ss, Γ)) st₁ m₁)
    (self : candidateCall res as callValueName ∈ ss)
    (undeclared : Undeclared sc) (top : sc.top = false)
    (scalar : memoryCall C st.1 e res = false) :
    WellFoundedRelation.rel
      (pair (CallCodings.count CallCodings.coding) (paymentAt (sliced hoistWeights.call))
          (.stmt (candidateCall res as callValueName)) sc,
        q (.stmt (candidateCall res as callValueName)) sc)
      (pair (CallCodings.count CallCodings.coding) (paymentAt (sliced hoistWeights.call))
          (.callRet callValueName (e :: as) res w false false rn sf) sc,
        q (.callRet callValueName (e :: as) res w false false rn sf) sc) :=
  reached_drop sliced_free (coding_stays C) trailing run self undeclared top scalar

end Solidity.ElabKnotLaws.RankClosed.FreshCallValuePaymentCharges
