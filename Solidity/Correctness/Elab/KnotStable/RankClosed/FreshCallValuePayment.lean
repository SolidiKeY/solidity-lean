import Solidity.Correctness.Elab.KnotStable.RankClosed.CallCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-! Payment at the clashing capture of an undeclared `#callValue`.
`coding_le` and `loop_le` cover both result shapes of the generated call.
`lift_capturePays` combines the local leading bound and loop bound with a trailing decrease.
`reached_drop` applies this comparison to the selection trace. -/
namespace Solidity.ElabKnotLaws.RankClosed.FreshCallValuePayment
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open FreshCallValue LoopCodings
open ElabV3 (exprPotential exprPotentials argument_le)
open LoopPayment (hoistWeights hoistLoops payment stmtPayment)
open StatementLexLift (pair Stays stays_nat_iff)

variable [FreshNames]
variable {C : Contract} {sc : ElabScope} {e : RawExpr} {as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

/-- The landed call count of the generated statement is bounded by the parent's arguments. -/
theorem coding_le :
    CallCodings.count CallCodings.coding (.stmt (candidateCall res as callValueName)) sc ≤
      CallCodings.count CallCodings.coding
        (.callRet callValueName (e :: as) res w false false rn sf) sc := by
  let p := CallCodings.coding sc
  have absent : CallCodings.coders.contains callValueName = false := by decide
  have free : p callValueName = false := by
    change (CallCodings.coders.contains callValueName && _) = false
    rw [absent]
    rfl
  have args : most (calls p) as ≤ callsList p (e :: as) :=
    most_le.mpr fun a ha => calls_tuples p (e :: as) a (List.mem_cons_of_mem _ ha)
  have tail : callsList p as ≤ callsList p (e :: as) := by
    rw [callsList]
    exact Nat.le_add_left _ _
  change peak (calls p) (candidateCall res as callValueName) ≤ callsList p (e :: as)
  rcases res with _ | ⟨x, q⟩ <;>
    simp [candidateCall, peak, RawStmt.exprs, most, calls, free, args, tail]

/-- Neither a statement call nor the assignment of its result adds loop charge at this name. -/
theorem loop_le :
    payment (.stmt (candidateCall res as callValueName)) sc ≤
      payment (.callRet callValueName (e :: as) res w false false rn sf) sc := by
  have args : most hoistLoops as ≤ exprPotentials hoistWeights (e :: as) :=
    most_le.mpr fun a ha => argument_le hoistWeights (List.mem_cons_of_mem _ ha)
  have tail : exprPotentials hoistWeights as ≤ exprPotentials hoistWeights (e :: as) := by
    rw [exprPotentials]
    exact Nat.le_max_right _ _
  have free : hoistWeights.call callValueName = 0 := by decide
  change stmtPayment (candidateCall res as callValueName) ≤ exprPotentials hoistWeights (e :: as)
  rcases res with _ | ⟨x, q⟩ <;>
    simp [candidateCall, stmtPayment, peak, RawStmt.exprs, most, ElabLoopMeasure.stmtCount,
      exprPotential, show hoistWeights.atom = 0 from rfl, free, args, tail]

variable {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
  {d : Call → ElabScope → α} {q : Call → ElabScope → β}

/-- The leading charge can fall or stay equal at the site described by `CapturePays`. -/
def CaptureStays (C : Contract) (d : Call → ElabScope → α) : Prop :=
  ∀ (sc : ElabScope) (e : RawExpr) (as : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (rn sf : Bool), Undeclared sc → sc.top = false →
    (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
    Stays d (.stmt (candidateCall res as callValueName)) sc
      (d (.callRet callValueName (e :: as) res w false false rn sf) sc)

/-- The landed coding count meets the local leading bound at any capture clash. -/
theorem coding_stays (C : Contract) : CaptureStays C (CallCodings.count CallCodings.coding) :=
  fun _ _ _ _ _ _ _ _ _ _ => stays_nat_iff.mpr coding_le

/-- A trailing decrease pays for the capture behind the leading and loop charges. -/
theorem lift_capturePays (leading : CaptureStays C d) (trailing : CapturePays C q) :
    CapturePays C (fun i sc => (pair d payment i sc, q i sc)) := by
  intro sc e as res w rn sf undeclared top selected
  have front := LoopPayment.middle_stays (leading sc e as res w rn sf undeclared top selected)
    (stays_nat_iff.mpr (loop_le (e := e) (w := w) (rn := rn) (sf := sf)))
  exact Prod.lex_def.mpr (front.imp_right fun same =>
    ⟨same, trailing sc e as res w rn sf undeclared top selected⟩)

/-- Lift a trailing capture inequality behind the landed coding and loop charges. -/
theorem coding_capturePays (trailing : CapturePays C q) :
    CapturePays C (fun i sc => (pair (CallCodings.count CallCodings.coding) payment i sc, q i sc)) :=
  lift_capturePays (coding_stays C) trailing

/-- The clashing capture decreases at the three charges ending in `refined`. -/
theorem refined_capturePays (C : Contract) :
    CapturePays C (fun i sc =>
      (pair (CallCodings.count CallCodings.coding) payment i sc, refined C i sc)) :=
  coding_capturePays (refined_pays C)

/-- A successful selection containing the self call gives the exact trace needed by the lift. -/
theorem reached_drop
    (leading : CaptureStays C d) (trailing : CapturePays C q)
    (run : Returned (callValueSelect C e as res w rn) sc st memo (.inr (ss, Γ)) st₁ m₁)
    (self : candidateCall res as callValueName ∈ ss)
    (undeclared : Undeclared sc) (top : sc.top = false)
    (scalar : memoryCall C st.1 e res = false) :
    WellFoundedRelation.rel
      (pair d payment (.stmt (candidateCall res as callValueName)) sc,
        q (.stmt (candidateCall res as callValueName)) sc)
      (pair d payment (.callRet callValueName (e :: as) res w false false rn sf) sc,
        q (.callRet callValueName (e :: as) res w false false rn sf) sc) := by
  obtain ⟨_, _, _, ty, selects, _⟩ := self_run run self
  exact lift_capturePays leading trailing sc e as res w rn sf undeclared top ⟨_, ty, selects, scalar⟩

end Solidity.ElabKnotLaws.RankClosed.FreshCallValuePayment
