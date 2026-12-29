import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# Preparing a source loop does not raise the dispatch reserve

`LoopPrepared` runs three passes on a source `while`, `for` or `do`-`while` loop before it is lowered:
named arguments, function values, and conversions of fixed bytes. `value_prepared` shows that the
prepared loop costs at most the loop at `DispatchReserve.value`, at the same scope, if the
passes do not raise the largest charge of an expression (`LoopCodings.PassesKeep`). The other parts of
the component are equal:

* the calls that call statements make (`roots_prepared`): the loop makes none itself, and the passes
  keep its blocks;
* the count of source loops (`count_prepared`), for any statement.

`leading_prepared` and `payment_prepared` discharge the premise at the leading count with a reserve of
one and at the payment with a reserve of three, for a reserve at any names outside
`TryPushCodings.Written` and for any charge of heads. `held_prepared` is the case of
`DispatchReserve.leading` and `DispatchReserve.payment`, and `raised_prepared` that of the raised form,
with `callable_prepared` at `Callable`.

This is a bound (`≤`) from the source loop to the prepared one only. The step from the prepared
loop to the statements that it is lowered to is not treated here, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementLoopPrepareReserve
open Semantics ElabAgree StmtDecreases DispatchReserve
open ElabV3 (exprPotential)
open ElabLoopMeasure (stmtCount controlCount_eq)
open LoopCodings (PassesKeep)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)

variable [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt}
  {S : ElabScope → Scheme} {K : String → Prop}

/-! ## What the passes keep -/

/-- The passes keep the nested statements. -/
theorem blocks_prepared (prep : LoopPrepared C sc Γ s s') : s'.blocks = s.blocks := by
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  exact (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
    ((RawStmt.mapExprsM_blocks _ _ _ fns).trans (RawStmt.mapExprsM_blocks _ _ _ named))

private theorem control_prepared (prep : LoopPrepared C sc Γ s s') : s'.control = s.control := by
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  exact (bytes_control bytes).trans ((mapExprs_control fns).trans (mapExprs_control named))

/-- The passes keep the count of source loops. -/
theorem count_prepared (prep : LoopPrepared C sc Γ s s') : stmtCount s' = stmtCount s := by
  rw [← controlCount_eq, control_prepared prep, controlCount_eq]

/-- **The passes keep the calls that the call statements in a source loop make.** -/
theorem roots_prepared (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    s'.flatMapDeep roots = s.flatMapDeep roots := by
  have control := control_prepared prep
  have own : roots s' = roots s := by
    cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
  rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq, own, blocks_prepared prep]

/-! ## The component -/

/-- **Preparing a source loop does not raise the component of a scheme**, if the passes do not raise
the largest charge of an expression. -/
theorem value_prepared (source : sourceLoop s = true)
    (keep : PassesKeep C (exprPotential (S sc).w) sc Γ s) (prep : LoopPrepared C sc Γ s s') :
    value S (.stmt s') sc ≤ value S (.stmt s) sc := by
  have := keep s' prep
  simp only [value, Scheme.weight, roots_prepared source prep, count_prepared prep]
  omega

/-- **The leading count with a reserve of one at `K`**, at any charge `h` of heads. -/
theorem leading_prepared (out : ∀ f, TryPushCodings.Written f → ¬ K f) (h : ElabScope → String → Nat)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    let S := fun sc => scheme (charge K 1 (LeadingCount.lead sc)) (h sc) .leading
    value S (.stmt s') sc ≤ value S (.stmt s) sc :=
  value_prepared source (PassCodings.passesKeep (reserved_passes out sc).2 sc s) prep

/-- **The payment with a reserve of three at `K`**, at any charge `h` of heads. -/
theorem payment_prepared (out : ∀ f, TryPushCodings.Written f → ¬ K f) (h : ElabScope → String → Nat)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    let S := fun sc => scheme (charge K 3 (sliced hoistWeights.call)) (h sc) .payment
    value S (.stmt s') sc ≤ value S (.stmt s) sc :=
  value_prepared source (PassPaymentCharges.passes_keep (reserved_passes out sc).1 sc s) prep

/-- **At the reserved form**: neither `DispatchReserve.leading` nor `DispatchReserve.payment` rises
when a source loop is prepared. -/
theorem held_prepared (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    value leading (.stmt s') sc ≤ value leading (.stmt s) sc ∧
      value payment (.stmt s') sc ≤ value payment (.stmt s) sc :=
  have out (f : String) (h : TryPushCodings.Written f) : ¬ f = callValueName :=
    fun eq => callable_written f h (.inl eq)
  ⟨leading_prepared out _ source prep, payment_prepared out _ source prep⟩

/-- **At the raised form**, for a reserve at names outside `Written`. -/
theorem raised_prepared (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    value (raised K 1 LeadingCount.lead .leading) (.stmt s') sc ≤
        value (raised K 1 LeadingCount.lead .leading) (.stmt s) sc ∧
      value (raised K 3 (fun _ => sliced hoistWeights.call) .payment) (.stmt s') sc ≤
        value (raised K 3 (fun _ => sliced hoistWeights.call) .payment) (.stmt s) sc :=
  ⟨leading_prepared out _ source prep, payment_prepared out _ source prep⟩

/-- `raised_prepared` at `Callable`. -/
theorem callable_prepared (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    value (raised Callable 1 LeadingCount.lead .leading) (.stmt s') sc ≤
        value (raised Callable 1 LeadingCount.lead .leading) (.stmt s) sc ∧
      value (raised Callable 3 (fun _ => sliced hoistWeights.call) .payment) (.stmt s') sc ≤
        value (raised Callable 3 (fun _ => sliced hoistWeights.call) .payment) (.stmt s) sc :=
  raised_prepared callable_written source prep

-- A `while`, a `for` and a `do`-`while` loop, each with `b == c` for a `bytes4` `b` and a `bytes8` `c`
-- as its condition and a call statement of `#callValue` in its body, go through the passes, which
-- widen `b` and keep the call.
#guard
  let C : Contract := { vars := [] }
  let Γ : ECtx := [("b", .val .uint 32 [("#bytes", 4)]), ("c", .val .uint 64 [("#bytes", 8)])]
  let c : RawExpr := .binop .eqB (.name "b") (.name "c")
  let b : List RawStmt := [.call (.name callValueName) [.name "g"]]
  [.whileLoop {} c b, .forLoop {} [] (some c) [] b, .doWhile {} b c].all fun s =>
    match do bytesStmt C Γ (← (← s.mapExprsM (RawExpr.orderNamed [])).mapExprsM (fnPure C Γ)) with
    | .ok s' => (dbgTraceVal (repr s'.exprs).pretty) != (repr s.exprs).pretty && (s'.flatMapDeep roots).length == 1
    | .error e => dbgTrace e fun _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopPrepareReserve.value_prepared' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_prepared
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopPrepareReserve.held_prepared' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_prepared
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopPrepareReserve.raised_prepared' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_prepared

end Solidity.ElabKnotLaws.RankClosed.StatementLoopPrepareReserve
