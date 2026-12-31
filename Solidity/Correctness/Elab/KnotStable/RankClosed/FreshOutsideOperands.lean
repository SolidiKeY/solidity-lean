import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValuePaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.LeadingCount
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallValueOutside

/-!
# Operand bounds for an undeclared `#callValue` parent

`kept` proves `Keep` for the reached capture, destination, named call, callee declaration
and external member call at scoped leading and payment charges. The reached comparisons for
`memoryChain`, `captured` and `clash` remain open hypotheses.

For some `FreshNames`, the unreserved leading count rises at a captured call whose fresh name
spells `abi.encode`. See `DispatchReserve.fresh_count_rises` for a witness in a scope declaring
`#callValue`. For a clashing result assignment with receiver `.num 0` and no further arguments,
`FreshCallValuePaymentCharges.free_of_loop_le` shows that payment non-rise requires a zero
payment charge for `#callValue`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.FreshOutsideOperands
open Semantics ElabV2 ElabAgree.CallDispatchConditional CallArm
open ElabAgree (DispatchNames MemoryDispatchInput)
open ElabV3 (argument_le exprPotentials potentials_le)
open EncoderCodings (stmtCount)
open FreshCallValue (memoryCall Selects)
open NestedCallValueOutside (Dispatches Keep Kept parent)
open OutputCodings (callWeights count)

/-- The leading request count of `LeadingCount.leading` with arbitrary scoped call charges. -/
abbrev leadingAt (u : ElabScope → String → Nat) (i : Call) (sc : ElabScope) : Nat :=
  TryPushCodings.asked (count (u sc)) i

/-- The slice payment at the charges of the comparison scope. -/
abbrev paymentAt (v : ElabScope → String → Nat) (i : Call) (sc : ElabScope) : Nat :=
  SlicePayment.paymentAt (v sc) i sc

variable [FreshNames] {C : Contract} {sc : ElabScope} {e : RawExpr} {as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

private theorem dispatch_result {d : MemoryDispatchInput} (run : Dispatches C sc e as res d) :
    res = none := by
  obtain ⟨_, _, _, _, _, mem, _, _⟩ := run
  cases res with
  | none => rfl
  | some _ => simp [memoryCall] at mem

/-- Assemble the reached comparisons from the operand bounds and the three remaining
guarded comparisons. Both requests are measured at `sc`. -/
theorem kept (u v : ElabScope → String → Nat)
    (memoryChain : ∀ d, Dispatches C sc e as res d → Operand (e :: as) d.tag →
      DispatchNames d.actuals → d.actuals.length = as.length → Candidates C sc d.cands →
      Keep (leadingAt u) (paymentAt v) sc (leadingAt u (parent e as res w rn sf) sc)
        (paymentAt v (parent e as res w rn sf) sc)
        (.stmt (CallArm.memoryChain d.tag d.dst d.actuals (memoryFail sc) d.cands)))
    (captured : sc.top = false →
      (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
      ∀ n, seName n ≠ callValueName →
      Keep (leadingAt u) (paymentAt v) sc (leadingAt u (parent e as res w rn sf) sc)
        (paymentAt v (parent e as res w rn sf) sc) (.stmt (candidateCall res as (seName n))))
    (clash : (∃ n, seName n = callValueName) → sc.top = false →
      (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
      Keep (leadingAt u) (paymentAt v) sc (leadingAt u (parent e as res w rn sf) sc)
        (paymentAt v (parent e as res w rn sf) sc) (.stmt (candidateCall res as callValueName))) :
    Kept C (leadingAt u) (paymentAt v) sc e as res w rn sf := by
  have operands : exprPotentials (callWeights (u sc)) (e :: as) ≤
      leadingAt u (parent e as res w rn sf) sc :=
    potentials_le _ _ _ (LoopCodings.most_le.mp (Nat.le_refl _))
  have stmt_le (s : RawStmt) (h : stmtCount (u sc) s ≤ leadingAt u (parent e as res w rn sf) sc) :
      leadingAt u (.stmt s) sc ≤ leadingAt u (parent e as res w rn sf) sc :=
    Nat.le_trans (LeadingCount.peak_le_stmtCount (u sc) s) h
  have payment := DeclaredCallValuePaymentCharges.paymentAt_le (v sc) sc e as res w rn sf
  exact {
    capture := fun _ run s _ hs => .inr
      ⟨stmt_le s (DeclaredCallValueCodings.capture_le operands hs),
        payment.capture (dispatch_result run) s hs⟩
    destination := fun d run => .inr
      ⟨stmt_le _ (by rw [DeclaredCallValueCodings.destination_zero]; exact Nat.zero_le _),
        payment.destination (dispatch_result run) d.dstTy d.dst⟩
    named := fun g _ he => .inr ⟨Nat.le_max_right _ _, payment.named g he⟩
    callee := fun _ _ ty _ _ n => .inr
      ⟨stmt_le _ (by
        rw [DeclaredCallValueCodings.calleeDecl]
        exact Nat.le_trans (argument_le _ List.mem_cons_self) operands),
        payment.callee ty (seName n)⟩
    member := fun _ s _ _ r r' g he hr hs => .inr
      ⟨stmt_le s (DeclaredCallValueCodings.member_le (by simpa only [he] using operands) hr hs),
        payment.member r r' g s he hr hs⟩
    memoryChain := memoryChain
    captured := captured
    clash := clash }

end Solidity.ElabKnotLaws.RankClosed.FreshOutsideOperands
