import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

namespace Solidity.ElabAgree.HoistArgumentTrace

open Semantics

variable (C : Contract) [FreshNames]

private abbrev callbackRecord (k : DecodeKnot C)
    (hoist : RawExpr → ElabM (SProg C × RawExpr)) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C hoist (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))
    (panicProducerWithCallbacks C (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))

private abbrev namedFallback (k : DecodeKnot C) :=
  ElabHoist.namedClosure C (callbackRecord C k (fun e => k (.hoist e)))
    (fun e => k (.hoist e))

private theorem namedFallback_trace (k : DecodeKnot C) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => namedFallback C K e) sc st memo sites := by
  apply decodeNamedClosure_trace
  intro argument
  exact ⟨_, .call (.hoist argument) sc st memo⟩

private abbrev structuralHoist (k : DecodeKnot C) (fuel : Nat) :=
  ElabHoist.hoistFuel C (callbackRecord C k)
    (elabStmtsPWith C (fun s => k (.stmt s))) (namedFallback C k) fuel

private theorem structuralHoist_trace (k : DecodeKnot C) (fuel : Nat) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => structuralHoist C K fuel e) sc st memo sites := by
  induction fuel generalizing e st memo with
  | zero => exact namedFallback_trace C k e sc st memo
  | succ fuel ih =>
    by_cases structural : ElabHoist.structural e = true
    · simpa only [structuralHoist, ElabHoist.hoistFuel, structural, if_true] using
        decodeHoistStructuralStep_trace C k
          (fun K => callbackRecord C K (structuralHoist C K fuel))
          (fun K => structuralHoist C K fuel)
          (fun K => elabStmtsPWith C (fun s => K (.stmt s)))
          e structural sc st memo ih (fun ss state store =>
            decodeStmts_trace C k sc ss state store)
    · simpa only [structuralHoist, ElabHoist.hoistFuel, structural, if_false] using
        namedFallback_trace C k e sc st memo

/-- The production Hoist evaluator constructs its own trace through structural
recursion, named calls, and ordinary callback entry. -/
theorem callBodyHoist_trace (k : DecodeKnot C) (e : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => (callBodyRec C K).hoist e) sc st memo sites := by
  exact structuralHoist_trace C k e.nodes e sc st memo

/-- Actual argument evaluation traces the reached callbacks in order,
including the state and memo after a successful capture. -/
theorem callBodyHoistArgs_trace (k : DecodeKnot C) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => (callBodyRec C K).hoistArgs args) sc st memo sites := by
  exact decodeHoistArgs_trace C k (fun K => (callBodyRec C K).hoist) args sc st memo
    (fun e _ state store => callBodyHoist_trace C k e sc state store)

end Solidity.ElabAgree.HoistArgumentTrace
