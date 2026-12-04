import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace

/-! Production call-argument preparation traces and conditional cut agreement. -/

namespace Solidity.ElabAgree.HoistArgumentTrace

open Semantics

variable (C : Contract) [FreshNames]

/-- Trace the unchanged argument preparer. Constant stages retain all routing,
arity, shape, location and fit refusals, as well as capture and fresh-name
updates. Both loops continue at the state and memo returned by their prefix. -/
theorem hoistCallArgsWith_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (hoisting : ∀ e st memo,
      ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (statements : ∀ ss st memo,
      ∃ sites, DecodeTrace C k (fun K => elabStmtsPWith C (S K) ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistCallArgsWith C (H K) (S K) f args) sc st memo sites := by
  unfold hoistCallArgsWith
  repeat' first
    | exact ⟨[], .constant _ _ _ _⟩
    | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
    | exact hoisting _ _ _
    | exact statements _ _ _
    | exact decodeHoistArgs_trace C k H args sc _ _ (fun e _ => hoisting e)
    | apply DecodeTrace.bind_exists
    | apply decodeForIn_trace
    | (intro v)
    | (dsimp only)
    | apply decodeIf_trace
    | split

/-- The production record uses structural hoisting and executes deferred
reference copies through the statement knot. Function-value dispatch deferral,
constructor selection and both evaluation schedules are left unchanged. -/
theorem callBodyHoistCallArgs_trace (k : DecodeKnot C) (f : String)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo sites := by
  exact hoistCallArgsWith_trace C k (fun K => (callBodyRec C K).hoist)
    (fun K s => K (.stmt s)) f args sc st memo
    (fun e state store => callBodyHoist_trace C k e sc state store)
    (fun ss state store => decodeStmts_trace C k sc ss state store)

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Cut agreement of complete runs requires strict decreases only at callbacks
in the constructed production trace, including their actual scope and store.
No whole-entry stability or adequacy hypothesis is used. -/
theorem callBodyHoistCallArgs_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (site_lt : ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) a) :
    (callBodyRec C k).hoistCallArgs f args sc st memo =
      (callBodyRec C (ElabV2.cut μ a k)).hoistCallArgs f args sc st memo := by
  obtain ⟨sites, traced⟩ := callBodyHoistCallArgs_trace C k f args sc st memo
  exact traced.cut_run μ a (fun site reached => site_lt site ⟨sites, traced, reached⟩)

end Solidity.ElabAgree.HoistArgumentTrace
