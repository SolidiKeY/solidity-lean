import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace

/-! Reached-call cut agreement for the single-argument receiver-return push.
This preserves the production helper, including every refusal and all state.
It neither discharges rank inequalities nor asserts whole-entry stability. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]

/-- The actual receiver-return push field assembled by `knotF`. -/
abbrev receiverPush (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (a : RawExpr) : ElabM (SProg C) :=
  (callBodyRec C k).elabCallReceiverPush f args a

/-- Production dispatch selects this helper for exactly one push argument. -/
theorem receiverPush_dispatch (k : DecodeKnot C) (f : String)
    (args : List RawExpr) (a : RawExpr) :
    elabStmt1With C (callBodyRec C k) (.call (.field (.call f args) "push") [a]) =
      receiverPush C k f args a := by
  rfl

-- The indexed receiver matcher has no generated splitter; reduce its definition.
set_option smartUnfolding false in
/-- Trace construction follows the unchanged helper: caller capture, call return,
receiver selection, then argument hoisting. All remaining operations are
independent of the knot, including scalar/reference checks, chain/weakening/
thinning, refusal, and restoring caller locals with the resulting counter. -/
theorem receiverPush_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (a : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => receiverPush C K f args a) sc st memo sites := by
  change ∃ sites, DecodeTrace C k (fun K =>
    elabCallReceiverPushWith C
      (panicProducerWithCallbacks C (fun s => K (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          K (.callRet f args res w targets ctor resNew selfFrame)))
      (callBodyRec C K).hoist f args a) sc st memo sites
  unfold elabCallReceiverPushWith
  apply DecodeTrace.bind_exists
  · exact ⟨[], .constant ctx sc st memo⟩
  intro caller next nextMemo _
  apply DecodeTrace.bind_exists
  · exact ⟨_, .call (.callRet f args none 256 false false false false) sc next nextMemo⟩
  intro out last lastMemo returned
  clear returned
  rcases out with ⟨P, metadata, locals⟩
  cases P with
  | nil => exact ⟨[], .constant _ _ _ _⟩
  | cons s tail =>
    cases tail with
    | cons _ _ => exact ⟨[], .constant _ _ _ _⟩
    | nil =>
      cases s with
      | mk Γ Δ s =>
        cases s <;> try exact ⟨[], .constant _ _ _ _⟩
        rename_i ret
        cases ret <;> dsimp only [elabCallReceiverWith.match_1] <;> try exact ⟨[], .constant _ _ _ _⟩
        case rets =>
          rename_i bs
          cases bs <;> try exact ⟨[], .constant _ _ _ _⟩
          cases Γ with
          | nil => exact ⟨[], .constant _ _ _ _⟩
          | cons named tail =>
            rcases named with ⟨name, T⟩
            cases T <;> try exact ⟨[], .constant _ _ _ _⟩
            cases ‹RefTy› <;> exact ⟨[], .constant _ _ _ _⟩
        case storage =>
          rename_i R r body
          cases R <;> try exact ⟨[], .constant _ _ _ _⟩
          apply DecodeTrace.bind_exists
          · exact HoistArgumentTrace.callBodyHoist_trace C k a sc last lastMemo
          rintro ⟨Q, a'⟩ final finalMemo _
          exact ⟨[], .constant _ _ _ _⟩

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Conditional agreement of complete runs. Only actually reached callbacks
must decrease, including failing callbacks. No input restriction or agreement
of the statement entry is assumed; the parent must discharge these premises. -/
theorem receiverPush_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (a : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (reached_lt : ∀ site,
      DecodeReached k (fun K => receiverPush C K f args a) sc st memo site →
        WellFoundedRelation.rel (μ site.entry site.scope) level) :
    receiverPush C k f args a sc st memo =
      receiverPush C (ElabV2.cut μ level k) f args a sc st memo := by
  obtain ⟨sites, trace⟩ := receiverPush_trace C k f args a sc st memo
  exact trace.cut_run μ level (fun site hs => reached_lt site ⟨sites, trace, hs⟩)

end Solidity.ElabAgree
