import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.PowerBody

/-! Power cut controls: both exported interfaces, generated syntax, reached
statement failures and the strict cutoff boundary. No EVM execution claim. -/
namespace Solidity.Examples.ElabTotal.HoistPowerConditional
open Solidity ElabAgree ElabAgree.HoistPowerConditional
variable (C : Contract) [FreshNames]

omit [FreshNames] in
private theorem cutOne (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabV2.cut (fun _ _ => (0 : Nat)) 1 k = k := by
  funext entry sc st memo
  exact (callback_cut C _ _ k entry sc st memo (Nat.zero_lt_succ 0)).symm

omit [FreshNames] in
private theorem belowOne (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo) :
    StatementsBelow C (fun _ _ => (0 : Nat)) 1 k sc ss st memo := by
  induction ss generalizing st memo with
  | nil => trivial
  | cons s ss ih => exact ⟨Nat.zero_lt_succ 0, fun _ st' memo' _ => ih st' memo'⟩

/-- `base() ** exponent()` preserves arbitrary callback results, states and
errors when every callback is strictly below the concrete cutoff one. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.hoist (.binop .pow (.call "base" []) (.call "exponent" []))) sc st memo =
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)
      (.hoist (.binop .pow (.call "base" []) (.call "exponent" []))) sc st memo := by
  apply hoist_power_cut
  · rw [cutOne C k]; exact agree_refl _ _
  · rw [cutOne C k]; exact agree_refl _ _
  · intro _ _ _ _ _ _ _ _; exact belowOne C k sc _ _ _

/-- The reached-prefix export accepts the same concrete measure without
assuming operand or generated-body equality as a premise of this control. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.hoist (.binop .pow (.num 7) (.num 2))) sc st memo =
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)
      (.hoist (.binop .pow (.num 7) (.num 2))) sc st memo := by
  apply hoist_power_cut_at
  · rw [cutOne C k]
    unfold PowerOperandsAt
    split <;> split <;> exact ⟨rfl, by intros; rfl⟩
  · intro _ _ _ _ _ _ _ _; exact belowOne C k sc _ _ _

/-- The selected production body for `7 ** 2` contains exactly one loop. -/
example : ElabLoopMeasure.listCount (selectedBody (.num 7) (.num 2) 256 "r" "i") = 1 :=
  (selectedBody_power (.num 7) (.num 2) 256 "r" "i").loopCount

private def firstOnly : ElabV2.Call → ElabScope → Nat
  | .stmt (.eval []), _ => 0
  | _, _ => 1

/-- A failing first statement callback needs no decrease for the refused tail. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith C
      (fun s => ElabV2.cut firstOnly 1
        (fun i => (throw "first failed" : ElabM (ElabV2.Call.Res C i))) (.stmt s))
      [.eval [], .eval [.num 9]] sc st memo = .error "first failed" := by
  rw [← statements_cut C firstOnly 1
    (fun i => (throw "first failed" : ElabM (ElabV2.Call.Res C i))) sc
    [.eval [], .eval [.num 9]] st memo
    ⟨Nat.zero_lt_succ 0, by intros P st' memo' h; cases h⟩]
  rfl

/-- At the cutoff itself the callback is refused, rather than returning its error. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ElabV2.cut firstOnly 0
      (fun i => (throw "first failed" : ElabM (ElabV2.Call.Res C i)))
      (.stmt (.eval [])) sc st memo = .error "" := rfl

/-- Neither operand schedule compares the second operand after a first failure. -/
example (H K : RawExpr → ElabM (SProg C × RawExpr)) (first last : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : H first sc st memo = .error "stop")
    (hk : K first sc st memo = .error "stop") :
    EagerAt C H K sc first last st memo ∧ PairAt C H K sc first last st memo := by
  constructor <;> exact ⟨h.trans hk.symm, by
    intros P x st' memo' hx; rw [h] at hx; cases hx⟩

private def advancing : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => do
    modify fun (Γ, n) => (Γ, n + 1)
    pure []
  | _ => throw "unexpected request"

/-- Successful statements use the previous counter and preserve arbitrary context/memo. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith C (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 1
      (advancing C) (.stmt s)) [.eval [], .eval [.num 9]] sc st memo =
      .ok (([], (st.1, st.2 + 2)), memo) := by
  rw [← statements_cut C _ _ (advancing C) sc _ st memo
    (belowOne C (advancing C) sc _ st memo)]
  rfl

end Solidity.Examples.ElabTotal.HoistPowerConditional
