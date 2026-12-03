import Solidity.Correctness.Elab.CallBodyCut

/-! Cut agreement for folding failures and callback-free folded expressions. -/
namespace Solidity.ElabAgree.HoistConditional

open Semantics

attribute [local irreducible] hoistWith

variable {C : Contract} [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Constant-folding refusal reaches no callback and needs no decrease. -/
theorem foldError_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (err : String) (refused : e.foldConst = .error err) :
    knotF C (ElabV2.cut μ a k) (.hoist e) sc st memo =
      knotF C k (.hoist e) sc st memo := by
  change hoistWith C (callBodyRec C _) e sc st memo =
    hoistWith C (callBodyRec C k) e sc st memo
  unfold hoistWith
  rw [refused]
  rfl

/-- Folded literals, names, environment reads and tuple refusal have no
recursive callback, even when folding changed the original constructor. -/
theorem leaf_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e folded : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (folded_to : e.foldConst = .ok folded)
    (leaf : match folded with
      | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
      | _ => False) :
    knotF C (ElabV2.cut μ a k) (.hoist e) sc st memo =
      knotF C k (.hoist e) sc st memo := by
  change hoistWith C (callBodyRec C _) e sc st memo =
    hoistWith C (callBodyRec C k) e sc st memo
  unfold hoistWith
  rw [folded_to]
  cases folded <;> first | contradiction | rfl

end Solidity.ElabAgree.HoistConditional
