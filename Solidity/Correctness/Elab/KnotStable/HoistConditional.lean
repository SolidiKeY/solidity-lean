import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HashCongruence

/-! Cut agreement for callback-free Hoist entries and hash-helper refusals. -/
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

/-- A malformed hash argument list refuses before any callback. This is the
production helper entry, retaining its exact arity test and complete state. -/
theorem hashBadArity_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (bad : if f = "ecrecover" then args.length ≠ 4 else args.length ≠ 1) :
    let rc := callBodyRec C (ElabV2.cut μ a k)
    let rd := callBodyRec C k
    hoistHashWith C rc.hoist rc.abiMemBytes rc.elabStmtsP f args sc st memo =
      hoistHashWith C rd.hoist rd.abiMemBytes rd.elabStmtsP f args sc st memo := by
  exact hoistHashWith_bad_arity_agree C _ _ _ _ _ _ sc f args bad st memo

end Solidity.ElabAgree.HoistConditional
