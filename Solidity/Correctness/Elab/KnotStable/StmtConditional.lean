import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.StmtClosureCongruence
import Solidity.Correctness.Elab.KnotEdges

/-! Cut transport for the actual outputs of statement preprocessing.
These lemmas do not assert stability or discharge a concrete ranking function.
In particular, no decrease is requested for the arbitrary statements admitted
by `StmtPSite.hoistStmt` or `StmtPSite.decode`. -/
namespace Solidity.ElabAgree.StmtConditional

open Semantics ElabV2

variable (C : Contract) [FreshNames]
/-- The four production target refusals, before any preprocessing callback. -/
inductive LiteralTarget : RawStmt → Prop where
  | assign (as : List RawExpr) (r : RawExpr) :
      LiteralTarget (.assign (.call "#array" as) r)
  | opAssign (op : BinOp) (as : List RawExpr) (r : RawExpr) :
      LiteralTarget (.opAssign op (.call "#array" as) r)
  | incDec (op : IncDec) (as : List RawExpr) :
      LiteralTarget (.incDec op (.call "#array" as))
  | delete (as : List RawExpr) : LiteralTarget (.delete (.call "#array" as))

/-- The actual statement entry refuses literal targets identically for every
knot and every complete initial state; no callback decrease is needed. -/
theorem literalTarget_refusal (k : Knot Call (Call.Res C)) (s : RawStmt)
    (target : LiteralTarget s) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.stmt s) sc st memo =
      .error "an inline array literal is not an assignment or delete target" := by
  cases target <;> rfl

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

omit [FreshNames] in
/-- A named strict decrease at a knot callback removes its cut, at every
complete initial elaboration state, including the call memo. -/
theorem callback_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (i : Call) (sc : ElabScope)
    (callbackDecrease : WellFoundedRelation.rel (μ i sc) a) :
    Agree sc (k i) (cut μ a k i) := by
  intro st memo
  simp only [cut, if_pos callbackDecrease]
  rfl

/-- A produced block uses the statement callback only at its members. The
existing traversal proof preserves ordering, refusals and both final states. -/
theorem block_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (ss : List RawStmt)
    (statementDecrease : ∀ t ∈ ss, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc ((callBodyRec C k).elabStmtsP ss)
      ((callBodyRec C (cut μ a k)).elabStmtsP ss) := by
  apply elabStmtsPWith_agree
  intro t ht
  exact callback_cut_agree C μ a k (.stmt t) sc (statementDecrease t ht)

/-- Slice-opening decreases refer to the prelude actually returned after
fresh-name allocation and opening, rather than an arbitrary list. An opening
failure requires no decrease and is preserved verbatim. -/
theorem slicePrefix_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (view : RawExpr)
    (slicePreludeDecrease : ∀ out, Out sc (sliceDecodeOpen view) out →
      ∀ t ∈ out.2, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc (sliceDecodePrefix C (callBodyRec C k) view)
      (sliceDecodePrefix C (callBodyRec C (cut μ a k)) view) := by
  apply sliceDecodePrefix_agree
  intro out opened
  exact block_cut_agree C μ a k sc out.2 (slicePreludeDecrease out opened)

/-- The selected unchecked-push arm uses only its successfully produced
payload. `uncheckedPushList_bind` identifies this bind with the production
arm, including the storage-array and numeric guards and fresh capture. -/
theorem uncheckedPush_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (op : BinOp) (b r : RawExpr)
    (pushPayloadDecrease : ∀ ss, Out sc (uncheckedPushList C op b r) ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc
      (uncheckedPushList C op b r >>= (callBodyRec C k).elabStmtsP)
      (uncheckedPushList C op b r >>= (callBodyRec C (cut μ a k)).elabStmtsP) := by
  apply agree_bind (agree_refl _ _)
  intro ss produced
  exact block_cut_agree C μ a k sc ss (pushPayloadDecrease ss produced)

/-- Lowering contributes the actual returned block, including its generated
control flow. A refusal of lowering is the same before consulting the knot. -/
theorem loweredLoop_cut_agree (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (s : RawStmt)
    (loweredStatementDecrease : ∀ ss, Out sc (lowerLoops none [s]) ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (μ (.stmt t) sc) a) :
    Agree sc
      (lowerLoops none [s] >>= (callBodyRec C k).elabStmtsP)
      (lowerLoops none [s] >>= (callBodyRec C (cut μ a k)).elabStmtsP) := by
  apply agree_bind (agree_refl _ _)
  intro ss lowered
  exact block_cut_agree C μ a k sc ss (loweredStatementDecrease ss lowered)

end Solidity.ElabAgree.StmtConditional
