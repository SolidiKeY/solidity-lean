import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistArrayCongruence
import Solidity.Correctness.Elab.HoistWriteCongruence
import Solidity.Correctness.Elab.Total

/-! State-sensitive cut obligations for the Hoist entry. These lemmas do not
assert whole-entry stability or discharge any concrete rank premise. -/
namespace Solidity.ElabAgree.HoistConditional

open Semantics

attribute [local irreducible] hoistWith

variable {C : Contract} [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The production structural closure re-enters the knot only for ordinary
calls. Its other cases execute the Hoist body with the same callbacks. -/
theorem structural_entry (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) :
    (callBodyRec C k).hoist e = match e with
      | .call .. => k (.hoist e)
      | _ => knotF C k (.hoist e) := by
  change hoistWithCallbacks C _ _ _ e = _
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  let rc := callBodyRec C k
  have ha : rc.hoistArgs = hoistArgsWith C rc.hoist := rfl
  have hb : rc.hoistBinop = hoistBinopWith C rc.hoist := rfl
  have hs : rc.elabStmtsP = elabStmtsPWith C (fun s => k (.stmt s)) := rfl
  have record_eq : ({rc with
      hoist := rc.hoist,
      hoistArgs := hoistArgsWith C rc.hoist,
      hoistBinop := hoistBinopWith C rc.hoist,
      elabStmtsP := elabStmtsPWith C (fun s => k (.stmt s))} : ElabRec C) = rc := by
    rw [← ha, ← hb, ← hs]
  change (match e with
    | .call .. => k (.hoist e)
    | _ => hoistWith C {rc with
        hoist := rc.hoist,
        hoistArgs := hoistArgsWith C rc.hoist,
        hoistBinop := hoistBinopWith C rc.hoist,
        elabStmtsP := elabStmtsPWith C (fun s => k (.stmt s))} e) = _
  rw [record_eq]
  cases e <;> rfl

/-- A reached knot callback survives the cut at its actual reader scope and
complete input state. No property of the callback's output is assumed. -/
theorem callback_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (site : ElabV2.Call) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decrease : WellFoundedRelation.rel (μ site sc) a) :
    ElabV2.cut μ a k site sc st memo = k site sc st memo := by
  simp only [ElabV2.cut, if_pos decrease, ReaderT.run]

/-- Only reached statements require a decrease: the tail is visited at the
state and memo returned by a successful head. A failing head ends the list. -/
def StmtDecreases (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    List RawStmt → ECtx × Nat → CallMemo → Prop
  | [], _, _ => True
  | s :: ss, st, memo =>
    WellFoundedRelation.rel (μ (.stmt s) sc) a ∧
      ∀ P st' memo', k (.stmt s) sc st memo = .ok ((P, st'), memo') →
        StmtDecreases μ a k sc ss st' memo'

/-- Statement sequencing retains the exact failure or output, including both
state components and memo. No decrease is requested after an earlier failure. -/
theorem stmts_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : StmtDecreases μ a k sc ss st memo) :
    elabStmtsPWith C (fun s => ElabV2.cut μ a k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo := by
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨head, tail⟩ := decreases
    have hc := callback_cut_run μ a k (.stmt s) sc st memo head
    change (do
      let ((P, st'), memo') ← ElabV2.cut μ a k (.stmt s) sc st memo
      let ((Q, st''), memo'') ←
        elabStmtsPWith C (fun s => ElabV2.cut μ a k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo'')) = (do
      let ((P, st'), memo') ← k (.stmt s) sc st memo
      let ((Q, st''), memo'') ← elabStmtsPWith C (fun s => k (.stmt s)) ss sc st' memo'
      pure ((P ++ Q, st''), memo''))
    rw [hc]
    cases hr : k (.stmt s) sc st memo with
    | error err => rfl
    | ok out =>
      rcases out with ⟨⟨P, st'⟩, memo'⟩
      change (do
        let ((Q, st''), memo'') ←
          elabStmtsPWith C (fun s => ElabV2.cut μ a k (.stmt s)) ss sc st' memo'
        pure ((P ++ Q, st''), memo'')) = (do
        let ((Q, st''), memo'') ← elabStmtsPWith C (fun s => k (.stmt s)) ss sc st' memo'
        pure ((P ++ Q, st''), memo''))
      rw [ih st' memo' (tail P st' memo' hr)]

/-- A bind comparison at one complete state. Unlike `Out`, the continuation
premise retains the successful prefix's exact input and output states. -/
theorem bind_run {β γ : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (x y : ElabM β) (f g : β → ElabM γ)
    (first_run : x sc st memo = y sc st memo)
    (next : ∀ b st' memo', y sc st memo = .ok ((b, st'), memo') →
      f b sc st' memo' = g b sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((b, st'), memo') ← x sc st memo; f b sc st' memo') =
    (do let ((b, st'), memo') ← y sc st memo; g b sc st' memo')
  rw [first_run]
  cases hr : y sc st memo with
  | error err => rfl
  | ok out =>
    rcases out with ⟨⟨b, st'⟩, memo'⟩
    exact next b st' memo' hr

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

/-- The guarded compound-assignment callback is the original statement, at
the original scope. Effectful targets require no decrease and keep refusal. -/
theorem opAssign_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (op : BinOp) (l r : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (write_decrease : l.hasIncDec = false →
      WellFoundedRelation.rel (μ (.stmt (.opAssign op l r)) sc)
        a) :
    knotF C (ElabV2.cut μ a k)
      (.hoist (.opAssign op l r)) sc st memo =
    knotF C k (.hoist (.opAssign op l r)) sc st memo := by
  apply hoistWith_opAssign_agree C
    (callBodyRec C (ElabV2.cut μ a k))
    (callBodyRec C k) sc op l r _ st memo
  intro guard st' memo'
  apply stmts_cut_run
  exact ⟨write_decrease guard, fun _ _ _ _ => True.intro⟩

/-- Named initialization reaches the reordered call only after all three
production guards. Its actual Hoist entry is the transformed argument list. -/
theorem named_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (f : String) (ns : List String) (args : List RawExpr)
    (st : ECtx × Nat) (memo : CallMemo)
    (named_decrease :
      let fields := (C.structFields f).map (·.1)
      fields.isEmpty = false →
      (ns.length == fields.length && fields.all ns.contains) = true →
      (ns != fields && args.any (·.hasIncDec)) = false →
      WellFoundedRelation.rel
        (μ (.hoist (.call f (fields.map fun name =>
          (lookupBy name (ns.zip args)).getD (.num 0)))) sc)
        a) :
    knotF C (ElabV2.cut μ a k)
      (.hoist (.named f ns args)) sc st memo =
    knotF C k (.hoist (.named f ns args)) sc st memo := by
  suffices h : Agree sc
      (hoistWith C (callBodyRec C (ElabV2.cut μ a k))
        (.named f ns args))
      (hoistWith C (callBodyRec C k) (.named f ns args)) from h st memo
  have hlift : (liftM (RawExpr.named f ns args).foldConst : ElabM RawExpr) =
      pure (.named f ns args) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  by_cases h₁ : ((C.structFields f).map (·.1)).isEmpty = true
  · simp only [h₁, if_true]
    exact agree_refl _ _
  · by_cases h₂ : (ns.length == ((C.structFields f).map (·.1)).length &&
        ((C.structFields f).map (·.1)).all ns.contains) = true
    · by_cases h₃ : (ns != (C.structFields f).map (·.1) && args.any (·.hasIncDec)) = true
      · simp only [h₁, h₂, h₃, if_false, if_true, Bool.not_true, Bool.false_eq_true]
        exact agree_refl _ _
      · simp only [h₁, h₂, h₃, if_false, if_true, Bool.not_true, Bool.false_eq_true,
          pure_bind]
        change Agree sc (hoistWithCallbacks C _ _ _ (.call f _))
          (hoistWithCallbacks C _ _ _ (.call f _))
        simp only [hoistWithCallbacks, ElabHoist.namedStructural_call]
        intro st' memo'
        exact callback_cut_run μ a k _ sc st' memo'
          (named_decrease (Bool.eq_false_iff.mpr h₁) h₂ (Bool.eq_false_iff.mpr h₃))
    · simp only [h₁, h₂, if_false, Bool.not_eq_true]
      exact agree_refl _ _

/-- Array materialization only requests the generated list after its exact
context read, successful type check and fresh-name allocation. -/
theorem array_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (array_decreases : ∀ Γ st₁ memo₁ T st₂ memo₂ x st₃ memo₃,
      ctx sc st memo = .ok ((Γ, st₁), memo₁) →
      ElabM.lift (inlineArrayTy C Γ args) sc st₁ memo₁ = .ok ((T, st₂), memo₂) →
      freshCapture "mv" sc st₂ memo₂ = .ok ((x, st₃), memo₃) →
      StmtDecreases μ a k sc
        (inlineArrayBody T args (toString x)) st₃ memo₃) :
    knotF C (ElabV2.cut μ a k)
      (.hoist (.call "#array" args)) sc st memo =
    knotF C k (.hoist (.call "#array" args)) sc st memo := by
  change hoistWith C (callBodyRec C _) _ sc st memo =
    hoistWith C (callBodyRec C k) _ sc st memo
  rw [hoistWith_array_eq, hoistWith_array_eq]
  apply bind_run sc st memo _ _ _ _ rfl
  intro Γ st₁ memo₁ hΓ
  apply bind_run sc st₁ memo₁ _ _ _ _ rfl
  intro T st₂ memo₂ hT
  apply bind_run sc st₂ memo₂ _ _ _ _ rfl
  intro x st₃ memo₃ hx
  apply bind_run sc st₃ memo₃
  · exact stmts_cut_run μ _ k sc _ st₃ memo₃
      (array_decreases Γ st₁ memo₁ T st₂ memo₂ x st₃ memo₃ hΓ hT hx)
  · intro _ _ _ _
    rfl

/-- Byte-literal materialization uses the recognized bytes and the name
actually allocated from the supplied initial state. -/
theorem bytesLiteral_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr) (bs : List Nat)
    (st : ECtx × Nat) (memo : CallMemo)
    (recognized : (RawExpr.call f args).bytesLit? = some bs)
    (bytes_decreases : ∀ x st' memo',
      freshCapture "mv" sc st memo = .ok ((x, st'), memo') →
      StmtDecreases μ a k sc
        (bytesLiteralBody bs (toString x)) st' memo') :
    knotF C (ElabV2.cut μ a k)
      (.hoist (.call f args)) sc st memo =
    knotF C k (.hoist (.call f args)) sc st memo := by
  change hoistWith C (callBodyRec C _) _ sc st memo =
    hoistWith C (callBodyRec C k) _ sc st memo
  rw [hoistWith_bytesLiteral_eq C _ f args bs recognized,
    hoistWith_bytesLiteral_eq C _ f args bs recognized]
  apply bind_run sc st memo _ _ _ _ rfl
  intro x st' memo' hx
  apply bind_run sc st' memo'
  · exact stmts_cut_run μ _ k sc _ st' memo' (bytes_decreases x st' memo' hx)
  · intro _ _ _ _
    rfl

/-- The four arms whose first and only recursive request is their operand. -/
inductive UnaryForm where
  | field (name : String)
  | unop (op : UnOp)
  | incDec (op : IncDec)
  | newArr (ty : RawTy)

def UnaryForm.expr : UnaryForm → RawExpr → RawExpr
  | .field name, e => .field e name
  | .unop op, e => .unop op e
  | .incDec op, e => .incDec op e
  | .newArr ty, e => .newArr ty e

/-- Calls bypass structural/named closure, even when their spelling is a builtin. -/
def NonCall : RawExpr → Prop
  | .call .. => False
  | _ => True

private theorem structural_noncall
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (h : NonCall e) :
    (callBodyRec C k).hoist e = knotF C k (.hoist e) := by
  rw [structural_entry]
  cases e <;> first | rfl | contradiction

local macro "hoist_operand_congr " folded:term " using " operand:term : tactic =>
  `(tactic| (unfold hoistWith
             extract_lets
             rw [($folded)]
             simp -zeta only [pure_bind]
             try dsimp +zetaDelta only
             apply bind_run _ _ _ _ _ _ _ $operand
             intro _ _ _ _
             rfl))

private theorem field_run_congr (rc rd : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (e operand : RawExpr) (name : String)
    (folded_to : e.foldConst = .ok (.field operand name))
    (operand_run : rc.hoist operand sc st memo = rd.hoist operand sc st memo) :
    hoistWith C rc e sc st memo = hoistWith C rd e sc st memo := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.field operand name) := by
    rw [folded_to]
    rfl
  hoist_operand_congr hfold using operand_run

private theorem unop_run_congr (rc rd : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (e operand : RawExpr) (op : UnOp)
    (folded_to : e.foldConst = .ok (.unop op operand))
    (operand_run : rc.hoist operand sc st memo = rd.hoist operand sc st memo) :
    hoistWith C rc e sc st memo = hoistWith C rd e sc st memo := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.unop op operand) := by
    rw [folded_to]
    rfl
  hoist_operand_congr hfold using operand_run

private theorem incDec_run_congr (rc rd : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (e operand : RawExpr) (op : IncDec)
    (folded_to : e.foldConst = .ok (.incDec op operand))
    (operand_run : rc.hoist operand sc st memo = rd.hoist operand sc st memo) :
    hoistWith C rc e sc st memo = hoistWith C rd e sc st memo := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.incDec op operand) := by
    rw [folded_to]
    rfl
  hoist_operand_congr hfold using operand_run

private theorem newArr_run_congr (rc rd : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (e operand : RawExpr) (ty : RawTy)
    (folded_to : e.foldConst = .ok (.newArr ty operand))
    (operand_run : rc.hoist operand sc st memo = rd.hoist operand sc st memo) :
    hoistWith C rc e sc st memo = hoistWith C rd e sc st memo := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.newArr ty operand) := by
    rw [folded_to]
    rfl
  hoist_operand_congr hfold using operand_run

/-- The continuation is callback-free; only the operand's actual initial run
is compared, with no premise about any other state or expression. -/
private theorem unary_run_congr (rc rd : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (e operand : RawExpr) (form : UnaryForm)
    (folded_to : e.foldConst = .ok (form.expr operand))
    (operand_run : rc.hoist operand sc st memo = rd.hoist operand sc st memo) :
    hoistWith C rc e sc st memo = hoistWith C rd e sc st memo := by
  cases form with
  | field name => exact field_run_congr rc rd sc st memo e operand name folded_to operand_run
  | unop op => exact unop_run_congr rc rd sc st memo e operand op folded_to operand_run
  | incDec op => exact incDec_run_congr rc rd sc st memo e operand op folded_to operand_run
  | newArr ty => exact newArr_run_congr rc rd sc st memo e operand ty folded_to operand_run

mutual
/-- Actual-site derivations for callback-free, unary, named and compound-write paths. -/
inductive EntryDecreases (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    RawExpr → ElabScope → ECtx × Nat → CallMemo → Prop
  | refused {e sc st memo err} (fold_error : e.foldConst = .error err) :
      EntryDecreases μ a k e sc st memo
  | leaf {e folded sc st memo} (folded_to : e.foldConst = .ok folded)
      (no_callback : match folded with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : EntryDecreases μ a k e sc st memo
  | unary {e operand sc st memo} (form : UnaryForm)
      (folded_to : e.foldConst = .ok (form.expr operand))
      (operand_decreases : HoistDecreases μ a k operand sc st memo) :
      EntryDecreases μ a k e sc st memo
  | opAssign {op l r sc st memo}
      (write_decrease : l.hasIncDec = false →
        WellFoundedRelation.rel (μ (.stmt (.opAssign op l r)) sc) a) :
      EntryDecreases μ a k (.opAssign op l r) sc st memo
  | named {f ns args sc st memo}
      (named_decrease :
        let fields := (C.structFields f).map (·.1)
        fields.isEmpty = false →
        (ns.length == fields.length && fields.all ns.contains) = true →
        (ns != fields && args.any (·.hasIncDec)) = false →
        WellFoundedRelation.rel (μ (.hoist (.call f (fields.map fun name =>
          (lookupBy name (ns.zip args)).getD (.num 0)))) sc) a) :
      EntryDecreases μ a k (.named f ns args) sc st memo
/-- Structural closure retains the entry's cutoff; calls use their actual
knot input rather than entering the Hoist body or folding the call first. -/
inductive HoistDecreases (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    RawExpr → ElabScope → ECtx × Nat → CallMemo → Prop
  | call {f args sc st memo}
      (call_decrease : WellFoundedRelation.rel (μ (.hoist (.call f args)) sc) a) :
      HoistDecreases μ a k (.call f args) sc st memo
  | closed {e sc st memo} (noncall : NonCall e)
      (entry_decreases : EntryDecreases μ a k e sc st memo) :
      HoistDecreases μ a k e sc st memo
end

private theorem entry_decreases_sound (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : EntryDecreases μ a k e sc st memo) :
    knotF C (ElabV2.cut μ a k) (.hoist e) sc st memo = knotF C k (.hoist e) sc st memo := by
  induction decreases using EntryDecreases.rec
      (motive_2 := fun e sc st memo _ =>
        (callBodyRec C (ElabV2.cut μ a k)).hoist e sc st memo =
          (callBodyRec C k).hoist e sc st memo) with
  | refused hf => exact foldError_cut_run μ a k _ _ _ _ _ hf
  | leaf hf hl => exact leaf_cut_run μ a k _ _ _ _ _ hf hl
  | unary form hf _ ih =>
    exact unary_run_congr (callBodyRec C (ElabV2.cut μ a k)) (callBodyRec C k)
      _ _ _ _ _ form hf ih
  | opAssign hd => exact opAssign_cut_run μ a k _ _ _ _ _ _ hd
  | named hd => exact named_cut_run μ a k _ _ _ _ _ _ hd
  | call hd =>
    rw [structural_entry, structural_entry]
    exact callback_cut_run μ a k _ _ _ _ hd
  | closed hn _ ih =>
    rw [structural_noncall _ _ hn, structural_noncall _ _ hn]
    exact ih

private theorem hoist_decreases_sound (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : HoistDecreases μ a k e sc st memo) :
    (callBodyRec C (ElabV2.cut μ a k)).hoist e sc st memo =
      (callBodyRec C k).hoist e sc st memo := by
  cases decreases with
  | call hd =>
    rw [structural_entry, structural_entry]
    exact callback_cut_run μ a k _ _ _ _ hd
  | closed hn he =>
    rw [structural_noncall _ _ hn, structural_noncall _ _ hn]
    exact entry_decreases_sound μ a k _ _ _ _ he

/-- Unary Hoist entries agree from decreases along the reached structural
operand path, at the same scope and complete initial state. -/
theorem unary_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e operand : RawExpr) (form : UnaryForm) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (folded_to : e.foldConst = .ok (form.expr operand))
    (operand_decreases : HoistDecreases μ a k operand sc st memo) :
    knotF C (ElabV2.cut μ a k) (.hoist e) sc st memo = knotF C k (.hoist e) sc st memo := by
  exact unary_run_congr (callBodyRec C (ElabV2.cut μ a k)) (callBodyRec C k)
    sc st memo e operand form folded_to
    (hoist_decreases_sound μ a k operand sc st memo operand_decreases)

/-- Assignment decreases are attached to the RHS and captured value actually reached. -/
theorem assign_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (l r : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (rhs_decreases : HoistDecreases μ a k r sc st memo)
    (write_decreases : ∀ rhs st₁ memo₁ captured st₂ memo₂,
      (callBodyRec C k).hoist r sc st memo = .ok ((rhs, st₁), memo₁) →
      (if storageMappingAlias? C st₁.1 l then forceArg C rhs.2
        else captureExpr C rhs.2) sc st₁ memo₁ = .ok ((captured, st₂), memo₂) →
      StmtDecreases μ a k sc [.assign l captured.2] st₂ memo₂) :
    knotF C (ElabV2.cut μ a k) (.hoist (.assign l r)) sc st memo =
      knotF C k (.hoist (.assign l r)) sc st memo := by
  have hfold : (liftM (RawExpr.assign l r).foldConst : ElabM RawExpr) =
      pure (.assign l r) := rfl
  change hoistWith C (callBodyRec C _) _ sc st memo =
    hoistWith C (callBodyRec C k) _ sc st memo
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  apply bind_run sc st memo _ _ _ _ (hoist_decreases_sound μ a k r sc st memo rhs_decreases)
  intro rhs st₁ memo₁ hr
  apply bind_run sc st₁ memo₁ _ _ _ _ rfl
  intro Γ stΓ memoΓ hΓ
  cases hΓ
  dsimp only; split <;> rename_i h
  all_goals
    apply bind_run sc st₁ memo₁ _ _ _ _ rfl
    intro captured st₂ memo₂ hc
    apply bind_run sc st₂ memo₂
    · exact stmts_cut_run μ a k sc _ st₂ memo₂
        (write_decreases rhs st₁ memo₁ captured st₂ memo₂ hr (by first | simpa only [if_pos h] using hc | simpa only [if_neg h] using hc))
    · intro _ _ _ _
      rfl

/-- Public decoding decreases only at the transformed request after its tuple guard. -/
theorem decodePublic_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (b ty : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decode_decrease : (ty matches .tuple _) = false →
      WellFoundedRelation.rel
        (μ (.hoist (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)])) sc) a) :
    let rc := callBodyRec C (ElabV2.cut μ a k)
    let rd := callBodyRec C k
    abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes
      "abi.decode" [b, ty] sc st memo =
    abiDecodeWith C rd.hoist rd.abiMemBytes rd.elabStmtsP rd.abiDecodeBytes
      "abi.decode" [b, ty] sc st memo := by
  refine abiDecodeWith_public_agree C _ _ _ _ _ _ _ _ sc b ty ?_ st memo
  intro h st' memo'
  rw [structural_entry, structural_entry]
  exact callback_cut_run μ a k _ sc st' memo' (decode_decrease h)

end Solidity.ElabAgree.HoistConditional
