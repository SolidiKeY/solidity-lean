import Solidity.Correctness.Elab.StmtClosureFallback
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.KnotStable.HoistEncodeConditional

/-! Reached loop continuations, with an arbitrary measure. No concrete rank or
whole-entry stability is asserted here. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Decreases for the generated list, stopping at its first refusal. A tail
obligation uses exactly the context, fresh counter and memo returned by its
head, and includes the callback that refuses. -/
def LoopListBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    List RawStmt → (ECtx × Nat) → CallMemo → Prop :=
  HoistEncodeConditional.StmtsBelow μ level k sc

omit [FreshNames] in
/-- The production list traversal has identical complete runs when just its
reached statement requests decrease. No obligation follows a failed head. -/
theorem loopList_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (h : LoopListBelow C μ level k sc ss st memo) :
    elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo := by
  exact HoistEncodeConditional.stmts_cut_run μ level k sc ss st memo h

/-- Only successful lowering creates statement obligations. The exact
lowering output and its complete intermediate state are retained. -/
def LoopBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ ss st' memo', lowerLoops none [s] sc st memo = .ok ((ss, st'), memo') →
    LoopListBelow C μ level k sc ss st' memo'

/-- Loop lowering followed by the actual generated-list producer, including
lowering refusal and callback refusal, agrees with its arbitrary-measure cut. -/
theorem loopContinuation_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : LoopBelow C μ level k s sc st memo) :
    (lowerLoops none [s] >>= (callBodyRec C (ElabV2.cut μ level k)).elabStmtsP)
        sc st memo =
      (lowerLoops none [s] >>= (callBodyRec C k).elabStmtsP) sc st memo := by
  change (do
    let ((ss, st'), memo') ← lowerLoops none [s] sc st memo
    elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) ss sc st' memo') =
    (do
    let ((ss, st'), memo') ← lowerLoops none [s] sc st memo
    elabStmtsPWith C (fun s => k (.stmt s)) ss sc st' memo')
  cases hr : lowerLoops none [s] sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨ss, st'⟩, memo'⟩
    exact loopList_cut_run C μ level k sc ss st' memo' (h ss st' memo' hr)

/-- The three source-loop constructors selected by the production arm. -/
def SourceLoop (s : RawStmt) : Prop :=
  (s matches .whileLoop .. | .forLoop .. | .doWhile ..) = true

/-- Exact preprocessing and selection receipts. Their construction belongs to
whole-entry composition; no callback agreement is a receipt. The selected
loop is the output of bytes preprocessing, not the original syntax. -/
structure LoopSelection (sc : ElabScope) (Γ : ECtx) (s : RawStmt) where
  ordered : RawStmt
  functions : RawStmt
  selected : RawStmt
  source_loop : SourceLoop s
  ordered_loop : SourceLoop ordered
  functions_loop : SourceLoop functions
  selected_loop : SourceLoop selected
  order_run : s.mapExprsM (RawExpr.orderNamed sc.funs) = .ok ordered
  functions_run : ordered.mapExprsM (fnPure C Γ) = .ok functions
  bytes_run : bytesStmt C Γ functions = .ok selected

attribute [local irreducible] RawStmt.mapExprsM bytesStmt lowerLoops elabStmtPWith

/-- Source loops have no bytes-statement wrapper. Prove this once, before the
three constructor consumers elaborate the production routing proof. -/
private theorem bytesStmt_sourceLoop (Γ : ECtx) (s : RawStmt)
    (hs : SourceLoop s) :
    bytesStmt C Γ s = s.mapExprsM (bytesPure C Γ) := by
  cases s <;> simp only [SourceLoop, Bool.false_eq_true] at hs
  all_goals simp only [bytesStmt, bind_pure]

omit [FreshNames] in
/-- Eliminate non-loop constructors once in a small goal, before entering
an actual production-routing equality. -/
private theorem sourceLoop_cases (s : RawStmt) (h : SourceLoop s) :
    (∃ a c b, s = .whileLoop a c b) ∨
    (∃ a i c u b, s = .forLoop a i c u b) ∨
    (∃ a b c, s = .doWhile a b c) := by
  cases s <;> simp only [SourceLoop, Bool.false_eq_true] at h
  case whileLoop a c b => exact Or.inl ⟨a, c, b, rfl⟩
  case forLoop a i c u b => exact Or.inr (Or.inl ⟨a, i, c, u, b, rfl⟩)
  case doWhile a b c => exact Or.inr (Or.inr ⟨a, b, c, rfl⟩)

-- Keep the macro command on its own line so the source reachability census
-- sees the private helper references in its tactic quotation.
local
macro "selected_loop_proof" C:ident sc:ident st:ident memo:ident s:term:max
    receipt:ident : tactic => `(tactic| (
  rcases ($receipt:ident) with ⟨ordered, functions, selected, hs, ho, hf, hl, horder, hfun, hbytes⟩
  have co : ordered.control = ($s).control := by
    have h := RawStmt.mapExprsM_control (RawExpr.orderNamed ($sc).funs) $s
    rw [horder] at h
    exact Except.ok.inj h
  have cf : functions.control = ordered.control := by
    have h := RawStmt.mapExprsM_control (fnPure $C ($st).1) ordered
    rw [hfun] at h
    exact Except.ok.inj h
  have cb : selected.control = functions.control := by
    have h := RawStmt.mapExprsM_control (bytesPure $C ($st).1) functions
    have mapBytes : bytesStmt $C ($st).1 functions =
        functions.mapExprsM (bytesPure $C ($st).1) :=
      bytesStmt_sourceLoop $C ($st).1 functions hf
    rw [← mapBytes, hbytes] at h
    exact Except.ok.inj h
  have orderRun : ElabM.lift (($s).mapExprsM (RawExpr.orderNamed ($sc).funs)) $sc $st $memo =
      .ok ((ordered, $st), $memo) := by rw [horder]; rfl
  have functionRun : ElabM.lift (ordered.mapExprsM (fnPure $C ($st).1)) $sc $st $memo =
      .ok ((functions, $st), $memo) := by rw [hfun]; rfl
  have bytesRun : ElabM.lift (bytesStmt $C ($st).1 functions) $sc $st $memo =
      .ok ((selected, $st), $memo) := by rw [hbytes]; rfl
  dsimp only
  clear hs horder hfun hbytes
  rcases sourceLoop_cases ordered ho with
    ⟨_, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, hv⟩
  all_goals subst ordered
  all_goals cases co
  all_goals
    rcases sourceLoop_cases functions hf with
      ⟨_, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, hv⟩
  all_goals subst functions
  all_goals cases cf
  all_goals
    rcases sourceLoop_cases selected hl with
      ⟨_, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, hv⟩
  all_goals subst selected
  all_goals cases cb
  all_goals try clear ho hf hl
  all_goals
    as_aux_lemma =>
      unfold elabStmtPWith
      conv => lhs; whnf
      rw [orderRun]
      conv => lhs; whnf
      rw [functionRun]
      conv => lhs; whnf
      rw [bytesRun]
      conv => lhs; whnf
      cases hunc : ($sc).unchecked <;>
        simp only [hunc, if_true, Bool.false_eq_true, if_false, pure_bind, bind_pure] <;> rfl
))

private theorem sourceWhile_run (rc : ElabRec C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (a : RawLoopSpec) (c : RawExpr) (b : List RawStmt)
    (receipt : LoopSelection C sc st.1 (.whileLoop a c b)) :
    elabStmtPWith C rc (.whileLoop a c b) sc st memo =
      (lowerLoops none [receipt.selected] >>= rc.elabStmtsP) sc st memo := by
  selected_loop_proof C sc st memo (RawStmt.whileLoop a c b) receipt

private theorem sourceFor_run (rc : ElabRec C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (a : RawLoopSpec) (i u b : List RawStmt) (c : Option RawExpr)
    (receipt : LoopSelection C sc st.1 (.forLoop a i c u b)) :
    elabStmtPWith C rc (.forLoop a i c u b) sc st memo =
      (lowerLoops none [receipt.selected] >>= rc.elabStmtsP) sc st memo := by
  selected_loop_proof C sc st memo (RawStmt.forLoop a i c u b) receipt

private theorem sourceDo_run (rc : ElabRec C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (a : RawLoopSpec) (b : List RawStmt) (c : RawExpr)
    (receipt : LoopSelection C sc st.1 (.doWhile a b c)) :
    elabStmtPWith C rc (.doWhile a b c) sc st memo =
      (lowerLoops none [receipt.selected] >>= rc.elabStmtsP) sc st memo := by
  selected_loop_proof C sc st memo (RawStmt.doWhile a b c) receipt

/-- The selected source-loop route of the unchanged production arm. These
receipts expose every preprocessing result before the actual loop branch. -/
theorem elabStmtPWith_selected_loop (rc : ElabRec C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (s : RawStmt)
    (receipt : LoopSelection C sc st.1 s) :
    elabStmtPWith C rc s sc st memo =
      (lowerLoops none [receipt.selected] >>= rc.elabStmtsP) sc st memo := by
  rcases sourceLoop_cases s receipt.source_loop with
    ⟨a, c, b, hs⟩ | ⟨a, i, c, u, b, hs⟩ | ⟨a, b, c, hs⟩
  · subst s; exact sourceWhile_run C rc sc st memo a c b receipt
  · subst s; exact sourceFor_run C rc sc st memo a i u b c receipt
  · subst s; exact sourceDo_run C rc sc st memo a b c receipt

/-- The actual closed knot statement arm on its selected loop route. The
parent supplies preprocessing receipts and all reached decreases; non-loop
arms, receipt construction and whole-entry stability remain separate. -/
theorem knotF_selected_loop_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (receipt : LoopSelection C sc st.1 s)
    (h : LoopBelow C μ level k receipt.selected sc st memo) :
    knotF C (ElabV2.cut μ level k) (.stmt s) sc st memo =
      knotF C k (.stmt s) sc st memo := by
  have base : ∀ x e, s ≠ .declMemory (.named "#sliceBase") x (some e) := by
    intro x e he
    have hs := receipt.source_loop
    rw [he] at hs
    cases hs
  have decode : slicedDecode? s = none := by
    rcases sourceLoop_cases s receipt.source_loop with
      ⟨_, _, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ | ⟨_, _, _, hs⟩
    all_goals subst s; rfl
  change elabStmtPClosedWith C (callBodyRec C (ElabV2.cut μ level k)) s sc st memo =
    elabStmtPClosedWith C (callBodyRec C k) s sc st memo
  rw [elabStmtPClosedWith_fallback C _ sc s base decode st memo,
      elabStmtPClosedWith_fallback C _ sc s base decode st memo,
      elabStmtPWith_selected_loop C _ sc st memo s receipt,
      elabStmtPWith_selected_loop C _ sc st memo s receipt]
  exact loopContinuation_cut_run C μ level k receipt.selected sc st memo h

end Solidity.ElabAgree
