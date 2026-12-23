import Solidity.Correctness.Elab.HoistBasicCongruence
import Solidity.Correctness.Elab.CallBodyCut

/-! Reached-state agreement for ordinary indexing. The structural children
retain the entire elaboration state, including the memo table. -/
namespace Solidity.ElabAgree
open Semantics

/-- A bind only asks about its continuation after a successful first run. -/
private theorem bind_run_eq {α β : Type} (x y : ElabM α)
    (f g : α → ElabM β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hx : x sc st memo = y sc st memo)
    (hf : ∀ a st' memo', x sc st memo = .ok ((a, st'), memo') →
      f a sc st' memo' = g a sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((a, s), m) ← x sc st memo; f a sc s m) =
    (do let ((a, s), m) ← y sc st memo; g a sc s m)
  rw [← hx]
  cases h : x sc st memo with
  | error err => rfl
  | ok out =>
    rcases out with ⟨⟨a, s⟩, m⟩
    exact hf a s m h

private theorem ctx_bind_run {α : Type} (f : ECtx → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (ctx >>= f) sc st memo = f st.1 sc st memo := rfl

private theorem read_bind_run {α : Type} (f : ElabScope → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (read >>= f) sc st memo = f sc sc st memo := rfl

variable (C : Contract) [FreshNames]

/-- The state at which the index operand is actually requested. Capture
refusals have no constructor; neither does the branch which skips the index. -/
inductive IndexReached (sc : ElabScope) (idx base : RawExpr)
    (st : ECtx × Nat) (memo : CallMemo) : (ECtx × Nat) → CallMemo → Prop
  | effect {Pc base' st' memo'} : idx.hasIncDec = true →
      (if storageMappingAlias? C st.1 base && idx.any (fun
          | .assign target _ => storageMappingAlias? C st.1 target
          | _ => false) then forceArg C base else captureExpr C base)
        sc st memo = .ok (((Pc, base'), st'), memo') →
      IndexReached sc idx base st memo st' memo'
  | power {Pc base' st' memo'} : idx.hasIncDec ≠ true →
      powerDataNeeded C sc st.1 idx = true →
      captureExpr C base sc st memo = .ok (((Pc, base'), st'), memo') →
      IndexReached sc idx base st memo st' memo'
  | direct : idx.hasIncDec ≠ true → powerDataNeeded C sc st.1 idx ≠ true →
      (idx.hasIdxLen || idx.hasCast || hasNarrow C st.1 idx) = true →
      IndexReached sc idx base st memo st memo

/-- Pointwise production congruence: the second operand is required only at
states reached after the first operand and any intervening capture succeed. -/
theorem hoistWith_index_run_eq (rc rd : ElabRec C) (sc : ElabScope)
    (e idx : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (he : rc.hoist e sc st memo = rd.hoist e sc st memo)
    (hi : ∀ P base st' memo',
      rc.hoist e sc st memo = .ok (((P, base), st'), memo') →
      ∀ st'' memo'', IndexReached C sc idx base st' memo' st'' memo'' →
        rc.hoist idx sc st'' memo'' = rd.hoist idx sc st'' memo'') :
    hoistWith C rc (.index e idx) sc st memo =
      hoistWith C rd (.index e idx) sc st memo := by
  suffices h : hoistWith C rc (.index e idx) sc st memo =
      hoistWith C {rc with hoist := rd.hoist} (.index e idx) sc st memo by
    exact h.trans (hoistWith_index_agree C {rc with hoist := rd.hoist} rd sc e idx
      (agree_refl _ _) (agree_refl _ _) st memo)
  have hlift : (liftM (RawExpr.index e idx).foldConst : ElabM RawExpr) =
      pure (.index e idx) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  apply bind_run_eq _ _ _ _ sc st memo he
  rintro ⟨P, base⟩ st' memo' hb
  dsimp only
  by_cases effect : idx.hasIncDec = true
  · simp only [if_pos effect, ctx_bind_run]
    split <;> rename_i capture
    all_goals
      apply bind_run_eq _ _ _ _ sc st' memo' rfl
      rintro ⟨Pc, base'⟩ st'' memo'' hc
      apply bind_run_eq _ _ _ _ sc st'' memo''
      · apply hi P base st' memo' hb st'' memo''
        apply IndexReached.effect (Pc := Pc) (base' := base') effect
        split <;> first | exact hc | contradiction
      · intros; rfl
  · simp only [if_neg effect, read_bind_run, ctx_bind_run]
    split <;> rename_i power
    · apply bind_run_eq _ _ _ _ sc st' memo' rfl
      rintro ⟨Pc, base'⟩ st'' memo'' hc
      apply bind_run_eq _ _ _ _ sc st'' memo''
      · exact hi P base st' memo' hb st'' memo'' (.power effect power hc)
      · intros; rfl
    · simp only [ctx_bind_run]
      split <;> rename_i check
      · apply bind_run_eq _ _ _ _ sc st' memo'
        · exact hi P base st' memo' hb st' memo' (.direct effect power check)
        · intros; rfl
      · rfl

section Cut
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

omit [FreshNames] in
/-- A direct callback is preserved under its named strict decrease at the
actual input and reader scope. This is available to child certificates; the
ordinary index arm itself makes no direct knot callback. -/
theorem index_cut_callback_run_eq (μ : ElabV2.Call → ElabScope → α)
    (knot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (cutoff : α)
    (input : ElabV2.Call) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (callback_lt : WellFoundedRelation.rel (μ input sc) cutoff) :
    knot input sc st memo = ElabV2.cut μ cutoff knot input sc st memo := by
  simp only [ElabV2.cut, if_pos callback_lt]
  rfl

/-- The ordinary knot index arm agrees with its cut from a complete initial
state. `ready` is the consuming lane's child certificate, not an agreement
assumption for this index. The induction hypothesis is used only for the two
strictly smaller syntax operands. Its second use receives the actual state
after the first operand and the selected capture, and is absent on refusal.
No stability or particular rank is assumed. -/
theorem knotF_index_cut_run_eq (μ : ElabV2.Call → ElabScope → α)
    (knot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (cutoff : α)
    (e idx : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ready : RawExpr → (ECtx × Nat) → CallMemo → Prop)
    (child_ih : ∀ child, child.nodes < (RawExpr.index e idx).nodes →
      ∀ s m, ready child s m →
        (callBodyRec C knot).hoist child sc s m =
          (callBodyRec C (ElabV2.cut μ cutoff knot)).hoist child sc s m)
    (base_ready : ready e st memo)
    (index_ready : ∀ P base st' memo',
      (callBodyRec C knot).hoist e sc st memo = .ok (((P, base), st'), memo') →
      ∀ st'' memo'', IndexReached C sc idx base st' memo' st'' memo'' →
        ready idx st'' memo'') :
    knotF C knot (.hoist (.index e idx)) sc st memo =
      knotF C (ElabV2.cut μ cutoff knot) (.hoist (.index e idx)) sc st memo := by
  have base_lt : e.nodes < (RawExpr.index e idx).nodes := by
    simp only [RawExpr.nodes]; omega
  have index_lt : idx.nodes < (RawExpr.index e idx).nodes := by
    simp only [RawExpr.nodes]; omega
  apply hoistWith_index_run_eq C (callBodyRec C knot)
    (callBodyRec C (ElabV2.cut μ cutoff knot)) sc e idx st memo
  · exact child_ih e base_lt st memo base_ready
  · intro P base st' memo' hb st'' memo'' reached
    exact child_ih idx index_lt st'' memo''
      (index_ready P base st' memo' hb st'' memo'' reached)

end Cut
end Solidity.ElabAgree
