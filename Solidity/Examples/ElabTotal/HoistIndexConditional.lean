import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Lowering.Total.Versions.Marked
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-! Native controls for exact refusals and state-sensitive cut hypotheses.
The ordinary call operands below go directly to the supplied knot; their
callback equalities are proved from the actual measure decreases. -/
namespace Solidity.Examples.ElabTotal.HoistIndexConditional
open Semantics ElabAgree
private theorem g_narrow : narrowTy? "g" = none := by
  rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk]
  rfl

private theorem g_bytes : bytesTy? "g" = none := by
  rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.bytesTy?_mk]
  rfl

private theorem cast_none (f : String) (hn : narrowTy? f = none)
    (hf : f ∉ ["uint", "uint256", "int", "int256"]) : castTy? f = none := by
  unfold castTy?
  rw [hn]
  dsimp only
  split <;> first | rfl | (exfalso; apply hf; simp)

private theorem g_cast : castTy? "g" = none :=
  cast_none "g" g_narrow (by decide)

private theorem effect_call : (RawExpr.call "g" []).hasIncDec = true := by
  simp only [RawExpr.hasIncDec, RawExpr.any, g_cast, g_bytes,
    List.attach_nil, List.any_nil, Bool.or_false]
  decide

variable (C : Contract) [FreshNames]

private theorem call_run (knot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C knot).hoist (.call f []) sc st memo =
      knot (.hoist (.call f [])) sc st memo := by
  rfl

private theorem index_error (rc : ElabRec C) (e idx : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (err : String)
    (refuses : rc.hoist e sc st memo = .error err) :
    hoistWith C rc (.index e idx) sc st memo = .error err := by
  have hlift : (liftM (RawExpr.index e idx).foldConst : ElabM RawExpr) =
      pure (.index e idx) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  change (rc.hoist e sc st memo >>= _) = .error err
  rw [refuses]
  rfl

/-- An effectful ordinary call requests the index only after capture succeeds. -/
private theorem effect_reached (sc : ElabScope) (base : RawExpr)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) :
    IndexReached C sc (.call "g" []) base st memo st' memo' ↔
      ∃ Pc held, captureExpr C base sc st memo = .ok (((Pc, held), st'), memo') := by
  have effect := effect_call
  constructor
  · intro h
    cases h with
    | effect effect hc =>
      exact ⟨_, _, by simpa only [RawExpr.any, List.attach_nil, List.any_nil, Bool.or_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] using hc⟩
    | power noEffect => exact (noEffect effect).elim
    | direct noEffect => exact (noEffect effect).elim
  · rintro ⟨Pc, held, hc⟩
    apply IndexReached.effect (Pc := Pc) (base' := held) effect
    simpa only [RawExpr.any, List.attach_nil, List.any_nil, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hc

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- A refusing first callback preserves the exact error with no decrease,
certificate, or agreement premise for the arbitrary index operand. -/
example (μ : ElabV2.Call → ElabScope → α)
    (knot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (cutoff : α)
    (idx : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (err : String)
    (base_lt : WellFoundedRelation.rel (μ (.hoist (.call "base" [])) sc) cutoff)
    (refuses : knot (.hoist (.call "base" [])) sc st memo = .error err) :
    knotF C (ElabV2.cut μ cutoff knot) (.hoist (.index (.call "base" []) idx))
      sc st memo = .error err := by
  have agreement := knotF_index_cut_run_eq C μ knot cutoff (.call "base" []) idx sc st memo
    (fun child s m => child = .call "base" [] ∧ s = st ∧ m = memo)
    (by
      intro child _ s m h
      rcases h with ⟨hc, hs, hm⟩
      subst child; subst s; subst m
      rw [call_run, call_run]
      exact index_cut_callback_run_eq C μ knot cutoff _ sc st memo base_lt)
    ⟨rfl, rfl, rfl⟩
    (by
      intro P base st' memo' hb
      rw [call_run] at hb
      rw [refuses] at hb
      contradiction)
  rw [← agreement]
  change hoistWith C (callBodyRec C knot) (.index (.call "base" []) idx) sc st memo = _
  apply index_error C (callBodyRec C knot) (.call "base" []) idx sc st memo err
  rw [call_run]
  exact refuses

/-- Successful base/capture outputs may change the whole state and memo.
The only second-child obligation is discharged at that actual resulting state. -/
example (μ : ElabV2.Call → ElabScope → α)
    (knot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (cutoff : α)
    (sc : ElabScope) (st s1 s2 : ECtx × Nat) (memo m1 m2 : CallMemo)
    (P Pc : SProg C) (base held : RawExpr)
    (base_run : knot (.hoist (.call "base" [])) sc st memo = .ok (((P, base), s1), m1))
    (capture_run : captureExpr C base sc s1 m1 = .ok (((Pc, held), s2), m2))
    (base_lt : WellFoundedRelation.rel (μ (.hoist (.call "base" [])) sc) cutoff)
    (index_lt : WellFoundedRelation.rel (μ (.hoist (.call "g" [])) sc) cutoff) :
    knotF C knot (.hoist (.index (.call "base" []) (.call "g" []))) sc st memo =
      knotF C (ElabV2.cut μ cutoff knot)
        (.hoist (.index (.call "base" []) (.call "g" []))) sc st memo := by
  apply knotF_index_cut_run_eq C μ knot cutoff _ _ sc st memo
    (fun child s m => (child = .call "base" [] ∧ s = st ∧ m = memo) ∨
      (child = .call "g" [] ∧ s = s2 ∧ m = m2))
  · intro child _ s m h
    rcases h with ⟨hc, hs, hm⟩ | ⟨hc, hs, hm⟩
    · subst child; subst s; subst m
      rw [call_run, call_run]
      exact index_cut_callback_run_eq C μ knot cutoff _ sc st memo base_lt
    · subst child; subst s; subst m
      rw [call_run, call_run]
      exact index_cut_callback_run_eq C μ knot cutoff _ sc s2 m2 index_lt
  · exact .inl ⟨rfl, rfl, rfl⟩
  · intro P' base' s1' m1' hb s2' m2' reached
    rw [call_run] at hb
    rw [base_run] at hb
    cases hb
    rcases (effect_reached C sc base s1 s2' m1 m2').mp reached with ⟨Pc', held', hc⟩
    rw [capture_run] at hc
    cases hc
    exact .inr ⟨rfl, rfl, rfl⟩

/-- State-sensitive companion of the success control: index agreement is
assumed only at the state and memo returned by base evaluation and capture,
so the conclusion needs `base_run` and `capture_run` to reach it. -/
example (μ : ElabV2.Call → ElabScope → α)
    (knot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (cutoff : α)
    (sc : ElabScope) (st s1 s2 : ECtx × Nat) (memo m1 m2 : CallMemo)
    (P Pc : SProg C) (base held : RawExpr)
    (base_run : knot (.hoist (.call "base" [])) sc st memo = .ok (((P, base), s1), m1))
    (capture_run : captureExpr C base sc s1 m1 = .ok (((Pc, held), s2), m2))
    (base_lt : WellFoundedRelation.rel (μ (.hoist (.call "base" [])) sc) cutoff)
    (index_at : knot (.hoist (.call "g" [])) sc s2 m2 =
      ElabV2.cut μ cutoff knot (.hoist (.call "g" [])) sc s2 m2) :
    knotF C knot (.hoist (.index (.call "base" []) (.call "g" []))) sc st memo =
      knotF C (ElabV2.cut μ cutoff knot)
        (.hoist (.index (.call "base" []) (.call "g" []))) sc st memo := by
  apply knotF_index_cut_run_eq C μ knot cutoff _ _ sc st memo
    (fun child s m => (child = .call "base" [] ∧ s = st ∧ m = memo) ∨
      (child = .call "g" [] ∧ s = s2 ∧ m = m2))
  · intro child _ s m h
    rcases h with ⟨hc, hs, hm⟩ | ⟨hc, hs, hm⟩
    · subst child; subst s; subst m
      rw [call_run, call_run]
      exact index_cut_callback_run_eq C μ knot cutoff _ sc st memo base_lt
    · subst child; subst s; subst m
      rw [call_run, call_run]
      exact index_at
  · exact .inl ⟨rfl, rfl, rfl⟩
  · intro P' base' s1' m1' hb s2' m2' reached
    rw [call_run, base_run] at hb
    cases hb
    rcases (effect_reached C sc base s1 s2' m1 m2').mp reached with ⟨Pc', held', hc⟩
    rw [capture_run] at hc
    cases hc
    exact .inr ⟨rfl, rfl, rfl⟩

/-- A failing capture creates no second-child certificate, even though the
base succeeded and the syntax asks for an effectful index. -/
example (μ : ElabV2.Call → ElabScope → α)
    (knot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (cutoff : α)
    (sc : ElabScope) (st s1 : ECtx × Nat) (memo m1 : CallMemo)
    (P : SProg C) (base : RawExpr) (err : String)
    (base_run : knot (.hoist (.call "base" [])) sc st memo = .ok (((P, base), s1), m1))
    (capture_refuses : captureExpr C base sc s1 m1 = .error err)
    (base_lt : WellFoundedRelation.rel (μ (.hoist (.call "base" [])) sc) cutoff) :
    knotF C knot (.hoist (.index (.call "base" []) (.call "g" []))) sc st memo =
      knotF C (ElabV2.cut μ cutoff knot)
        (.hoist (.index (.call "base" []) (.call "g" []))) sc st memo := by
  apply knotF_index_cut_run_eq C μ knot cutoff _ _ sc st memo
    (fun child s m => child = .call "base" [] ∧ s = st ∧ m = memo)
  · intro child _ s m h
    rcases h with ⟨hc, hs, hm⟩
    subst child; subst s; subst m
    rw [call_run, call_run]
    exact index_cut_callback_run_eq C μ knot cutoff _ sc st memo base_lt
  · exact ⟨rfl, rfl, rfl⟩
  · intro P' base' s1' m1' hb s2 m2 reached
    rw [call_run] at hb
    rw [base_run] at hb
    cases hb
    rcases (effect_reached C sc base s1 s2 m1 m2).mp reached with ⟨Pc, held, hc⟩
    rw [capture_refuses] at hc
    contradiction

end Solidity.Examples.ElabTotal.HoistIndexConditional
