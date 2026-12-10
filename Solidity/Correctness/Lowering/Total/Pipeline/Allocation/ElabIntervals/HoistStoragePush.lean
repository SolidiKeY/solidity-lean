import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Floor and complete-run joints for the function-value storage-push early return. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Semantics
variable (C : Contract) [FreshNames]

-- Reduce only the production dispatch prefix, retaining its continuations.
set_option hygiene false in
local macro "storage_push_prefix" : tactic => `(tactic| (
  have hfold : (liftM (RawExpr.call callValueName [.field b "push"]).foldConst : ElabM RawExpr) =
      pure (.call callValueName [.field b "push"]) := rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  extract_lets
  split
  all_goals try (rename_i heq; solve | cases heq | simp only [RawExpr.call.injEq, callValueName, String.reduceEq, false_and] at heq)
  case h_21 =>
    exact (‹∀ f args, RawExpr.call callValueName [b.field "push"] = .call f args → False› _ _ rfl).elim
  rename_i f args heq
  obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
  extract_lets fields declared byName byValue structFinish structBuild structOrValue castTail enumTail markedArgs builtinTail

  have hb : (RawExpr.call callValueName [.field b "push"]).bytesLit? = none := rfl
  simp -zeta only [hb, builtinTail]
  have readRun {α : Type} (f : ElabScope → ElabM α) :
      run (read >>= f) sc st m = run (f sc) sc st m := rfl
  rw [readRun]
  have hp : callValueName.startsWith "#bytesPrefix" = false := by decide
  have hh : isHashName callValueName = false := by decide
  simp only [callValueName] at hp hh
  simp -zeta only [hp, hh, callValueName, abiDecodeName, String.reduceBEq, Bool.and_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  dsimp only
  simp -zeta only [enumTail, henum]
  have hc : castTy? callValueName = none := by
    have hu : callValueName.startsWith "uint" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ "uint".data
    have hi : callValueName.startsWith "int" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ "int".data
    unfold castTy? narrowTy?
    rw [hu, hi]
    rfl
  simp -zeta only [castTail, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  simp -zeta only [structOrValue, fields]
  rw [readRun]
  simp -zeta only [hstruct, Bool.false_eq_true, ↓reduceIte]
  simp -zeta only [byValue, beq_self_eq_true, List.isEmpty_nil, ↓reduceIte]
  dsimp only))

/-- The selected production arm preserves the complete generated-statement continuation,
including the potentially failing shape declaration. -/
theorem hoistWith_storagePush_run (rc : ElabRec C) (b : RawExpr)
    (sc : ElabScope) (st st₁ : ECtx × Nat) (m m₁ : CallMemo)
    (P : SProg C) (b₁ : RawExpr) (R : RefTy)
    (p : SPath C st₁.1.toNCtx.ctx (.ref (.array (.ref R))))
    (henum : lookupBy callValueName C.enums = none)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    (hr : run (rc.hoist b) sc st m = .ok (((P, b₁), st₁), m₁))
    (hs : synth C st₁.1.toNCtx b₁ = .ok (.path (.ref (.array (.ref R))) p)) :
    run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m =
      run (do
        let x := toString (Var.fresh "sp" st₁.2)
        let ws := placeShape C st₁.1 (.index b₁ (.num 0))
        let Q ← rc.elabStmtsP [.declStoragePush (rawTyW ws (.ref R) "") x b₁]
        declareShape x ws
        pure (P ++ Q, .name x)) sc (st₁.1, st₁.2 + 1) m₁ := by
  storage_push_prefix
  have bindRun {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      run (x >>= f) sc st m = (run x sc st m).bind
        (fun v => run (f v.1.1) sc v.1.2 v.2) := rfl
  rw [bindRun, hr]
  dsimp only [Except.bind]
  have ctxRun {α : Type} (f : ECtx → ElabM α) :
      run (ctx >>= f) sc st₁ m₁ = run (f st₁.1) sc st₁ m₁ := rfl
  rw [ctxRun, hs]
  rfl

/-- Receiver refusal propagates before synthesis, allocation or generated statements. -/
theorem hoistWith_storagePush_receiver_error (rc : ElabRec C) (b : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) (err : String)
    (henum : lookupBy callValueName C.enums = none)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    (hr : run (rc.hoist b) sc st m = .error err) :
    run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m = .error err := by
  storage_push_prefix
  change (run (rc.hoist b) sc st m).bind _ = _
  rw [hr]
  rfl

/-- The generated statement's error is returned before the shape declaration. -/
theorem hoistWith_storagePush_generated_error (rc : ElabRec C) (b : RawExpr)
    (sc : ElabScope) (st st₁ : ECtx × Nat) (m m₁ : CallMemo)
    (P : SProg C) (b₁ : RawExpr) (R : RefTy)
    (p : SPath C st₁.1.toNCtx.ctx (.ref (.array (.ref R)))) (err : String)
    (henum : lookupBy callValueName C.enums = none)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    (hr : run (rc.hoist b) sc st m = .ok (((P, b₁), st₁), m₁))
    (hs : synth C st₁.1.toNCtx b₁ = .ok (.path (.ref (.array (.ref R))) p))
    (hg : run (rc.elabStmtsP [.declStoragePush
      (rawTyW (placeShape C st₁.1 (.index b₁ (.num 0))) (.ref R) "")
      (toString (Var.fresh "sp" st₁.2)) b₁]) sc (st₁.1, st₁.2 + 1) m₁ = .error err) :
    run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m = .error err := by
  rw [hoistWith_storagePush_run C rc b sc st st₁ m m₁ P b₁ R p henum hstruct hr hs]
  change (run _ sc (st₁.1, st₁.2 + 1) m₁).bind _ = _
  rw [hg]
  rfl

/-- The selected early return keeps a floor using only the two reached callback floors.
The receiver and synthesis equations select this path; no fallthrough is assumed. -/
theorem hoistWith_storagePush_floor (rc : ElabRec C) (b : RawExpr) (n : Nat)
    (sc : ElabScope) (st st₁ st₂ : ECtx × Nat) (m m₁ m₂ : CallMemo)
    (P : SProg C) (b₁ : RawExpr) (R : RefTy)
    (p : SPath C st₁.1.toNCtx.ctx (.ref (.array (.ref R))))
    (out : SProg C × RawExpr)
    (henum : lookupBy callValueName C.enums = none)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    (hr : run (rc.hoist b) sc st m = .ok (((P, b₁), st₁), m₁))
    (hs : synth C st₁.1.toNCtx b₁ = .ok (.path (.ref (.array (.ref R))) p))
    (hb : Above n (rc.hoist b))
    (hg : Above n (rc.elabStmtsP [.declStoragePush
      (rawTyW (placeShape C st₁.1 (.index b₁ (.num 0))) (.ref R) "")
      (toString (Var.fresh "sp" st₁.2)) b₁]))
    (hn : n ≤ st.2)
    (hout : run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m =
      .ok ((out, st₂), m₂)) : n ≤ st₂.2 := by
  rw [hoistWith_storagePush_run C rc b sc st st₁ m m₁ P b₁ R p henum hstruct hr hs] at hout
  have ht := above_bind hg fun Q => above_bind (declareShape_above n
    (toString (Var.fresh "sp" st₁.2)) (placeShape C st₁.1 (.index b₁ (.num 0))))
    fun _ => above_pure n (P ++ Q, RawExpr.name (toString (Var.fresh "sp" st₁.2)))
  exact ht sc (st₁.1, st₁.2 + 1) m₁ out st₂ m₂
    (Nat.le_trans (hb sc st m (P, b₁) st₁ m₁ hn hr) (Nat.le_succ _)) hout

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
