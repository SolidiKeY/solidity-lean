import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSynthesis
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FreshName
/-! Actual scalar child synthesis and Source inference retain the distinct-spelling alias branch. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- The selected scalar child is synthesized in every case. If the selected spelling matches,
its Source child is derived; a distinct parsed alias remains an explicit alternative. -/
theorem selected_scalar_child_classification (S : Source.Ctx) (locals : ECtx)
    (L : List (String × STy)) (context : RetainedContext locals L)
    (x : String) (p : PrimTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p)) :
    (∃ v, synth C locals.toNCtx (.name x) = .ok (.val p v)) ∧
    ∃ (pre suffix : ECtx) (y : String) (binding : LocalTy),
      locals = pre ++ (y, binding) :: suffix ∧
      (∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) ∧
      binding.toLTy = .val p ∧
      ((y = x ∧ Semantics.lookupBy x locals = some binding ∧
        ∃ τ, RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
          ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩) ∨
        (y ≠ x ∧ Var.ofName y = Var.ofName x)) := by
  refine ⟨synth_name_selected_scalar C locals x p found, ?_⟩
  obtain ⟨pre, suffix, y, binding, split, miss, type, outcome⟩ :=
    lookupTy_spelling_outcome x locals (.val p) found
  refine ⟨pre, suffix, y, binding, split, miss, type, ?_⟩
  rcases outcome with ⟨same, raw⟩ | alias
  · exact .inl ⟨same, raw, context.infer_lookup S x raw⟩
  · exact .inr alias
/-- Literal syntax bypasses synthesis and preserves both state layers. -/
theorem capture_literal_eq (e : RawExpr) (literal : e.isLit = true)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo) :
    captureExpr C e sc (locals, next) memo =
      .ok ((([], e), (locals, next)), memo) := by
  simp only [captureExpr, literal, Bool.true_or, ↓reduceIte]
  rfl

/-- Boolean syntax also bypasses synthesis without changing locals, counter or memo. -/
theorem capture_bool_eq (b : Bool) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) :
    captureExpr C (.bool b) sc (locals, next) memo =
      .ok ((([], .bool b), (locals, next)), memo) := rfl

/-- Exact guarded scalar recapture, including freshness failure. The guard forces
synthesis, not allocation for reference names. All metadata queries use the raw
spelling; the supplied scalar child may have selected a distinct parsed alias. -/
theorem capture_guarded_value_eq (x base : String) (i : Nat)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo)
    (p : PrimTy) (v : Val C locals.toNCtx.ctx p) (t : TExpr C locals.toNCtx.ctx)
    (parsed : Var.ofName x = .fresh base i)
    (guarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = true)
    (child : synth C locals.toNCtx (.name x) = .ok t)
    (value : t.toVal? = some ⟨p, v⟩) :
    captureExpr C (.name x) sc (locals, next) memo =
      (checkFresh C locals (toString (Var.fresh "se" next))).map (fun _ =>
        ((([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))],
          .name (toString (Var.fresh "se" next))),
          ((toString (Var.fresh "se" next), .val p (widthIn C locals (.name x))
            (scalarShape C locals (.name x))) :: locals, next + 1)), memo)) := by
  simp only [captureExpr, RawExpr.isLit, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, parsed, pure_bind, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read, synthM, nctx, ctx, bind, get, getThe,
    MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, guarded, ↓reduceIte,
    child]
  cases t
  case' path T path => cases T
  case' mpath T path => cases T
  all_goals try (solve | cases value)
  all_goals
    simp only [value, bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
      StateT.pure, StateT.get, Except.bind, Except.pure]
  all_goals
    cases hf : (rawFnTyOfExpr? C locals (.name x)).orElse
      (fun _ => fnTyOfExpr C locals (.name x)) <;>
    cases hb : bytesOf? C locals (.name x) <;>
    cases ha : markOf? C locals "#address" (.name x) <;>
    cases he : markOf? C locals "#enum" (.name x) <;>
    cases fresh : checkFresh C locals (toString (Var.fresh "se" next)) <;>
    simp only [scalarShape, hf, hb, ha, he, List.forIn_cons, List.forIn_nil,
      bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, SuccessfulExpr.captureAs_run, fresh, Except.map,
      SuccessfulExpr.declareShape_run, ECtx.setShape, beq_self_eq_true, ↓reduceIte] <;> rfl

/-- Exact guarded scalar recapture, including freshness failure. The guard forces
synthesis, not allocation for reference names. All metadata queries use the raw
spelling; the supplied scalar child may have selected a distinct parsed alias. -/
theorem capture_guarded_scalar_eq (x base : String) (i : Nat)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo)
    (p : PrimTy) (v : Val C locals.toNCtx.ctx p)
    (parsed : Var.ofName x = .fresh base i)
    (guarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = true)
    (child : synth C locals.toNCtx (.name x) = .ok (.val p v)) :
    captureExpr C (.name x) sc (locals, next) memo =
      (checkFresh C locals (toString (Var.fresh "se" next))).map (fun _ =>
        ((([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))],
          .name (toString (Var.fresh "se" next))),
          ((toString (Var.fresh "se" next), .val p (widthIn C locals (.name x))
            (scalarShape C locals (.name x))) :: locals, next + 1)), memo)) :=
  capture_guarded_value_eq C x base i sc locals next memo p v (.val p v)
    parsed guarded child rfl

/-- The allocator advances only the counter, preserving locals and memo for every base. -/
theorem freshCapture_state_eq (base : String) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) :
    freshCapture base sc (locals, next) memo =
      .ok ((Var.fresh base next, (locals, next + 1)), memo) := rfl

/-- Successful guarded scalar capture selects the canonical generated name and
threads all state exactly. The existing Outcome export retains the full initializer
and metadata evidence; no raw-name canonicality premise is imposed. -/
theorem capture_guarded_value_success (x base : String) (i : Nat)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo)
    (p : PrimTy) (v : Val C locals.toNCtx.ctx p) (t : TExpr C locals.toNCtx.ctx)
    (parsed : Var.ofName x = .fresh base i)
    (guarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = true)
    (child : synth C locals.toNCtx (.name x) = .ok t)
    (value : t.toVal? = some ⟨p, v⟩)
    {out locals' next' memo'}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    out.2 = .name (toString (Var.fresh "se" next)) ∧
    Var.ofName (toString (Var.fresh "se" next)) = .fresh "se" next ∧
    locals' = (toString (Var.fresh "se" next), .val p (widthIn C locals (.name x))
      (scalarShape C locals (.name x))) :: locals ∧
    next' = next + 1 ∧ memo' = memo ∧
    Outcome C (.name x) locals next out locals' next' := by
  have outcome := (captureExpr_success C (.name x) sc locals next memo
    out locals' next' memo' run).2.1
  rw [capture_guarded_value_eq C x base i sc locals next memo p v t parsed guarded child value] at run
  cases fresh : checkFresh C locals (toString (Var.fresh "se" next)) with
  | error err => simp only [fresh, Except.map] at run; cases run
  | ok unit =>
    cases unit
    simp only [fresh, Except.map] at run
    cases run
    exact ⟨rfl, fresh_roundTrip "se" (by simp) next, rfl, rfl, rfl, outcome⟩

/-- Successful guarded scalar capture selects the canonical generated name and
threads all state exactly. The existing Outcome export retains the full initializer
and metadata evidence; no raw-name canonicality premise is imposed. -/
theorem capture_guarded_scalar_success (x base : String) (i : Nat)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo)
    (p : PrimTy) (v : Val C locals.toNCtx.ctx p)
    (parsed : Var.ofName x = .fresh base i)
    (guarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = true)
    (child : synth C locals.toNCtx (.name x) = .ok (.val p v))
    {out locals' next' memo'}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    out.2 = .name (toString (Var.fresh "se" next)) ∧
    Var.ofName (toString (Var.fresh "se" next)) = .fresh "se" next ∧
    locals' = (toString (Var.fresh "se" next), .val p (widthIn C locals (.name x))
      (scalarShape C locals (.name x))) :: locals ∧
    next' = next + 1 ∧ memo' = memo ∧
    Outcome C (.name x) locals next out locals' next' :=
  capture_guarded_value_success C x base i sc locals next memo p v (.val p v)
    parsed guarded child rfl run

/-- A guarded fresh spelling propagates the actual synthesis refusal unchanged.
The early passthrough cannot hide this error once any guard is active. -/
theorem capture_guarded_error_eq (x base : String) (i : Nat)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo) (err : String)
    (parsed : Var.ofName x = .fresh base i)
    (guarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = true)
    (child : synth C locals.toNCtx (.name x) = .error err) :
    captureExpr C (.name x) sc (locals, next) memo = .error err := by
  simp only [captureExpr, RawExpr.isLit, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, parsed, pure_bind, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read, synthM, nctx, ctx, bind, get, getThe,
    MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, guarded, ↓reduceIte, child]

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
