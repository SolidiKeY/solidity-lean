import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Lookup
/-! Fresh-name passthrough uses parsed names and actual guards, independently of local synthesis. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- The actual early return preserves arbitrary parsed spelling and both state layers. -/
theorem capture_fresh_name_kept (x base : String) (i : Nat) (sc : ElabScope)
    (locals : ECtx) (next : Nat) (memo : CallMemo)
    (parsed : Var.ofName x = .fresh base i)
    (unguarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = false) :
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) := by
  simp only [captureExpr, RawExpr.isLit, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, parsed, pure_bind]
  simp only [read, MonadReader.read, readThe, MonadReaderOf.read, bind,
    ReaderT.bind, StateT.bind, ReaderT.read, pure, ReaderT.pure, StateT.pure,
    liftM, monadLift, MonadLift.monadLift, Except.pure, Except.bind,
    unguarded, Bool.false_eq_true, ↓reduceIte]


/-- A retained local at any depth supplies actual Source inference for the kept spelling.
No child synthesis, canonical-spelling equality or output correspondence is assumed. -/
theorem capture_fresh_name_lookup (S : Source.Ctx) (L : List (String × STy))
    (locals : ECtx) (context : RetainedContext locals L)
    (x base : String) (i : Nat) (sc : ElabScope) (next : Nat) (memo : CallMemo)
    {binding : LocalTy} (found : Semantics.lookupBy x locals = some binding)
    (parsed : Var.ofName x = .fresh base i)
    (unguarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = false) :
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) ∧
    RetainedContext locals L ∧
    ∃ τ, RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩ :=
  ⟨capture_fresh_name_kept C x base i sc locals next memo parsed unguarded,
    context, context.infer_lookup S x found⟩

/-- A missing local does not prevent early capture success. Missing Source-local lookup
is preserved, without asserting anything about environment resolution or Source refusal. -/
theorem capture_fresh_name_missing (L : List (String × STy)) (locals : ECtx)
    (context : RetainedContext locals L) (x base : String) (i : Nat)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (missing : Semantics.lookupBy x locals = none)
    (parsed : Var.ofName x = .fresh base i)
    (unguarded : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) = false) :
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) ∧
    Semantics.lookupBy x locals = none ∧ Semantics.lookupBy x L = none :=
  ⟨capture_fresh_name_kept C x base i sc locals next memo parsed unguarded,
    missing, (context.lookup_none_iff x).mp missing⟩
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
