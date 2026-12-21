import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Reference
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FreshName
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSynthesis

/-! Selected memory-reference names retain the actual fresh bypass and mapping-refusal guards. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]

/-- A mapping-bearing selected memory name refuses unless its actual parsed-fresh guard bypasses synthesis. -/
theorem capture_mem_selected_mapping_eq (locals : ECtx) (x : String) (R : RefTy)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R))
    (hm : (Ty.ref R).mapFree = false) :
    captureExpr C (.name x) sc (locals, next) memo =
      match Var.ofName x with
      | .user _ => .error s!"{x} is a memory local of a type that holds a mapping"
      | .fresh _ i =>
        if (C.rootType x).isSome || sc.mutableFreshNames.contains x ||
            sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2)) then
          .error s!"{x} is a memory local of a type that holds a mapping"
        else .ok ((([], .name x), (locals, next)), memo) := by
  have refused := synth_name_selected_mem_refused C locals x R found hm
  cases parsed : Var.ofName x with
  | user name =>
    simp only [captureExpr, RawExpr.isLit, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, parsed, pure_bind, synthM, nctx, ctx, bind, get, getThe,
      MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift,
      ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
      ElabM.lift, StateT.lift, Except.bind, Except.pure, refused]
  | fresh base i =>
    cases guard : ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
      sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) with
    | false =>
      simp only [guard, Bool.false_eq_true, ↓reduceIte]
      exact capture_fresh_name_kept C x base i sc locals next memo parsed guard
    | true =>
      simp only [captureExpr, RawExpr.isLit, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, parsed, pure_bind, read, MonadReader.read, readThe,
        MonadReaderOf.read, ReaderT.read, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift,
        ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
        ElabM.lift, StateT.lift, Except.bind, Except.pure, guard, ↓reduceIte, refused]

/-- Every successful selected memory-name capture is unchanged, including mapping-bearing bypasses. -/
theorem capture_mem_selected_success (locals : ECtx) (x : String) (R : RefTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ memo1 = memo := by
  cases hm : (Ty.ref R).mapFree with
  | true =>
    rw [capture_mem_selected C locals x R sc next memo found hm] at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
    have refused := synth_name_selected_mem_refused C locals x R found hm
    obtain ⟨same, outcome, _⟩ := captureExpr_success C (.name x) sc
      locals next memo out locals1 next1 memo1 run
    cases outcome with
    | kept => exact ⟨rfl, rfl, rfl, same⟩
    | scalar p v child fresh =>
      obtain ⟨t, hs, _⟩ := child
      rw [refused] at hs
      cases hs
    | storage r path child fresh => rw [refused] at child; cases child
    | memory r path child fresh => rw [refused] at child; cases child
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
