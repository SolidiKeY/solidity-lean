import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ReferenceName

/-! First matching memory references under arbitrary retained prefixes.
Parsed-name avoidance is essential: distinct raw spellings can alias intrinsically.
The retained witness, rather than erased metadata, determines the Source type and location.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (STy Typed)
variable (C : Contract) [FreshNames]

/-- The selected memory binding supplies both intrinsic and raw first-match lookup.
The suffix is unrestricted, including duplicate names of different types. -/
theorem memory_prefix_lookup (pre suffix : ECtx) (x : String) (R : RefTy)
    (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) :
    (ECtx.toNCtx (pre ++ (x, .mem R rows) :: suffix)).lookupTy (Var.ofName x) =
      some (.mem R) ∧
    Semantics.lookupBy x (pre ++ (x, .mem R rows) :: suffix) = some (.mem R rows) := by
  constructor
  · rw [lookupTy_skip_prefix x pre _ miss]
    simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy, LocalTy.toLTy, ↓reduceIte]
  · rw [lookupBy_skip_parsed_prefix x pre _ miss]
    simp only [Semantics.lookupBy, ↓reduceIte]

/-- Actual memory synthesis and Source inference are derived from first selection
and retained witnesses; neither child conclusion is a premise. -/
theorem memory_prefix_children (S : Source.Ctx) (L : List (String × STy))
    (pre suffix : ECtx) (x : String) (R : RefTy) (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    (context : RetainedContext (pre ++ (x, .mem R rows) :: suffix) L)
    (hm : (Ty.ref R).mapFree = true) :
    (∃ mp, synth C (ECtx.toNCtx (pre ++ (x, .mem R rows) :: suffix)) (.name x) =
      .ok (.mpath (.ref R) mp)) ∧
    ∃ τ, RetainedBinding (.mem R rows) τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩ := by
  obtain ⟨found, raw⟩ := memory_prefix_lookup pre suffix x R rows miss
  exact ⟨synth_name_selected_mem C _ x R found hm, context.infer_lookup S x raw⟩

/-- A map-free retained memory reference captures without allocation at any depth,
with exact original rows, counter and memo, and an actually inferred Source child. -/
theorem capture_memory_prefix (S : Source.Ctx) (L : List (String × STy))
    (pre suffix : ECtx) (x : String) (R : RefTy) (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    (context : RetainedContext (pre ++ (x, .mem R rows) :: suffix) L)
    (hm : (Ty.ref R).mapFree = true) (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    captureExpr C (.name x) sc (pre ++ (x, .mem R rows) :: suffix, next) memo =
      .ok ((([], .name x), (pre ++ (x, .mem R rows) :: suffix, next)), memo) ∧
    RetainedContext (pre ++ (x, .mem R rows) :: suffix) L ∧
    ∃ τ, RetainedBinding (.mem R rows) τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩ := by
  obtain ⟨found, raw⟩ := memory_prefix_lookup pre suffix x R rows miss
  exact ⟨capture_mem_selected C _ x R sc next memo found hm,
    context, context.infer_lookup S x raw⟩

/-- All successful runs retain the same correspondence, including mapping-containing
fresh-name bypasses. No map-free hypothesis narrows this successful domain. -/
theorem capture_memory_prefix_success (S : Source.Ctx) (L : List (String × STy))
    (pre suffix : ECtx) (x : String) (R : RefTy) (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    (context : RetainedContext (pre ++ (x, .mem R rows) :: suffix) L)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (pre ++ (x, .mem R rows) :: suffix, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    out = ([], .name x) ∧ locals1 = pre ++ (x, .mem R rows) :: suffix ∧
    next1 = next ∧ memo1 = memo ∧ RetainedContext locals1 L ∧
    ∃ τ, RetainedBinding (.mem R rows) τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩ := by
  obtain ⟨found, raw⟩ := memory_prefix_lookup pre suffix x R rows miss
  obtain ⟨rfl, rfl, rfl, rfl⟩ := capture_mem_selected_success C _ x R found run
  exact ⟨rfl, rfl, rfl, rfl, context, context.infer_lookup S x raw⟩

/-- The exact mapping refusal is conditional on reaching synthesis: the implementation's
fresh-name fast path remains successful and preserves both state layers. -/
theorem capture_memory_prefix_mapping (pre suffix : ECtx) (x : String) (R : RefTy)
    (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    (hm : (Ty.ref R).mapFree = false) (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    captureExpr C (.name x) sc (pre ++ (x, .mem R rows) :: suffix, next) memo =
      match Var.ofName x with
      | .user _ => .error s!"{x} is a memory local of a type that holds a mapping"
      | .fresh _ i =>
        if (C.rootType x).isSome || sc.mutableFreshNames.contains x ||
            sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2)) then
          .error s!"{x} is a memory local of a type that holds a mapping"
        else .ok ((([], .name x), (pre ++ (x, .mem R rows) :: suffix, next)), memo) :=
  capture_mem_selected_mapping_eq C _ x R sc next memo
    (memory_prefix_lookup pre suffix x R rows miss).1 hm

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
