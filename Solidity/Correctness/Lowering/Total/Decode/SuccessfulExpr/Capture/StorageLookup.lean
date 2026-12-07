import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Reference
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup

/-! First matching storage aliases behind arbitrary prefixes retain their Source identity. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (STy Typed)
variable (C : Contract) [FreshNames]

/-- The selected alias retains its exact Source type witness, including noncanonical rows.
Nominal identity comes from the witness, not from the erased reference alone. -/
theorem RetainedBinding.storage_witness {R : RefTy} {rows : List (String × Nat)} {τ : STy}
    (binding : RetainedBinding (.alias R rows) τ) :
    ∃ (C₀ : Contract) (S₀ : Source.Ctx) (raw : RawTy)
      (canonical : List (String × Nat)) (t : Source.Syn .typeName),
      ErasedWitness C₀ S₀ .storage raw (.ref R) canonical t τ ∧
      RetainedRows (.ref R) canonical rows := by
  cases binding with
  | existing h =>
    cases h with
    | scalar h => cases h
    | storage C₀ S₀ w => exact ⟨C₀, S₀, _, _, _, .existing w, RetainedRows.refl _ _⟩
  | storage C₀ S₀ w rows => exact ⟨C₀, S₀, _, _, _, w, rows⟩

/-- Only names preceding the first parsed match must miss; the suffix is unrestricted. -/
theorem storage_prefix_lookup (x : String) (pre suffix : ECtx) (R : RefTy)
    (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) :
    (pre ++ (x, .alias R rows) :: suffix).toNCtx.lookupTy (Var.ofName x) =
      some (.alias R) ∧
    Semantics.lookupBy x (pre ++ (x, .alias R rows) :: suffix) = some (.alias R rows) := by
  constructor
  · rw [lookupTy_skip_prefix x pre _ miss]
    simp only [ECtx.toNCtx, List.map_cons, LocalTy.toLTy, NCtx.lookupTy, ↓reduceIte]
  · rw [lookupBy_skip_parsed_prefix x pre _ miss]
    simp only [Semantics.lookupBy, ↓reduceIte]

/-- Actual synthesis and capture follow from the first matching alias, without child premises.
All spellings, locals, counter and both memo fields remain unchanged, even for fresh names. -/
theorem storage_prefix_execution (x : String) (pre suffix : ECtx) (R : RefTy)
    (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    let locals := pre ++ (x, .alias R rows) :: suffix
    (∃ sp, synth C locals.toNCtx (.name x) = .ok (.path (.ref R) sp)) ∧
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) := by
  have found := (storage_prefix_lookup x pre suffix R rows miss).1
  exact ⟨synth_name_selected_alias C _ x R found,
    capture_alias_selected C _ x R sc next memo found⟩

/-- A retained context derives the actual Source identifier and its exact witnessed type.
Neither Source inference nor model synthesis is assumed. The selected alias shadows matching bindings in the suffix. -/
theorem storage_prefix_correspondence (S : Source.Ctx) (L : List (String × STy))
    (x : String) (pre suffix : ECtx) (R : RefTy) (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    (context : RetainedContext (pre ++ (x, .alias R rows) :: suffix) L)
    (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    let locals := pre ++ (x, .alias R rows) :: suffix
    (∃ sp, synth C locals.toNCtx (.name x) = .ok (.path (.ref R) sp)) ∧
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) ∧
    ∃ τ, RetainedBinding (.alias R rows) τ ∧ Semantics.lookupBy x L = some τ ∧
      (∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩) ∧
      ∃ (C₀ : Contract) (S₀ : Source.Ctx) (raw : RawTy)
      (canonical : List (String × Nat)) (t : Source.Syn .typeName),
        ErasedWitness C₀ S₀ .storage raw (.ref R) canonical t τ ∧
        RetainedRows (.ref R) canonical rows := by
  obtain ⟨synthesis, execution⟩ := storage_prefix_execution C x pre suffix R rows miss sc next memo
  obtain ⟨τ, binding, lookup, inference⟩ := context.infer_lookup S x
    (storage_prefix_lookup x pre suffix R rows miss).2
  exact ⟨synthesis, execution, τ, binding, lookup, inference, binding.storage_witness⟩

/-- Reading an actual successful run preserves the complete retained context and both memo states. -/
theorem storage_prefix_success (x : String) (pre suffix : ECtx) (R : RefTy)
    (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    {L : List (String × STy)}
    (context : RetainedContext (pre ++ (x, .alias R rows) :: suffix) L)
    {sc next memo out locals' next' memo'}
    (run : captureExpr C (.name x) sc (pre ++ (x, .alias R rows) :: suffix, next) memo =
      .ok ((out, (locals', next')), memo')) :
    out = ([], .name x) ∧ locals' = pre ++ (x, .alias R rows) :: suffix ∧
      next' = next ∧ memo'.starts = memo.starts ∧ memo'.bodies = memo.bodies ∧
      RetainedContext locals' L := by
  rw [(storage_prefix_execution C x pre suffix R rows miss sc next memo).2] at run
  cases run
  exact ⟨rfl, rfl, rfl, rfl, rfl, context⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
