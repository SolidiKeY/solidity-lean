import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarRetained
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ReferenceContext
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
/-!
Every successful name capture under a retained context, with no selection premise: the
intrinsic selection is split exhaustively. A selected reference is kept with its context, and
its raw spelling has a Source child or is absent on both sides; a scalar selected under its
own spelling has its Source child and, when captured, a fresh slot. The three residual classes
(no local, a distinct spelling with the same parsed name, a non-value binding) are named and
keep only the exact producer outcome. For no local, `capture_unbound_name` refines that
outcome: kept, or a primitive state variable's read or a function tag in a new `se` slot;
`RetainedContext.infer_state` gives the Source inference of such a name when Source resolves
it to one variable declaration, and `RetainedContext.infer_decls_none` the Source refusal when
it resolves to declarations without one variable type (a function, for the tag branch), as
well as of a member of such a name (`E.A` for an enum `E`).
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (STy Typed)
variable (C : Contract) [FreshNames]

/-- The intrinsic slot a raw name selects, split by what the raw lookup can say about it. -/
theorem name_selection_cases (x : String) (locals : ECtx) :
    (∃ R, locals.toNCtx.lookupTy (Var.ofName x) = some (.alias R) ∨
      locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R)) ∨
    (∃ p bits rows, locals.toNCtx.lookupTy (Var.ofName x) = some (.val p) ∧
      Semantics.lookupBy x locals = some (.val p bits rows)) ∨
    (∀ entry ∈ locals, Var.ofName entry.1 ≠ Var.ofName x) ∨
    (∃ y, y ≠ x ∧ Var.ofName y = Var.ofName x ∧ y ∈ locals.map Prod.fst) ∨
    (∃ τ, locals.toNCtx.lookupTy (Var.ofName x) = some τ ∧
      (τ = .old ∨ τ = .oldNet ∨ τ = .kint)) := by
  cases found : locals.toNCtx.lookupTy (Var.ofName x) with
  | none => exact .inr (.inr (.inl ((lookupTy_none_iff x locals).mp found)))
  | some τ =>
    cases τ with
    | alias R => exact .inl ⟨R, .inl rfl⟩
    | mem R => exact .inl ⟨R, .inr rfl⟩
    | old => exact .inr (.inr (.inr (.inr ⟨_, rfl, .inl rfl⟩)))
    | oldNet => exact .inr (.inr (.inr (.inr ⟨_, rfl, .inr (.inl rfl)⟩)))
    | kint => exact .inr (.inr (.inr (.inr ⟨_, rfl, .inr (.inr rfl)⟩)))
    | val p =>
      obtain ⟨pre, suffix, y, binding, split, _, type, ⟨_, agree⟩ | ⟨differs, same⟩⟩ :=
        lookupTy_spelling_outcome x locals _ found
      · cases binding <;> cases type
        exact .inr (.inl ⟨p, _, _, rfl, agree⟩)
      · exact .inr (.inr (.inr (.inl ⟨y, differs, same, by simp [split]⟩)))

/-- Every successful capture of a name in a retained context. A selected reference is kept:
no slot is allocated, the context is retained unchanged, and the raw spelling either has its
Source child or is absent from both local lists. A scalar selected under its own spelling
has its Source child and is either kept or captured in a fresh slot whose read is inferred.
The last three branches are the residual classes, for which only `Outcome` is claimed. -/
theorem capture_name_total (S : Source.Ctx) (locals : ECtx) (L : List (String × STy))
    (context : RetainedContext locals L) (x : String)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    memo1 = memo ∧ Outcome C (.name x) locals next out locals1 next1 ∧
    ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L ∧
      ((∃ binding τ, Semantics.lookupBy x locals = some binding ∧
        RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
        ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩) ∨
       (Semantics.lookupBy x locals = none ∧ Semantics.lookupBy x L = none))) ∨
     (∃ p bits rows σ, Semantics.lookupBy x locals = some (.val p bits rows) ∧
      Semantics.lookupBy x L = some σ ∧
      (∃ d, Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩) ∧
      ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L) ∨
       (locals1 = (y, .val p bits (scalarShape C locals (.name x))) :: locals ∧
        next1 = next + 1 ∧ Var.ofName y = .fresh "se" next ∧
        RetainedContext locals1 ((y, σ) :: L) ∧
        ∃ d, Typed.infer (S.at ((y, σ) :: L)) (.ident y) = some ⟨σ, d⟩))) ∨
     (∀ entry ∈ locals, Var.ofName entry.1 ≠ Var.ofName x) ∨
     (∃ z, z ≠ x ∧ Var.ofName z = Var.ofName x ∧ z ∈ locals.map Prod.fst) ∨
     (∃ τ, locals.toNCtx.lookupTy (Var.ofName x) = some τ ∧
       (τ = .old ∨ τ = .oldNet ∨ τ = .kint))) := by
  obtain ⟨same, outcome, _⟩ := captureExpr_success C (.name x) sc locals next memo out locals1
    next1 memo1 run
  refine ⟨same, outcome, ?_⟩
  rcases name_selection_cases x locals with ⟨R, found⟩ | ⟨p, bits, rows, selected, raw⟩ | rest
  · obtain ⟨output, kept, counter, _, retained, child⟩ :=
      capture_reference_selected_context C S locals L context x R found run
    exact .inl ⟨output, kept, counter, retained, child⟩
  · obtain ⟨σ, source, child, _, result⟩ :=
      capture_scalar_name_retained C S locals L context x p bits rows selected raw run
    refine .inr (.inl ⟨p, bits, rows, σ, raw, source, child, ?_⟩)
    rcases result with kept | ⟨_, _, bindings, counter, name, _, retained, read⟩
    · exact .inl kept
    · exact .inr ⟨bindings, counter, name, retained, read⟩
  · exact .inr (.inr rest)
omit [FreshNames] in
/-- Generic in the primitive type, so that no range bound is unfolded. -/
private theorem tag_bind_inv {Γ : NCtx} {p : PrimTy} {r : Except String (Option Nat)}
    {msg : String} {t : TExpr C Γ.ctx}
    (hs : (do
      let l ← r
      match l with
      | some k => do
        let w ← litAt C Γ p (k : Int)
        pure (TExpr.val p (.simple w))
      | none => throw msg) = Except.ok t) :
    ∃ (k : Nat) (h : p.inRange k = true), r = .ok (some k) ∧ t = .val p (.simple (.lit k h)) := by
  cases r with
  | error err => cases hs
  | ok l =>
    cases l with
    | none => cases hs
    | some k =>
      cases hl : litAt C Γ p (k : Int) with
      | error err =>
        simp only [bind, Except.bind, hl] at hs
        cases hs
      | ok w =>
        simp only [bind, Except.bind, hl, pure, Except.pure] at hs
        cases hs
        obtain ⟨h, rfl⟩ := litAt_ok C hl
        exact ⟨k, h, rfl, rfl⟩

/-- Synthesis of a name with no local binding: the root of a state variable, or the tag of a
function taken as a value. -/
theorem synth_unbound_name (Γ : NCtx) (x : String)
    (unbound : Γ.lookupTy (Var.ofName x) = none)
    {t : TExpr C Γ.ctx} (hs : synth C Γ (.name x) = .ok t) :
    (∃ T, ∃ hr : C.rootType x = some T, t = .path T (.loc (.root x hr))) ∨
    (C.rootType x = none ∧ ∃ (k : Nat) (h : PrimTy.uint.inRange k = true),
      fnTag C x = .ok (some k) ∧ t = .val .uint (.simple (.lit k h))) := by
  rw [synth] at hs
  split at hs
  all_goals try (rename_i found; rw [unbound] at found; cases found)
  split at hs
  · rename_i T hr
    cases hs
    exact .inl ⟨T, hr, rfl⟩
  · rename_i hr
    refine .inr ⟨hr, ?_⟩
    obtain ⟨k, h, tag, rfl⟩ := tag_bind_inv C hs
    exact ⟨k, h, tag, rfl⟩

/-- Every successful capture of a name with no local binding. It is kept (a state reference,
or an unguarded fresh spelling, which the producer passes through without synthesis), or it
reads a state variable of a primitive type into the slot `se{next}`, or it holds the tag of a
function taken as a value there; in both slot cases the name passed `checkFresh`. A state
reference is never captured. -/
theorem capture_unbound_name (locals : ECtx) (x : String)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    memo1 = memo ∧
    ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next) ∨
     (∃ p, ∃ hr : C.rootType x = some (.prim p),
        checkFresh C locals y = .ok () ∧
        out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next)
          (some (.read (.root x hr))))], .name y) ∧
        locals1 = (y, .val p (widthIn C locals (.name x)) (scalarShape C locals (.name x))) ::
          locals ∧ next1 = next + 1) ∨
     (C.rootType x = none ∧ ∃ (k : Nat) (h : PrimTy.uint.inRange k = true),
        fnTag C x = .ok (some k) ∧ checkFresh C locals y = .ok () ∧
        out = ([.of locals.toNCtx (.declLocal .uint (.fresh "se" next)
          (some (.simple (.lit k h))))], .name y) ∧
        locals1 = (y, .val .uint (widthIn C locals (.name x))
          (scalarShape C locals (.name x))) :: locals ∧ next1 = next + 1)) := by
  obtain ⟨same, outcome, _⟩ := captureExpr_success C (.name x) sc locals next memo out locals1
    next1 memo1 run
  refine ⟨same, ?_⟩
  cases outcome with
  | kept => exact .inl ⟨rfl, rfl, rfl⟩
  | scalar p v child fresh =>
    obtain ⟨t, synthesized, value⟩ := child
    rcases synth_unbound_name C locals.toNCtx x unbound synthesized with
      ⟨T, hr, rfl⟩ | ⟨none, k, h, tag, rfl⟩
    · cases T with
      | prim q =>
        cases value
        exact .inr (.inl ⟨p, hr, fresh, rfl, rfl, rfl⟩)
      | ref R => cases value
    · cases value
      exact .inr (.inr ⟨none, k, h, tag, fresh, rfl, rfl, rfl⟩)
  | storage R sp child fresh =>
    rw [capture_name_reference C x locals sc next memo (.inl ⟨R, sp, child⟩)] at run
    cases run
  | memory R mp child fresh =>
    rw [capture_name_reference C x locals sc next memo (.inr ⟨R, mp, child⟩)] at run
    cases run

omit [FreshNames] in
/-- A name absent from the Source locals has no local slot. -/
private theorem source_lookup_none (x : String) {L : List (String × STy)}
    (missing : Semantics.lookupBy x L = none) : (L.map Prod.fst).idxOf? x = none := by
  induction L with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨y, σ⟩
    by_cases same : x = y
    · subst y; simp only [Semantics.lookupBy, ↓reduceIte] at missing; cases missing
    · simp only [Semantics.lookupBy, if_neg same] at missing
      simp [List.idxOf?_cons, Ne.symm same, ih missing]

omit [FreshNames] in
/-- Source side of a name with no local binding: under a retained context, a name that the
Source environment resolves to one declaration with a variable type is inferred at that type
(the `state` rule). Relating that type to the model's `rootType` is not part of this. -/
theorem RetainedContext.infer_state (S : Source.Ctx) {locals : ECtx}
    {L : List (String × STy)} (context : RetainedContext locals L) (x : String)
    (unbound : Semantics.lookupBy x locals = none) {d : Source.Decl} {τ : STy}
    (declared : S.env.lookup S.scope x = [d]) (typed : d.varTy S.env = some τ) :
    ∃ D, Typed.infer (S.at L) (.ident x) = some ⟨τ, D⟩ := by
  have resolve : (S.at L).resolve x = some (.decls [d]) := by
    simp only [Source.Ctx.resolve, Source.Ctx.at, Source.Env.resolve,
      source_lookup_none x ((context.lookup_none_iff x).mp unbound), declared]
  exact ⟨_, inferN_state resolve typed⟩

omit [FreshNames] in
/-- Source refuses an identifier resolving to declarations without one variable type. -/
private theorem inferN_decls_none {Γ : Source.Ctx} {x : String} {ds : List Source.Decl}
    (n : Nat) (hr : Γ.resolve x = some (.decls ds))
    (refused : ∀ d, ds = [d] → d.varTy Γ.env = none) :
    Typed.inferN (n + 1) Γ (.ident x) = none := by
  show Option.orElse none _ = _
  simp only [Option.orElse]
  split
  all_goals try (rename_i h; rw [hr] at h; cases h)
  all_goals first
    | rfl
    | (split
       · rename_i hv; rw [refused _ rfl] at hv; cases hv
       · rfl)

omit [FreshNames] in
/-- Under a retained context, a name with no local binding resolves to its Source declarations. -/
private theorem RetainedContext.resolve_decls {locals : ECtx} {L : List (String × STy)}
    (context : RetainedContext locals L) (S : Source.Ctx) (x : String)
    (unbound : Semantics.lookupBy x locals = none) {ds : List Source.Decl}
    (declared : S.env.lookup S.scope x = ds) (nonempty : ds ≠ []) :
    (S.at L).resolve x = some (.decls ds) := by
  simp only [Source.Ctx.resolve, Source.Ctx.at, Source.Env.resolve,
    source_lookup_none x ((context.lookup_none_iff x).mp unbound), declared]

omit [FreshNames] in
/-- Source refusal of a name with no local binding: under a retained context, a name that the
Source environment resolves to declarations none of which is a single variable (a function, an
overload set, a modifier, an event) has no Source type, so the function-tag branch of
`capture_unbound_name` has no Source counterpart. -/
theorem RetainedContext.infer_decls_none (S : Source.Ctx) {locals : ECtx}
    {L : List (String × STy)} (context : RetainedContext locals L) (x : String)
    (unbound : Semantics.lookupBy x locals = none) {ds : List Source.Decl}
    (declared : S.env.lookup S.scope x = ds) (nonempty : ds ≠ [])
    (refused : ∀ d, ds = [d] → d.varTy S.env = none) :
    Typed.infer (S.at L) (.ident x) = none := by
  exact inferN_decls_none _ (context.resolve_decls S x unbound declared nonempty) refused

omit [FreshNames] in
/-- Source refuses a member of an identifier that resolves to declarations, outside the
builtin (magic) members: the child has no Source type. -/
private theorem inferN_member_decls_none {Γ : Source.Ctx} {g m : String} {ds : List Source.Decl}
    (n : Nat) (hr : Γ.resolve g = some (.decls ds))
    (child : Typed.inferN n Γ (.ident g) = none) :
    Typed.inferN (n + 1) Γ (.member (.ident g) m) = none := by
  show Option.orElse none _ = _
  simp only [Option.orElse, Source.tryMagic, child]
  split
  · rename_i h; split at h
    · rename_i h2; rw [hr] at h2; cases h2
    · cases h
  · rfl

omit [FreshNames] in
/-- Source refusal of a member of such a name: an enum member `E.A`, with `E` an enum
declaration and no local `E`, has no Source type (the enum declaration has no variable type). -/
theorem RetainedContext.infer_member_decls_none (S : Source.Ctx) {locals : ECtx}
    {L : List (String × STy)} (context : RetainedContext locals L) (x m : String)
    (unbound : Semantics.lookupBy x locals = none) {ds : List Source.Decl}
    (declared : S.env.lookup S.scope x = ds) (nonempty : ds ≠ [])
    (refused : ∀ d, ds = [d] → d.varTy S.env = none) :
    Typed.infer (S.at L) (.member (.ident x) m) = none := by
  have resolve := context.resolve_decls S x unbound declared nonempty
  show Typed.inferN (_ + 1) _ _ = none
  apply inferN_member_decls_none _ resolve
  cases (Source.Syn.member (.ident x) m).nodes.length with
  | zero => rfl
  | succ k => exact inferN_decls_none k resolve refused

omit [FreshNames] in
/-- A function declaration has no variable type. -/
theorem function_varTy_none (E : Source.Env) {d : Source.Decl} (kind : d.kind = .function) :
    d.varTy E = none := by
  unfold Source.Decl.varTy
  split <;> simp_all

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
