import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Metadata
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSynthesis
/-! Arbitrary-depth raw scalar lookup determines actual capture metadata without parsed-name injectivity. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]

/-- The selected raw scalar binding supplies the actual capture width. -/
theorem scalar_lookup_width (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val p bits rows)) :
    widthIn C locals (.name x) = bits := by
  have selected : intTyOf C locals (.name x) = some (p, bits) := by
    change (match Semantics.lookupBy x locals with
      | some (.val q n _) => some (q, n)
      | some _ => some (.uint, 256)
      | none => match C.rootType x with
        | some (.prim q) => some (q, (Semantics.lookupBy x C.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [found]
  unfold widthIn
  rw [selected]
  rfl

/-- Raw lookup at any depth computes exactly the same shape as its selected scalar head. -/
theorem scalar_lookup_shape (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val p bits rows)) :
    scalarShape C locals (.name x) =
      scalarShape C ((x, .val p bits rows) :: locals) (.name x) := by
  simp only [scalarShape, widthPath?, localShape, rawFnTyOfExpr?_name,
    fnTyOfExpr_name, fnTyOf?, localFn?, bytesOf?_name, localBytes?, markOf?,
    localMark?, Semantics.lookupBy, ↓reduceIte, found, LocalTy.shape]

/-- Arbitrary retained rows keep their selected observations after actual name capture. -/
theorem scalar_lookup_observation (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val p bits rows)) :
    rowObservation (("", bits) :: scalarShape C locals (.name x)) "" =
      rowObservation (("", bits) :: rows) "" := by
  rw [scalar_lookup_shape C locals x p bits rows found]
  exact scalar_head_observation C x p bits rows locals

/-- The input raw scalar interpretation transports to its computed metadata at any depth.
No claim identifies this raw primitive with an intrinsically selected parsed-name alias. -/
theorem retainedBinding_scalar_lookup (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat)) {τ : Source.STy}
    (found : Semantics.lookupBy x locals = some (.val p bits rows))
    (input : RetainedBinding (.val p bits rows) τ) :
    RetainedBinding (.val p bits (scalarShape C locals (.name x))) τ := by
  rw [scalar_lookup_shape C locals x p bits rows found]
  exact retainedBinding_scalar_head C x p bits rows locals input

omit [FreshNames] in
/-- Mixed correspondence transports the first raw binding, including shadowing. -/
theorem Context.lookup {locals : ECtx} {L : List (String × Source.STy)}
    (context : Context locals L) (x : String) {binding : LocalTy}
    (found : Semantics.lookupBy x locals = some binding) :
    ∃ τ, Semantics.lookupBy x L = some τ ∧ Binding binding τ := by
  induction context with
  | nil => cases found
  | cons y relation prior ih =>
    by_cases same : x = y
    · subst y
      simp only [Semantics.lookupBy, ↓reduceIte] at found
      cases found
      exact ⟨_, by simp only [Semantics.lookupBy, ↓reduceIte], relation⟩
    · simp only [Semantics.lookupBy, if_neg same] at found ⊢
      exact ih found

omit [FreshNames] in
/-- Source child inference is derived from the first raw binding, not assumed. -/
theorem Context.infer_lookup (S : Source.Ctx) {locals : ECtx}
    {L : List (String × Source.STy)} (context : Context locals L)
    (x : String) {binding : LocalTy}
    (found : Semantics.lookupBy x locals = some binding) :
    ∃ τ, Binding binding τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Source.Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩ := by
  obtain ⟨τ, lookup, relation⟩ := context.lookup x found
  obtain ⟨i, index, typed⟩ := source_lookup_slot x lookup
  have resolve : (S.at L).resolve x = some (.loc i) :=
    (Source.Resolves.inLocals i index).resolve
  exact ⟨τ, relation, lookup, _, ArgumentInference.inferN_loc resolve typed⟩

/-- A raw scalar binding has no reference width path and retains its exact local rows. -/
theorem scalar_lookup_metadata (locals : ECtx) (x : String) (p : PrimTy)
    (bits : Nat) (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val p bits rows)) :
    widthPath? C locals (.name x) = none ∧ localShape locals x = rows := by
  simp [widthPath?, localShape, found, LocalTy.shape]

/-- Supported scalar markers transport from the selected head to arbitrary raw depth. -/
theorem ScalarKind.childMarkers_lookup (k : ScalarKind) (locals : ECtx)
    (x : String) (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val k.prim k.bits rows))
    (markers : k.markers rows) : k.childMarkers C locals (.name x) := by
  have head := k.childMarkers_cons C x rows locals markers
  cases k with
  | boolean | integer _ =>
    change scalarShape C locals (.name x) = []
    rw [scalar_lookup_shape C locals x _ _ rows found]
    exact head
  | address payable =>
    simpa only [ScalarKind.childMarkers, markOf?, localMark?, found,
      LocalTy.shape] using markers
  | bytes n valid =>
    simpa only [ScalarKind.childMarkers, bytesOf?_name, localBytes?, found,
      LocalTy.shape] using markers

/-- Exact compatibility for selecting the raw binding's intrinsic slot: the prefix
must miss the normalized name. No canonical spelling or global injectivity is required. -/
theorem scalar_prefix_child (pre suffix : ECtx) (x : String) (k : ScalarKind)
    (rows : List (String × Nat))
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) :
    Semantics.lookupBy x (pre ++ (x, .val k.prim k.bits rows) :: suffix) =
      some (.val k.prim k.bits rows) ∧
    ∃ v, synth C (pre ++ (x, .val k.prim k.bits rows) :: suffix).toNCtx
      (.name x) = .ok (.val k.prim v) := by
  refine ⟨?_, synth_name_selected_scalar C _ x k.prim ?_⟩
  · rw [lookupBy_skip_parsed_prefix x pre _ miss]
    simp only [Semantics.lookupBy, ↓reduceIte]
  · rw [lookupTy_skip_prefix x pre _ miss]
    simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy, ↓reduceIte, LocalTy.toLTy]

/-- The selected primitive, width, markers and Source child are independently derived.
Normalized lookup is a local compatibility obligation: raw lookup alone does not imply it.
This permits aliases with matching primitive types without claiming equality of slots or values. -/
theorem scalar_lookup_child (S : Source.Ctx) (locals : ECtx)
    (L : List (String × Source.STy)) (context : Context locals L)
    (x : String) (k : ScalarKind) (rows : List (String × Nat))
    (raw : Semantics.lookupBy x locals = some (.val k.prim k.bits rows))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val k.prim))
    (markers : k.markers rows) :
    (∃ v, synth C locals.toNCtx (.name x) = .ok (.val k.prim v)) ∧
    widthIn C locals (.name x) = k.bits ∧ k.childMarkers C locals (.name x) ∧
    ∃ σ, Binding (.val k.prim k.bits rows) σ ∧ Semantics.lookupBy x L = some σ ∧
      ∃ d, Source.Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩ :=
  ⟨synth_name_selected_scalar C locals x k.prim selected,
    scalar_lookup_width C locals x k.prim k.bits rows raw,
    k.childMarkers_lookup C locals x rows raw markers, context.infer_lookup S x raw⟩

/-- The head conversion postcondition at an arbitrary context position. Both successful
and refused initializer inference retain the actual capture and exact metadata. -/
def ScalarLookupConversion (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × Source.STy)) (x : String) (σ : Source.STy)
    (locals : ECtx) (next : Nat) (out : SProg C × RawExpr)
    (locals' : ECtx) (next' : Nat) (memo memo' : CallMemo) : Prop :=
  memo' = memo ∧
  Outcome C (.name x) locals next out locals' next' ∧
  ContextOutcome C (.name x) locals next out locals' next' ∧
  ((out = ([], .name x) ∧ locals' = locals ∧
    ∃ d, Source.Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩) ∨
  ∃ y : Var,
    out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
    locals' = (toString y, .val k.prim k.bits (scalarShape C locals (.name x))) :: locals ∧
    Context locals' ((toString y, k.ty) :: L) ∧
    ((σ.implicit S.isBase S.mapFree k.ty = true ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none (toString y)) (.some (.ident x))) =
          some ⟨(toString y, k.ty) :: L, sd⟩) ∨
     (σ.implicit S.isBase S.mapFree k.ty = false ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none (toString y)) (.some (.ident x))) = none)) ∧
    ∃ d, Source.Typed.infer (S.at ((toString y, k.ty) :: L)) (.ident (toString y)) =
      some ⟨k.ty, d⟩)

/-- Raw scalar lookup and normalized primitive alignment suffice for conversion typing.
Aliases may select different slots; no equality of runtime values is asserted. -/
theorem capture_scalar_raw_lookup_conversion (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × Source.STy)) (T : Tables) (R : CallSpellExt.Registry)
    (locals : ECtx) (x : String) (rows : List (String × Nat))
    (context : Context locals L)
    (raw : Semantics.lookupBy x locals = some (.val k.prim k.bits rows))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val k.prim))
    (markers : k.markers rows)
    (sc : ElabScope) (next : Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (locals' : ECtx) (next' : Nat) (memo' : CallMemo)
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    ∃ σ, Binding (.val k.prim k.bits rows) σ ∧ Semantics.lookupBy x L = some σ ∧
      ScalarLookupConversion C k S L x σ locals next out locals' next' memo memo' := by
  obtain ⟨⟨v, synthesis⟩, width, marks, σ, binding, lookup, d, child⟩ :=
    scalar_lookup_child C S locals L context x k rows raw selected markers
  refine ⟨σ, binding, lookup, ?_⟩
  obtain ⟨hm, outcome, shape⟩ := captureExpr_success C (.name x) sc locals next memo
    out locals' next' memo' run
  refine ⟨hm, outcome, shape, ?_⟩
  cases conversion : σ.implicit S.isBase S.mapFree k.ty with
  | true =>
    have result := scalar_conversion_context_outcome C k S L
      (T := T) (R := R) ⟨.name x, child⟩ conversion synthesis rfl width marks context outcome
    rcases result with ⟨kept, same⟩ | ⟨y, output, spelling, bindings, ctx, decl, ident⟩
    · exact Or.inl ⟨kept, same, d, child⟩
    · exact Or.inr ⟨y, output, spelling, bindings, ctx, Or.inl ⟨rfl, decl⟩, ident⟩
  | false =>
    rcases outcome.scalar_shape C synthesis rfl width with ⟨kept, same⟩ |
      ⟨y, output, spelling, bindings⟩
    · exact Or.inl ⟨kept, same, d, child⟩
    · subst locals'
      have location : Source.locOK k.ty none true = true := by
        cases k with
        | address payable => cases payable <;> rfl
        | _ => rfl
      exact Or.inr ⟨y, output, spelling, rfl,
        .cons _ (.scalar (.ofKind k _ (k.markers_of_child C marks))) context,
        Or.inr ⟨rfl, infer_declInit_conversion_refused S L (toString y)
          rfl location child conversion⟩,
        infer_capture S L (toString y) k.ty (Source.Syn.ident (toString y)).nodes.length⟩

/-- Extend the head theorem to the first matching binding after any compatible prefix.
The prefix obligation is about normalized names, not canonical raw spellings. The suffix
may contain shadowed duplicate names. Branch selection remains the parent's actual-run obligation. -/
theorem capture_scalar_lookup_conversion (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × Source.STy)) (T : Tables) (R : CallSpellExt.Registry)
    (x : String) (rows : List (String × Nat)) (pre suffix : ECtx)
    (context : Context (pre ++ (x, .val k.prim k.bits rows) :: suffix) L)
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x)
    (markers : k.markers rows)
    (sc : ElabScope) (next : Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (locals' : ECtx) (next' : Nat) (memo' : CallMemo)
    (run : captureExpr C (.name x) sc
      (pre ++ (x, .val k.prim k.bits rows) :: suffix, next) memo =
        .ok ((out, (locals', next')), memo')) :
    ∃ σ, Binding (.val k.prim k.bits rows) σ ∧ Semantics.lookupBy x L = some σ ∧
      ScalarLookupConversion C k S L x σ
        (pre ++ (x, .val k.prim k.bits rows) :: suffix) next out locals' next' memo memo' := by
  cases pre with
  | nil =>
    cases context with
    | cons _ binding context =>
      refine ⟨_, binding, by simp only [Semantics.lookupBy, ↓reduceIte], ?_⟩
      exact capture_scalar_head_conversion C k S _ T R x rows suffix _ binding context
        markers sc next memo out locals' next' memo' run
  | cons entry pre =>
    let locals : ECtx := (entry :: pre) ++ (x, .val k.prim k.bits rows) :: suffix
    have raw := (scalar_prefix_child C (entry :: pre) suffix x k rows miss).1
    have selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val k.prim) := by
      dsimp only [locals]
      rw [lookupTy_skip_prefix x (entry :: pre) _ miss]
      simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy, ↓reduceIte, LocalTy.toLTy]
    exact capture_scalar_raw_lookup_conversion C k S L T R locals x rows context raw
      selected markers sc next memo out locals' next' memo' run

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
