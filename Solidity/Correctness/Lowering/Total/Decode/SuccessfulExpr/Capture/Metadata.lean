import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base

/-! Actual scalar-head capture preserves retained metadata observations and derives
Source declaration and identifier inference, without assuming output rows or child inference. -/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

private theorem fnRow_root_prefix
    {rows : List (String × Nat)} {sig : String}
    (found : fnRow? rows "" = some sig) :
    ∃ tail : List Char, sig = String.mk ("function(".data ++ tail) := by
  unfold fnRow? at found
  obtain ⟨⟨key, width⟩, _, selected⟩ :=
    List.exists_of_findSome?_eq_some found
  rcases key with ⟨cs⟩
  change
    (if (String.mk cs).startsWith "#function(" then
      some ((String.mk cs).drop 1) else none) = some sig at selected
  split at selected
  · rename_i starts
    have dropped : (String.mk cs).drop 1 = sig := Option.some.inj selected
    rw [FunctionTypeParserLaws.startsWith_lit] at starts
    have pre : cs.take 10 = "#function(".data := of_decide_eq_true starts
    have expanded : cs = "#function(".data ++ cs.drop 10 := by
      simpa only [pre] using (List.take_append_drop 10 cs).symm
    refine ⟨cs.drop 10, ?_⟩
    rw [← dropped, FunctionTypeParserLaws.Str.drop_mk]
    apply congrArg String.mk
    calc
      cs.drop 1 = ("#function(".data ++ cs.drop 10).drop 1 :=
        congrArg (fun xs : List Char => xs.drop 1) expanded
      _ = "function(".data ++ cs.drop 10 := rfl
  · cases selected

private theorem fnRow_root_valid
    {rows : List (String × Nat)} {sig : String}
    (found : fnRow? rows "" = some sig) : fnTy? sig = true := by
  obtain ⟨tail, rfl⟩ := fnRow_root_prefix found
  rw [FunctionTypeParserLaws.fnTy?_mk]
  exact decide_eq_true (by rfl)

private theorem scalarShape_head (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx) :
    scalarShape C ((x, .val p bits rows) :: locals) (.name x) =
      (let fs := match fnRow? rows "" with
        | some sig => ("#" ++ sig, 0) :: rows
        | none => rows
       let bs := match Semantics.lookupBy "#bytes" rows with
        | some n => ("#bytes", n) :: fs
        | none => fs
       let ads := match Semantics.lookupBy "#address" rows with
        | some n => ("#address", n) :: bs
        | none => bs
       match Semantics.lookupBy "#enum" rows with
        | some n => ("#enum", n) :: ads
        | none => ads) := by
  simp only [scalarShape, widthPath?, localShape, rawFnTyOfExpr?_name,
    fnTyOfExpr_name, fnTyOf?, localFn?, bytesOf?_name, localBytes?, markOf?,
    localMark?, Semantics.lookupBy, ↓reduceIte, LocalTy.shape]
  cases hf : fnRow? rows "" <;>
    cases hb : Semantics.lookupBy "#bytes" rows <;>
    cases ha : Semantics.lookupBy "#address" rows <;>
    cases he : Semantics.lookupBy "#enum" rows <;>
    simp [hf, hb, ha, he, Id.run, pure, Bind.bind, LocalTy.shape]

/-- Head capture repeats first-match markers without changing selected observations.
Every original row remains present, including noncanonical and inconsistent metadata. -/
theorem scalar_head_observation (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx) :
    rowObservation (("", bits) :: scalarShape C ((x, .val p bits rows) :: locals) (.name x)) "" =
      rowObservation (("", bits) :: rows) "" := by
  have sw (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  have sb (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("#bytes", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  have sa (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("#address", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  have se (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("#enum", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  rw [scalarShape_head]
  cases hf : fnRow? rows "" with
  | none =>
    cases hb : Semantics.lookupBy "#bytes" rows <;>
      cases ha : Semantics.lookupBy "#address" rows <;>
      cases he : Semantics.lookupBy "#enum" rows <;>
      simp [rowObservation, hf, hb, ha, he, Semantics.lookupBy, sw, sb, sa, se]
  | some sig =>
    have fm : fnRow? (("#" ++ sig, 0) :: rows) "" = some sig := by
      simpa using FunctionTypeRoundTrip.fnRow?_marker "" (fnRow_root_valid hf) 0 rows
    obtain ⟨tail, rfl⟩ := fnRow_root_prefix hf
    cases hb : Semantics.lookupBy "#bytes" rows <;>
      cases ha : Semantics.lookupBy "#address" rows <;>
      cases he : Semantics.lookupBy "#enum" rows <;>
      simp [rowObservation, hf, hb, ha, he, Semantics.lookupBy, sw, sb, sa, se,
        String.ext_iff] <;> exact fm

/-- Derive the captured observations from the existing input observations. -/
theorem retainedRows_scalar_head (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows canonical : List (String × Nat)) (locals : ECtx)
    (h : RetainedRows (.prim p) canonical (("", bits) :: rows)) :
    RetainedRows (.prim p) canonical
      (("", bits) :: scalarShape C ((x, .val p bits rows) :: locals) (.name x)) := by
  intro key pos
  have eq : key = "" := by simpa [metadataPositions] using pos
  subst key
  exact (h "" (by simp [metadataPositions])).trans
    (scalar_head_observation C x p bits rows locals).symm

/-- Existing input interpretation transfers to the computed scalar metadata.
Witness environments are used only for the binding relation, not actual nominal inference. -/
theorem retainedBinding_scalar_head (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx)
    {τ : Source.STy} (h : RetainedBinding (.val p bits rows) τ) :
    RetainedBinding (.val p bits (scalarShape C ((x, .val p bits rows) :: locals) (.name x))) τ := by
  cases h with
  | existing old =>
    cases old with
    | scalar b =>
      cases b with
      | ofKind k ws hm =>
        exact .existing (.scalar (.ofKind k _
          (k.markers_of_child C (k.childMarkers_cons C x rows locals hm))))
    | enumeration d ws hm =>
      apply RetainedBinding.existing
      apply Binding.enumeration d
      have eq := congrArg (fun z => z.2.1[2]?)
        (scalar_head_observation C x .uint 256 rows locals)
      simpa [rowObservation, Semantics.lookupBy, hm] using eq
    | function S vis mutability params returns hp hr hm =>
      apply RetainedBinding.existing
      apply Binding.function S vis mutability params returns hp hr
      have skip (rs : List (String × Nat)) :
          fnRow? (("", 256) :: rs) "" = fnRow? rs "" :=
        FunctionTypeRoundTrip.fnRow?_skip "" 256 rs rfl
      have eq := congrArg (fun z => z.2.2)
        (scalar_head_observation C x .uint 256 rows locals)
      simpa only [rowObservation, skip, hm] using eq
  | scalar C' S' witness observations =>
    exact .scalar C' S' witness (retainedRows_scalar_head C x p bits rows _ locals observations)

/-- Actual head synthesis fixes primitive, width, fresh name and counter for all rows. -/
theorem Outcome.scalar_head (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx)
    {next out locals' next'}
    (h : Outcome C (.name x) ((x, .val p bits rows) :: locals) next out locals' next') :
    (out = ([], .name x) ∧ locals' = (x, .val p bits rows) :: locals ∧ next' = next) ∨
    (out.2 = .name (toString (Var.fresh "se" next)) ∧
      locals' = (toString (Var.fresh "se" next), .val p bits
        (scalarShape C ((x, .val p bits rows) :: locals) (.name x))) ::
          (x, .val p bits rows) :: locals ∧ next' = next + 1) := by
  have head := synth_scalar_cons C x p bits rows locals
  cases h with
  | kept => exact Or.inl ⟨rfl, rfl, rfl⟩
  | scalar q v child fresh =>
    obtain ⟨t, hs, hv⟩ := child
    have ht := Except.ok.inj (head.symm.trans hs)
    subst t
    have hp := congrArg (fun z => z.map Sigma.fst) hv
    have same : p = q := by simpa [TExpr.toVal?] using hp
    subst q
    exact Or.inr ⟨rfl, by rw [width_scalar_cons], rfl⟩
  | storage R path child fresh =>
    have impossible := Except.ok.inj (head.symm.trans child)
    cases impossible
  | memory R path child fresh =>
    have impossible := Except.ok.inj (head.symm.trans child)
    cases impossible

/-- Actual scalar-head capture derives child and declaration inference for the aligned
elementary Source type. The producer domain includes every metadata list; an existing
input correspondence implies context extension, rather than restricting admission. -/
theorem capture_scalar_head_retained (C : Contract) [FreshNames]
    (k : ScalarKind) (S : Source.Ctx) (L : List (String × Source.STy))
    (T : Tables) (registry : CallSpellExt.Registry)
    (x : String) (rows : List (String × Nat)) (locals : ECtx)
    {sc next memo out locals' next' memo'}
    (run : captureExpr C (.name x) sc (((x, .val k.prim k.bits rows) :: locals), next) memo =
      .ok ((out, (locals', next')), memo')) :
    let y := toString (Var.fresh "se" next)
    memo' = memo ∧
    Outcome C (.name x) ((x, .val k.prim k.bits rows) :: locals) next out locals' next' ∧
    ContextOutcome C (.name x) ((x, .val k.prim k.bits rows) :: locals) next out locals' next' ∧
    CallSpellExt.ExprX T registry (.name x) (.ident x) ∧
    (∃ d, Source.Typed.infer (S.at ((x, k.ty) :: L)) (.ident x) = some ⟨k.ty, d⟩) ∧
    ((out = ([], .name x) ∧ locals' = (x, .val k.prim k.bits rows) :: locals ∧ next' = next) ∨
      (out.2 = .name y ∧
        locals' = (y, .val k.prim k.bits
          (scalarShape C ((x, .val k.prim k.bits rows) :: locals) (.name x))) ::
            (x, .val k.prim k.bits rows) :: locals ∧ next' = next + 1 ∧
        Var.ofName y = .fresh "se" next ∧
        (RetainedBinding (.val k.prim k.bits rows) k.ty → RetainedContext locals L →
          RetainedContext locals' ((y, k.ty) :: (x, k.ty) :: L)) ∧
        (∃ sd, Source.StmtD.inferSimple S (k := .body) ((x, k.ty) :: L)
          (.declVar (.varDecl (.elem k.elem) none y) (.some (.ident x))) =
            some ⟨(y, k.ty) :: (x, k.ty) :: L, sd⟩) ∧
        ∃ d, Source.Typed.infer (S.at ((y, k.ty) :: (x, k.ty) :: L)) (.ident y) =
          some ⟨k.ty, d⟩)) := by
  obtain ⟨same, outcome, context⟩ := captureExpr_success C (.name x) sc
    ((x, .val k.prim k.bits rows) :: locals) next memo out locals' next' memo' run
  obtain ⟨d, child⟩ := infer_capture S L x k.ty (Source.Syn.ident x).nodes.length
  refine ⟨same, outcome, context, .name x, ⟨d, child⟩, ?_⟩
  rcases outcome.scalar_head C x k.prim k.bits rows locals with kept |
    ⟨output, bindings, counter⟩
  · exact Or.inl kept
  · subst locals'
    have conversion : k.ty.implicit S.isBase S.mapFree k.ty = true := by
      cases k with
      | integer i => change i.implicit i = true; simp [Source.IntTy.implicit]
      | address payable => cases payable <;> rfl
      | bytes n valid => change decide (n ≤ n) = true; simp
      | boolean => rfl
    refine Or.inr ⟨output, rfl, counter, fresh_roundTrip "se" (by simp) next, ?_,
      k.infer_decl_conversion S ((x, k.ty) :: L) _ child conversion,
      infer_capture S ((x, k.ty) :: L) _ k.ty (Source.Syn.ident _).nodes.length⟩
    intro binding prior
    exact .cons _ (retainedBinding_scalar_head C x k.prim k.bits rows locals binding)
      (.cons x binding prior)

/-- Identical conditional branches rebuild selected scalar markers over an empty
base shape; unrelated retained rows are not copied from the named local. -/
theorem scalar_conditional_head_shape (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (locals : ECtx) (condition : RawExpr) :
    scalarShape C ((x, .val p bits rows) :: locals)
      (.ternary condition (.name x) (.name x)) =
      (let fs := match fnRow? rows "" with
        | some sig => [("#" ++ sig, 0)]
        | none => []
       let bs := match Semantics.lookupBy "#bytes" rows with
        | some n => ("#bytes", n) :: fs
        | none => fs
       let ads := match Semantics.lookupBy "#address" rows with
        | some n => ("#address", n) :: bs
        | none => bs
       match Semantics.lookupBy "#enum" rows with
        | some n => ("#enum", n) :: ads
        | none => ads) := by
  simp only [scalarShape, widthPath?, exprShape, placeShape, rawFnTyOfExpr?_ternary,
    fnTyOfExpr_ternary, rawFnTyOfExpr?_name, fnTyOfExpr_name, fnTyOf?, localFn?,
    bytesOf?_ternary, bytesOf?_name, localBytes?, markOf?, localMark?,
    Semantics.lookupBy, ↓reduceIte, LocalTy.shape]
  cases hf : fnRow? rows "" <;>
    cases hb : Semantics.lookupBy "#bytes" rows <;>
    cases ha : Semantics.lookupBy "#address" rows <;>
    cases he : Semantics.lookupBy "#enum" rows <;>
    simp [hf, hb, ha, he, Id.run, pure, Bind.bind, LocalTy.shape, guard, joinBytes]

/-- Actual conditional metadata preserves the selected kind/function queries,
while string/hash markers are absent. This is not equality of all row consumers. -/
theorem scalar_conditional_head_observation (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (locals : ECtx) (condition : RawExpr) :
    rowObservation (("", bits) :: scalarShape C ((x, .val p bits rows) :: locals)
      (.ternary condition (.name x) (.name x))) "" =
      (bits, [Semantics.lookupBy "#address" rows, Semantics.lookupBy "#bytes" rows,
        Semantics.lookupBy "#enum" rows, none, none], fnRow? rows "") := by
  have sw (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  have sb (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("#bytes", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  have sa (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("#address", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  have se (n : Nat) (rs : List (String × Nat)) :
      fnRow? (("#enum", n) :: rs) "" = fnRow? rs "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rs rfl
  rw [scalar_conditional_head_shape]
  cases hf : fnRow? rows "" with
  | none =>
    cases hb : Semantics.lookupBy "#bytes" rows <;>
      cases ha : Semantics.lookupBy "#address" rows <;>
      cases he : Semantics.lookupBy "#enum" rows <;>
      simp [rowObservation, hf, hb, ha, he, Semantics.lookupBy, sw, sb, sa, se, show fnRow? [] "" = none from rfl]
  | some sig =>
    have fm : fnRow? [("#" ++ sig, 0)] "" = some sig := by
      simpa using FunctionTypeRoundTrip.fnRow?_marker "" (fnRow_root_valid hf) 0 []
    obtain ⟨tail, rfl⟩ := fnRow_root_prefix hf
    cases hb : Semantics.lookupBy "#bytes" rows <;>
      cases ha : Semantics.lookupBy "#address" rows <;>
      cases he : Semantics.lookupBy "#enum" rows <;>
      simp [rowObservation, hf, hb, ha, he, Semantics.lookupBy, sw, sb, sa, se,
        String.ext_iff] <;> exact fm

/-- Canonical primitive atom rows have neither dynamic-string nor hash markers.
Arbitrary retained scalar bindings may still contain such extra rows. -/
theorem AtomModel.scalar_marker_absence {el : Source.Elem} {p : PrimTy}
    {rows : List (String × Nat)} (shape : AtomModel el (.prim p) rows) :
    Semantics.lookupBy "#string" rows = none ∧ Semantics.lookupBy "#hash" rows = none := by
  cases shape with
  | boolean => exact ⟨rfl, rfl⟩
  | integer signed bits valid =>
    by_cases h : bits = 256 <;> simp [h, Semantics.lookupBy]
  | address => exact ⟨rfl, rfl⟩
  | payable => exact ⟨rfl, rfl⟩
  | fixedBytes n valid =>
    by_cases h : n < 32 <;> simp [h, Semantics.lookupBy]

/-- The actual width query joins the two identical local widths. -/
theorem scalar_conditional_head_width (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (locals : ECtx) (condition : RawExpr) :
    widthIn C ((x, .val p bits rows) :: locals)
      (.ternary condition (.name x) (.name x)) = bits := by
  have hx : Semantics.lookupBy x ((x, LocalTy.val p bits rows) :: locals) =
      some (.val p bits rows) := by simp [Semantics.lookupBy]
  have hi : intTyOf C ((x, .val p bits rows) :: locals) (.name x) = some (p, bits) := by
    change (match Semantics.lookupBy x ((x, .val p bits rows) :: locals) with
      | some (.val p n _) => some (p, n)
      | some _ => some (.uint, 256)
      | none => match C.rootType x with
        | some (.prim p) => some (p, (Semantics.lookupBy x C.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [hx]
  change ((joinIT (intTyOf C ((x, .val p bits rows) :: locals) (.name x))
    (intTyOf C ((x, .val p bits rows) :: locals) (.name x))).map (·.2)).getD 256 = bits
  rw [hi]
  exact Nat.max_self bits

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
