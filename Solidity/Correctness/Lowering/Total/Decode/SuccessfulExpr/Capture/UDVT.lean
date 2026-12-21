import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Nominal
import Solidity.Correctness.Lowering.Total.RawTypeAgreement.Leaf

/-! Scalar UDVT capture with actual Source inference, metadata classification and refusal boundaries. -/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

/-- actual UDVT lookup supplies the target, while the caller supplies the child. -/
theorem infer_udvt_decl (S : Source.Ctx) (L : List (String × STy)) (x : String)
    (path : Source.IdPath) (name : String) (scope : Option String) (top : Bool)
    (el : Source.Elem)
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    {a : Syn .expr} {d : Typed (S.at L) a (.udvt ⟨scope, name⟩)}
    (he : Typed.infer (S.at L) a = some ⟨.udvt ⟨scope, name⟩, d⟩) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.userType path) none x) (.some a)) =
        some ⟨(x, .udvt ⟨scope, name⟩) :: L, sd⟩ := by
  have ht : (Syn.userType path).ty S.env S.scope .memory = some (.udvt ⟨scope, name⟩) := by
    simp [Source.Syn.ty, Source.Syn.tys, Source.Env.userTy, lookup]
  have hi : (STy.udvt ⟨scope, name⟩).implicit S.isBase S.mapFree
      (.udvt ⟨scope, name⟩) = true := by
    change ((⟨scope, name⟩ : Source.DeclName) == ⟨scope, name⟩) = true
    exact beq_self_eq_true _
  exact ⟨_, infer_declInit S L x (k := .body) (t := .userType path)
    (l := none) (e := a) ht rfl he hi⟩

/-- distinct UDVT identities refuse even when their underlying types coincide. -/
theorem udvt_head_distinct_refused (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (input : Source.DeclName) (path : Source.IdPath)
    (name : String) (scope : Option String) (top : Bool) (el : Source.Elem)
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (different : (input == (⟨scope, name⟩ : Source.DeclName)) = false) :
    Source.StmtD.inferSimple S (k := .body) ((x, .udvt input) :: L)
      (.declVar (.varDecl (.userType path) none y) (.some (.ident x))) = none := by
  obtain ⟨d, child⟩ := infer_capture S L x (.udvt input) (Syn.ident x).nodes.length
  have ht : (Syn.userType path).ty S.env S.scope .memory = some (.udvt ⟨scope, name⟩) := by
    simp [Source.Syn.ty, Source.Syn.tys, Source.Env.userTy, lookup]
  exact infer_declInit_conversion_refused S _ y (t := .userType path) (l := none)
    (e := .ident x) ht rfl child different


/-- actual raw elaboration failure and mismatch remain explicit. -/
theorem udvt_head_candidate (C : Contract) (S : Source.Ctx)
    (path : Source.IdPath) (name : String) (scope : Option String) (top : Bool)
    (el : Source.Elem) (s : String) (q : PrimTy) (canonical : List (String × Nat))
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical)
    (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) :
    (elabTyW C (.named s) = .ok (.prim q, canonical) ∧ p = q ∧
      RetainedRows (.prim q) canonical (("", bits) :: rows) ∧
      ErasedSpelling C S (.named s) (.userType path) ∧
      RetainedBinding (.val p bits rows) (.udvt ⟨scope, name⟩)) ∨
    ((∃ err, elabTyW C (.named s) = .error err) ∨
      (∃ actual, elabTyW C (.named s) = .ok actual ∧ actual ≠ (.prim q, canonical)) ∨
      p ≠ q ∨ ¬ RetainedRows (.prim q) canonical (("", bits) :: rows)) := by
  cases raw : elabTyW C (.named s) with
  | error err => exact Or.inr (Or.inl ⟨err, rfl⟩)
  | ok actual =>
    by_cases result : actual = (.prim q, canonical)
    · subst actual
      by_cases primitive : p = q
      · subst p
        by_cases aligned : RetainedRows (.prim q) canonical (("", bits) :: rows)
        · have witness : ErasedWitness C S .memory (.named s) (.prim q) canonical
              (.userType path) (.udvt ⟨scope, name⟩) :=
            .udvt path name scope top lookup spelling shape raw
          exact Or.inl ⟨rfl, rfl, aligned, witness.spelling C, .scalar C S witness aligned⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr aligned)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl primitive)))
    · exact Or.inr (Or.inr (Or.inl ⟨actual, rfl, result⟩))

/-- no Source initializer or desired output binding premise. -/
theorem capture_udvt_head (C : Contract) [FreshNames]
    (S : Source.Ctx) (L : List (String × STy)) (T : Tables)
    (registry : CallSpellExt.Registry) (path : Source.IdPath) (name : String)
    (scope : Option String) (top : Bool) (el : Source.Elem)
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (((x, .val p bits rows) :: locals), next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let τ := STy.udvt ⟨scope, name⟩
    let y := toString (Var.fresh "se" next)
    memo1 = memo ∧
    Outcome C (.name x) ((x, .val p bits rows) :: locals) next out locals1 next1 ∧
    ContextOutcome C (.name x) ((x, .val p bits rows) :: locals) next out locals1 next1 ∧
    CallSpellExt.ExprX T registry (.name x) (.ident x) ∧
    (∃ d, Typed.infer (S.at ((x, τ) :: L)) (.ident x) = some ⟨τ, d⟩) ∧
    ((out = ([], .name x) ∧ locals1 = (x, .val p bits rows) :: locals ∧ next1 = next) ∨
      (out.2 = .name y ∧
        locals1 = (y, .val p bits (scalarShape C ((x, .val p bits rows) :: locals) (.name x))) ::
          (x, .val p bits rows) :: locals ∧ next1 = next + 1 ∧
        Var.ofName y = .fresh "se" next ∧
        (∃ sd, Source.StmtD.inferSimple S (k := .body) ((x, τ) :: L)
          (.declVar (.varDecl (.userType path) none y) (.some (.ident x))) =
            some ⟨(y, τ) :: (x, τ) :: L, sd⟩) ∧
        ∃ d, Typed.infer (S.at ((y, τ) :: (x, τ) :: L)) (.ident y) = some ⟨τ, d⟩)) := by
  obtain ⟨same, outcome, context⟩ := captureExpr_success C (.name x) sc
    ((x, .val p bits rows) :: locals) next memo out locals1 next1 memo1 run
  obtain ⟨d, child⟩ := infer_capture S L x (.udvt ⟨scope, name⟩) (Syn.ident x).nodes.length
  refine ⟨same, outcome, context, .name x, ⟨d, child⟩, ?_⟩
  rcases outcome.scalar_head C x p bits rows locals with kept | ⟨output, bindings, counter⟩
  · exact Or.inl kept
  · subst locals1
    exact Or.inr ⟨output, rfl, counter, fresh_roundTrip "se" (by simp) next,
      infer_udvt_decl S _ _ path name scope top el lookup child,
      infer_capture S _ _ _ (Syn.ident _).nodes.length⟩

/-- retained alignment exposes the exact root width. -/
theorem retained_scalar_width (p : PrimTy) (bits : Nat) (canonical rows : List (String × Nat))
    (h : RetainedRows (.prim p) canonical (("", bits) :: rows)) :
    bits = (Semantics.lookupBy "" canonical).getD 256 := by
  have hw := congrArg Prod.fst (h "" (by simp [metadataPositions]))
  simpa [rowObservation, Semantics.lookupBy] using hw.symm

/-- actual capture preserves candidate metadata or reports its failed test. -/
theorem capture_udvt_head_context (C : Contract) [FreshNames]
    (S : Source.Ctx) (L : List (String × STy))
    (path : Source.IdPath) (name : String) (scope : Option String) (top : Bool)
    (el : Source.Elem) (s : String) (q : PrimTy) (canonical : List (String × Nat))
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical)
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (((x, .val p bits rows) :: locals), next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let τ := STy.udvt ⟨scope, name⟩
    let y := toString (Var.fresh "se" next)
    Outcome C (.name x) ((x, .val p bits rows) :: locals) next out locals1 next1 ∧
    ((elabTyW C (.named s) = .ok (.prim q, canonical) ∧ p = q ∧
      bits = (Semantics.lookupBy "" canonical).getD 256 ∧
      RetainedRows (.prim q) canonical (("", bits) :: rows) ∧
      ErasedSpelling C S (.named s) (.userType path) ∧ RetainedBinding (.val p bits rows) τ ∧
      ((out = ([], .name x) ∧ next1 = next ∧
          (RetainedContext locals L → RetainedContext locals1 ((x, τ) :: L))) ∨
        (out.2 = .name y ∧ next1 = next + 1 ∧
          (RetainedContext locals L → RetainedContext locals1 ((y, τ) :: (x, τ) :: L))))) ∨
      ((∃ err, elabTyW C (.named s) = .error err) ∨
        (∃ actual, elabTyW C (.named s) = .ok actual ∧ actual ≠ (.prim q, canonical)) ∨
        p ≠ q ∨ ¬ RetainedRows (.prim q) canonical (("", bits) :: rows))) := by
  obtain ⟨_, outcome, _⟩ := captureExpr_success C (.name x) sc
    ((x, .val p bits rows) :: locals) next memo out locals1 next1 memo1 run
  refine ⟨outcome, ?_⟩
  rcases udvt_head_candidate C S path name scope top el s q canonical lookup spelling shape
      p bits rows with ⟨raw, primitive, aligned, spelling1, binding⟩ | incompatible
  · refine Or.inl ⟨raw, primitive, retained_scalar_width q bits canonical rows aligned,
      aligned, spelling1, binding, ?_⟩
    rcases outcome.scalar_head C x p bits rows locals with
      ⟨output, bindings, counter⟩ | ⟨output, bindings, counter⟩
    · refine Or.inl ⟨output, counter, ?_⟩
      intro prior
      rw [bindings]
      exact .cons x binding prior
    · refine Or.inr ⟨output, counter, ?_⟩
      intro prior
      rw [bindings]
      exact .cons _ (retainedBinding_scalar_head C x p bits rows locals binding) (.cons x binding prior)
  · exact Or.inr incompatible

private def value_rows_chars (l : List Char) : Option (PrimTy × List (String × Nat)) :=
  if decide (l.take "function(".length = "function(".data) then some (.uint, [("#" ++ String.mk l, 0)])
  else if String.mk l == "address" then some (.uint, addressRows)
  else match FunctionTypeRoundTrip.narrowL l, FunctionTypeRoundTrip.bytesL l with
    | some (p, n), _ => some (p, [("", n)])
    | none, some n => some (.uint, (if n < 32 then [("", 8 * n)] else []) ++ [("#bytes", n)])
    | none, none => none

private theorem value_rows_chars_eq (s : String) : valueRows? s = value_rows_chars s.data := by
  cases s with
  | mk l =>
    unfold valueRows? value_rows_chars
    rw [FunctionTypeParserLaws.Str.startsWith_mk,
      FunctionTypeRoundTrip.narrowTy?_mk, FunctionTypeRoundTrip.bytesTy?_mk]
    rfl

private theorem integer_rows_finite : [false, true].all (fun signed =>
    (List.range 256).all (fun bits => decide ((bits % 8 = 0 ∧ 8 ≤ bits) →
      dynBytesTy ((if signed then "int" else "uint") ++ toString bits) = false ∧
      value_rows_chars (((if signed then "int" else "uint") ++ toString bits).data) =
        some ((if signed then .int else .uint), [("", bits)])))) = true := by decide +kernel

private theorem integer_narrow_rows (signed : Bool) (bits : Nat) (bound : bits < 256)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits) :
      dynBytesTy ((if signed then "int" else "uint") ++ toString bits) = false ∧
      valueRows? ((if signed then "int" else "uint") ++ toString bits) =
        some ((if signed then .int else .uint), [("", bits)]) := by
  have h := List.all_eq_true.1 integer_rows_finite signed (by cases signed <;> simp)
  have h1 := of_decide_eq_true (List.all_eq_true.1 h bits (List.mem_range.2 bound))
  rw [value_rows_chars_eq]
  exact h1 valid

private theorem bytes_rows_finite : (List.range 33).all (fun n => decide (1 ≤ n →
    dynBytesTy ("bytes" ++ toString n) = false ∧
    value_rows_chars (("bytes" ++ toString n).data) =
      some (.uint, (if n < 32 then [("", 8 * n)] else []) ++ [("#bytes", n)]))) = true := by decide +kernel

private theorem fixed_bytes_rows (n : Nat) (bound : n < 33) (valid : 1 ≤ n) :
    dynBytesTy ("bytes" ++ toString n) = false ∧
    valueRows? ("bytes" ++ toString n) =
      some (.uint, (if n < 32 then [("", 8 * n)] else []) ++ [("#bytes", n)]) := by
  rw [value_rows_chars_eq]
  exact of_decide_eq_true (List.all_eq_true.1 bytes_rows_finite n (List.mem_range.2 bound)) valid

/-- exact integer rows for every admissible width and sign. -/
theorem integer_leaf_elab (C : Contract) (signed : Bool) (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (plain : Semantics.lookupBy ((if signed then "int" else "uint") ++ toString bits) C.enums = none) :
    elabTyW C (.named ((if signed then "int" else "uint") ++ toString bits)) =
      .ok (.prim (if signed then .int else .uint), if bits = 256 then [] else [("", bits)]) := by
  by_cases full : bits = 256
  · subst bits
    cases signed <;>
      exact RawTypeAgreement.elabTyW_word (by decide +kernel) plain (by rw [value_rows_chars_eq]; decide +kernel) rfl
  · obtain ⟨dyn, rows⟩ := integer_narrow_rows signed bits (by omega) ⟨valid.1, valid.2.1⟩
    simp [elabTyW, dyn, plain, rows, full, pure, Except.pure]

/-- exact width and bytes marker, including bytes32. -/
theorem fixed_bytes_leaf_elab (C : Contract) (n : Nat) (valid : 1 ≤ n ∧ n ≤ 32)
    (plain : Semantics.lookupBy ("bytes" ++ toString n) C.enums = none) :
    elabTyW C (.named ("bytes" ++ toString n)) =
      .ok (.uint, (if n < 32 then [("", 8 * n)] else []) ++ [("#bytes", n)]) := by
  obtain ⟨dyn, rows⟩ := fixed_bytes_rows n (by omega) valid.1
  simp [elabTyW, dyn, plain, rows, pure, Except.pure]

/-- discharge scalar underlying elaboration, including unsized aliases. -/
theorem scalar_atom_elab (C : Contract) {s el q canonical}
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical)
    (plain : Semantics.lookupBy s C.enums = none) :
    elabTyW C (.named s) = .ok (.prim q, canonical) := by
  cases spelling with
  | boolean =>
    cases shape
    exact RawTypeAgreement.elabTyW_word rfl plain (by rw [value_rows_chars_eq]; decide +kernel) rfl
  | address =>
    cases shape
    simpa [plain] using elab_address_classification C
  | payable =>
    cases shape
    simpa [plain] using elab_address_classification C
  | uint =>
    cases shape
    exact RawTypeAgreement.elabTyW_word rfl plain (by rw [value_rows_chars_eq]; decide +kernel) rfl
  | int =>
    cases shape
    exact RawTypeAgreement.elabTyW_word rfl plain (by rw [value_rows_chars_eq]; decide +kernel) rfl
  | integer signed bits valid =>
    cases shape
    exact integer_leaf_elab C signed bits valid plain
  | fixedBytes n valid =>
    cases shape
    exact fixed_bytes_leaf_elab C n valid plain
  | bytes => cases shape
  | string => cases shape
  | fixedDefault signed => cases shape
  | fixed signed dims => cases shape

/-- actual UDVT child refuses every elementary target/location. -/
theorem udvt_head_elem_refused (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (dn : Source.DeclName) (el : Source.Elem) (loc : Option Source.DataLoc) :
    Source.StmtD.inferSimple S (k := .body) ((x, .udvt dn) :: L)
      (.declVar (.varDecl (.elem el) loc y) (.some (.ident x))) = none := by
  obtain ⟨d, child⟩ := infer_capture S L x (.udvt dn) (Syn.ident x).nodes.length
  have conversion : STy.implicit S.isBase S.mapFree (.udvt dn) (el.ty (loc.getD .memory)) = false := by
    cases el with
    | fixed signed dims => cases dims <;> rfl
    | _ => rfl
  cases location : Source.locOK (el.ty (loc.getD .memory)) loc true with
  | false =>
    exact infer_declInit_location_refused S _ y (t := .elem el) (l := loc) (.ident x) rfl location
  | true =>
    exact infer_declInit_conversion_refused S _ y (t := .elem el) (l := loc)
      (e := .ident x) rfl location child conversion

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
