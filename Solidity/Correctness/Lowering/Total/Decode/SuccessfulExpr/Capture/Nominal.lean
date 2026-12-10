import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Metadata

/-! Nominal named-head capture preserves successful metadata mismatches and derives Source inference. -/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

/-- Address raw elaboration keeps the enum-shadowing branch visible. -/
theorem elab_address_classification (C : Contract) :
    elabTyW C (.named "address") = .ok (.uint,
      if (Semantics.lookupBy "address" C.enums).isSome then enumRows else addressRows) := by
  change (if (Semantics.lookupBy "address" C.enums).isSome then
    Except.ok (Ty.uint, enumRows) else Except.ok (Ty.uint, addressRows)) = _
  split <;> rfl

private theorem contract_implicit_self (S : Source.Ctx) (d : Source.DeclName) :
    STy.implicit S.isBase S.mapFree (.contract d) (.contract d) = true := by
  change S.env.isBase d d = true
  simp only [Source.Env.isBase, beq_self_eq_true, Bool.true_or]

/-- Nominal self-initialization resolves the supplied path in the actual Source context. -/
theorem infer_contract_decl (S : Source.Ctx) (L : List (String × STy)) (x : String)
    (path : Source.IdPath) (decl : Source.Decl)
    (lookup : S.env.lookupPath S.scope path = [decl])
    (kind : decl.kind = .contract ∨ decl.kind = .interface)
    {a : Syn .expr} {d : Typed (S.at L) a (.contract ⟨decl.scope, decl.name⟩)}
    (he : Typed.infer (S.at L) a = some ⟨.contract ⟨decl.scope, decl.name⟩, d⟩) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.userType path) none x) (.some a)) =
        some ⟨(x, .contract ⟨decl.scope, decl.name⟩) :: L, sd⟩ := by
  have ht : (Syn.userType path).ty S.env S.scope .memory =
      some (.contract ⟨decl.scope, decl.name⟩) := by
    rcases kind with kind | kind <;>
      simp [Source.Syn.ty, Source.Syn.tys, Source.Env.userTy, lookup, kind]
  have hi : (STy.contract ⟨decl.scope, decl.name⟩).implicit S.isBase S.mapFree
      (.contract ⟨decl.scope, decl.name⟩) = true :=
    contract_implicit_self S ⟨decl.scope, decl.name⟩
  exact ⟨_, infer_declInit S L x (k := .body) (t := .userType path) (l := none) (e := a) ht rfl he hi⟩

/-- Decide compatibility of this particular nominal interpretation; a negative
result is not a claim that every possible retained interpretation is impossible. -/
theorem contract_head_candidate (C : Contract) (S : Source.Ctx)
    (path : Source.IdPath) (decl : Source.Decl)
    (lookup : S.env.lookupPath S.scope path = [decl])
    (kind : decl.kind = .contract ∨ decl.kind = .interface)
    (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) :
    (p = .uint ∧ Semantics.lookupBy "address" C.enums = none ∧
      RetainedRows .uint addressRows (("", bits) :: rows) ∧
      ErasedSpelling C S (.named "address") (.userType path) ∧
      RetainedBinding (.val p bits rows) (.contract ⟨decl.scope, decl.name⟩)) ∨
    (p ≠ .uint ∨ Semantics.lookupBy "address" C.enums ≠ none ∨
      ¬ RetainedRows .uint addressRows (("", bits) :: rows)) := by
  by_cases hp : p = .uint
  · by_cases he : Semantics.lookupBy "address" C.enums = none
    · by_cases hr : RetainedRows .uint addressRows (("", bits) :: rows)
      · subst p
        have raw : elabTyW C (.named "address") = .ok (.uint, addressRows) := by
          simpa only [he, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            using elab_address_classification C
        have witness : ErasedWitness C S .memory (.named "address") .uint addressRows
            (.userType path) (.contract ⟨decl.scope, decl.name⟩) :=
          .contract path decl lookup kind raw
        exact Or.inl ⟨rfl, he, hr, witness.spelling C, .scalar C S witness hr⟩
      · exact Or.inr (Or.inr (Or.inr hr))
    · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inl hp)

/-- Actual scalar head production is independent of the compatibility of a supplied
nominal interpretation. Derive Source children and the compatible retained binding. -/
theorem capture_contract_head (C : Contract) [FreshNames]
    (S : Source.Ctx) (L : List (String × STy)) (T : Tables)
    (registry : CallSpellExt.Registry) (path : Source.IdPath) (decl : Source.Decl)
    (lookup : S.env.lookupPath S.scope path = [decl])
    (kind : decl.kind = .contract ∨ decl.kind = .interface)
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx)
    {sc next memo out locals' next' memo'}
    (run : captureExpr C (.name x) sc (((x, .val p bits rows) :: locals), next) memo =
      .ok ((out, (locals', next')), memo')) :
    let τ := STy.contract ⟨decl.scope, decl.name⟩
    let y := toString (Var.fresh "se" next)
    memo' = memo ∧
    Outcome C (.name x) ((x, .val p bits rows) :: locals) next out locals' next' ∧
    ContextOutcome C (.name x) ((x, .val p bits rows) :: locals) next out locals' next' ∧
    CallSpellExt.ExprX T registry (.name x) (.ident x) ∧
    (∃ d, Typed.infer (S.at ((x, τ) :: L)) (.ident x) = some ⟨τ, d⟩) ∧
    ((out = ([], .name x) ∧ locals' = (x, .val p bits rows) :: locals ∧ next' = next) ∨
      (out.2 = .name y ∧
        locals' = (y, .val p bits
          (scalarShape C ((x, .val p bits rows) :: locals) (.name x))) ::
            (x, .val p bits rows) :: locals ∧ next' = next + 1 ∧
        Var.ofName y = .fresh "se" next ∧
        (p = .uint → Semantics.lookupBy "address" C.enums = none →
          RetainedRows .uint addressRows (("", bits) :: rows) → RetainedContext locals L →
          ErasedSpelling C S (.named "address") (.userType path) ∧
          RetainedContext locals' ((y, τ) :: (x, τ) :: L)) ∧
        (∃ sd, Source.StmtD.inferSimple S (k := .body) ((x, τ) :: L)
          (.declVar (.varDecl (.userType path) none y) (.some (.ident x))) =
            some ⟨(y, τ) :: (x, τ) :: L, sd⟩) ∧
        ∃ d, Typed.infer (S.at ((y, τ) :: (x, τ) :: L)) (.ident y) = some ⟨τ, d⟩)) := by
  obtain ⟨same, outcome, context⟩ := captureExpr_success C (.name x) sc
    ((x, .val p bits rows) :: locals) next memo out locals' next' memo' run
  obtain ⟨d, child⟩ := infer_capture S L x (.contract ⟨decl.scope, decl.name⟩)
    (Syn.ident x).nodes.length
  refine ⟨same, outcome, context, .name x, ⟨d, child⟩, ?_⟩
  rcases outcome.scalar_head C x p bits rows locals with kept |
    ⟨output, bindings, counter⟩
  · exact Or.inl kept
  · subst locals'
    refine Or.inr ⟨output, rfl, counter, fresh_roundTrip "se" (by simp) next, ?_,
      infer_contract_decl S _ _ path decl lookup kind child,
      infer_capture S _ _ _ (Syn.ident _).nodes.length⟩
    intro primitive unshadowed aligned prior
    subst p
    have raw : elabTyW C (.named "address") = .ok (.uint, addressRows) := by
      simpa only [unshadowed, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        using elab_address_classification C
    have witness : ErasedWitness C S .memory (.named "address") .uint addressRows
        (.userType path) (.contract ⟨decl.scope, decl.name⟩) :=
      .contract path decl lookup kind raw
    have binding : RetainedBinding (.val .uint bits rows)
        (.contract ⟨decl.scope, decl.name⟩) := .scalar C S witness aligned
    exact ⟨witness.spelling C,
      .cons _ (retainedBinding_scalar_head C x .uint bits rows locals binding)
        (.cons x binding prior)⟩


private theorem address_retained_width (bits : Nat) (rows : List (String × Nat))
    (h : RetainedRows .uint addressRows (("", bits) :: rows)) : bits = 256 := by
  have hw := congrArg Prod.fst (h "" (by simp [metadataPositions]))
  simpa [rowObservation, addressRows, Semantics.lookupBy] using hw.symm

theorem capture_contract_head_context (C : Contract) [FreshNames]
    (S : Source.Ctx) (L : List (String × STy))
    (path : Source.IdPath) (decl : Source.Decl)
    (lookup : S.env.lookupPath S.scope path = [decl])
    (kind : decl.kind = .contract ∨ decl.kind = .interface)
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (((x, .val p bits rows) :: locals), next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let τ := STy.contract ⟨decl.scope, decl.name⟩
    let y := toString (Var.fresh "se" next)
    Outcome C (.name x) ((x, .val p bits rows) :: locals) next out locals1 next1 ∧
    ((p = .uint ∧ bits = 256 ∧
      ErasedSpelling C S (.named "address") (.userType path) ∧
      RetainedBinding (.val p bits rows) τ ∧
      ((out = ([], .name x) ∧ next1 = next ∧
          (RetainedContext locals L → RetainedContext locals1 ((x, τ) :: L))) ∨
        (out.2 = .name y ∧ next1 = next + 1 ∧
          (RetainedContext locals L → RetainedContext locals1 ((y, τ) :: (x, τ) :: L))))) ∨
      (p ≠ .uint ∨ Semantics.lookupBy "address" C.enums ≠ none ∨
        ¬ RetainedRows .uint addressRows (("", bits) :: rows))) := by
  obtain ⟨_, outcome, _⟩ := captureExpr_success C (.name x) sc
    ((x, .val p bits rows) :: locals) next memo out locals1 next1 memo1 run
  refine ⟨outcome, ?_⟩
  rcases contract_head_candidate C S path decl lookup kind p bits rows with
    ⟨primitive, unshadowed, aligned, spelling, binding⟩ | incompatible
  · refine Or.inl ⟨primitive, address_retained_width bits rows aligned, spelling, binding, ?_⟩
    rcases outcome.scalar_head C x p bits rows locals with
      ⟨output, bindings, counter⟩ | ⟨output, bindings, counter⟩
    · refine Or.inl ⟨output, counter, ?_⟩
      intro prior
      rw [bindings]
      exact .cons x binding prior
    · refine Or.inr ⟨output, counter, ?_⟩
      intro prior
      rw [bindings]
      exact .cons _ (retainedBinding_scalar_head C x p bits rows locals binding)
        (.cons x binding prior)
  · exact Or.inr incompatible


/-- Nominal self-initialization does not permit implicit erasure to an elementary target. -/
theorem contract_head_elementary_refused (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (dn : Source.DeclName) (k : ScalarKind) :
    Source.StmtD.inferSimple S (k := .body) ((x, .contract dn) :: L)
      (.declVar (.varDecl (.elem k.elem) none y) (.some (.ident x))) = none := by
  obtain ⟨d, child⟩ := infer_capture S L x (.contract dn) (Syn.ident x).nodes.length
  have location : Source.locOK k.ty none true = true := by
    cases k with
    | address payable => cases payable <;> rfl
    | _ => rfl
  have conversion : STy.implicit S.isBase S.mapFree (.contract dn) k.ty = false := by
    cases k with
    | address payable => cases payable <;> rfl
    | _ => rfl
  exact infer_declInit_conversion_refused S _ y (t := .elem k.elem) (l := none)
    (e := .ident x) rfl location child conversion

/-- An unresolved nominal target refuses the declaration independently of its initializer. -/
theorem nominal_target_missing (S : Source.Ctx) (L : List (String × STy))
    (x : String) (path : Source.IdPath) (a : Syn .expr)
    (lookup : S.env.lookupPath S.scope path = []) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.userType path) none x) (.some a)) = none := by
  have ht : (Syn.userType path).ty S.env S.scope .memory = none := by
    simp [Source.Syn.ty, Source.Syn.tys, Source.Env.userTy, lookup]
  simp only [Source.StmtD.inferSimple, Option.getD_none]
  split
  · rename_i τ found
    cases ht.symm.trans found
  · rfl

/-- Multiple actual lookup candidates refuse a nominal target without choosing one. -/
theorem nominal_target_ambiguous (S : Source.Ctx) (L : List (String × STy))
    (x : String) (path : Source.IdPath) (a : Syn .expr) (d1 d2 : Source.Decl)
    (ds : List Source.Decl) (lookup : S.env.lookupPath S.scope path = d1 :: d2 :: ds) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.userType path) none x) (.some a)) = none := by
  have ht : (Syn.userType path).ty S.env S.scope .memory = none := by
    simp [Source.Syn.ty, Source.Syn.tys, Source.Env.userTy, lookup]
  simp only [Source.StmtD.inferSimple, Option.getD_none]
  split
  · rename_i τ found
    cases ht.symm.trans found
  · rfl

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
