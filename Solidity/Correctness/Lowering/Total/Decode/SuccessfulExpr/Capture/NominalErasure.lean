import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarRetained
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.PrimitiveLocation
import Solidity.Correctness.Lowering.Total.Decode.CaptureComponents.Function

/-! Nominal erasure through actual scalar capture at any context depth and in function-type
components: both Source declaration outcomes for a supplied target witness. A retained slot at a
contract or UDVT type has the erased primitive and width (`RetainedBinding.contract_exact`,
`RetainedBinding.udvt_exact`), so a name of such a type captures at any depth with no
incompatible case (`capture_contract_name`, `capture_udvt_name`). -/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed StmtD)

/-- Both actual outcomes of the capture declaration, split by the initializer conversion. -/
def DeclOutcome (S : Source.Ctx) (L : List (String × STy)) (stx : Syn .typeName)
    (y : String) (a : Syn .expr) (σ τ : STy) : Prop :=
  (σ.implicit S.isBase S.mapFree τ = false ∧ StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl stx none y) (.some a)) = none) ∨
  (σ.implicit S.isBase S.mapFree τ = true ∧ ∃ sd, StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl stx none y) (.some a)) = some ⟨(y, τ) :: L, sd⟩)

theorem DeclOutcome.accepted {S L stx y a σ τ} (h : DeclOutcome S L stx y a σ τ)
    (conversion : σ.implicit S.isBase S.mapFree τ = true) :
    ∃ sd, StmtD.inferSimple S (k := .body) L (.declVar (.varDecl stx none y) (.some a)) =
      some ⟨(y, τ) :: L, sd⟩ := by
  rcases h with ⟨refused, _⟩ | ⟨_, inferred⟩
  · cases conversion.symm.trans refused
  · exact inferred

theorem DeclOutcome.refused {S L stx y a σ τ} (h : DeclOutcome S L stx y a σ τ)
    (conversion : σ.implicit S.isBase S.mapFree τ = false) :
    StmtD.inferSimple S (k := .body) L (.declVar (.varDecl stx none y) (.some a)) = none := by
  rcases h with ⟨_, none⟩ | ⟨accepted, _⟩
  · exact none
  · cases conversion.symm.trans accepted

/-- A UDVT target accepts exactly its own identity, never the underlying type. -/
theorem udvt_target_iff (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) (σ : STy) (d : Source.DeclName) :
    σ.implicit B M (.udvt d) = true ↔ σ = .udvt d := by
  cases σ with
  | udvt d0 => exact beq_iff_eq.trans ⟨fun e => e ▸ rfl, fun e => STy.udvt.inj e⟩
  | _ => exact ⟨fun h => Bool.noConfusion (show false = true from h), fun h => nomatch h⟩

/-- A UDVT initializer converts implicitly or explicitly to exactly its own identity. -/
theorem udvt_source_iff (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) (d : Source.DeclName) (τ : STy) :
    ((STy.udvt d).implicit B M τ = true ↔ τ = .udvt d) ∧
    ((STy.udvt d).explicit B M τ = true ↔ τ = .udvt d) := by
  cases τ with
  | udvt d0 =>
    have same : (d == d0) = true ↔ STy.udvt d0 = .udvt d :=
      beq_iff_eq.trans ⟨fun e => e ▸ rfl, fun e => (STy.udvt.inj e).symm⟩
    exact ⟨same, (show ((d == d0) || false) = true ↔ _ by rw [Bool.or_false]; exact same)⟩
  | _ => exact ⟨⟨fun h => Bool.noConfusion (show false = true from h), fun h => nomatch h⟩,
      ⟨fun h => Bool.noConfusion (show (false || false) = true from h), fun h => nomatch h⟩⟩

/-- Source inference refuses an elementary conversion `el(x)` of a UDVT local at every
fuel and for every `el`; `wrap` and `unwrap` calls are not covered here. -/
theorem udvt_conversion_refusedN (S : Source.Ctx) (L : List (String × STy)) (x : String)
    (d : Source.DeclName) (el : Source.Elem) (h : el ≠ .addressPayable) (n : Nat) :
    Typed.inferN n (S.at ((x, .udvt d) :: L))
      (.call (.elemType el h) (.positional (.cons (.ident x) .nil))) = none := by
  cases n with
  | zero => simp only [Typed.inferN]
  | succ n =>
    rw [Typed.inferN]
    cases n with
    | zero =>
      simp only [Typed.inferN]
      rfl
    | succ n =>
      obtain ⟨dx, child⟩ := infer_capture S L x (.udvt d) n
      have no : (STy.udvt d).explicit (S.at ((x, .udvt d) :: L)).isBase (S.at ((x, .udvt d) :: L)).mapFree
          (el.ty (STy.udvt d).convLoc) = false :=
        Bool.eq_false_iff.2 fun yes => by
          have same := (udvt_source_iff _ _ d _).2.1 yes
          cases el with
          | fixed signed dims => cases dims <;> cases same
          | _ => cases same
      show ((Source.tryConst _ _).orElse fun _ => (Typed.inferN (n + 1) _ (.ident x) >>= _)) = none
      rw [child, show Source.tryConst (S.at ((x, .udvt d) :: L))
        (.call (.elemType el h) (.positional (.cons (.ident x) .nil))) = none from rfl]
      simp only [bind, Option.bind, Option.orElse, no, Bool.false_eq_true, ↓reduceDIte]

theorem udvt_conversion_refused (S : Source.Ctx) (L : List (String × STy)) (x : String)
    (d : Source.DeclName) (el : Source.Elem) (h : el ≠ .addressPayable) :
    Typed.infer (S.at ((x, .udvt d) :: L))
      (.call (.elemType el h) (.positional (.cons (.ident x) .nil))) = none :=
  udvt_conversion_refusedN S L x d el h _

/-- A contract or interface target accepts exactly contract values it is a base of. -/
theorem contract_target_iff (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) (σ : STy) (d : Source.DeclName) :
    σ.implicit B M (.contract d) = true ↔ ∃ d0, σ = .contract d0 ∧ B d0 d = true := by
  cases σ with
  | contract d1 => exact ⟨fun h => ⟨d1, rfl, h⟩, fun ⟨_, e, h⟩ => STy.contract.inj e ▸ h⟩
  | _ => exact ⟨fun h => Bool.noConfusion (show false = true from h), fun ⟨_, e, _⟩ => nomatch e⟩

/-- The exact UDVT declaration boundary: success is identity of the nominal declaration. -/
theorem DeclOutcome.udvt_iff {S L stx y a σ d} (h : DeclOutcome S L stx y a σ (.udvt d)) :
    (∃ sd, StmtD.inferSimple S (k := .body) L (.declVar (.varDecl stx none y) (.some a)) =
      some ⟨(y, .udvt d) :: L, sd⟩) ↔ σ = .udvt d := by
  rw [← udvt_target_iff S.isBase S.mapFree σ d]
  rcases h with ⟨refused, none⟩ | ⟨accepted, some⟩
  · simp [refused, none]
  · simp [accepted, some]

/-- Canonical scalar rows stay aligned beside the explicit width they already record. -/
theorem RetainedRows.scalar_self (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (width : (Semantics.lookupBy "" rows).getD 256 = bits) :
    RetainedRows (.prim p) rows (("", bits) :: rows) := by
  intro position found
  have root : position = "" := by simpa [metadataPositions] using found
  subst position
  have empty : "".startsWith "#function(" = false := by decide
  simp [rowObservation, Semantics.lookupBy, fnRow?, List.findSome?, width, empty]

variable (C : Contract) [FreshNames]

/-- Function components carry their own erasure witnesses, so a contract, interface or UDVT
parameter keeps its Source identity although its key is the erased spelling. -/
inductive ErasedComponents (S : Source.Ctx) :
    List String → Syn (.list .param) → List STy → Prop where
  | nil : ErasedComponents S [] .nil []
  | cons {r m ws t τ ss ps args} (l : Option Source.DataLoc) :
      ErasedWitness C S (l.getD .memory) r m ws t τ → ErasedComponents S ss ps args →
      ErasedComponents S (FunctionTypeRefs.Entry.key ⟨r, l⟩ :: ss)
        (.cons (.param t l none) ps) (τ :: args)

omit [FreshNames] in
theorem ErasedComponents.params {S ss ps args} (h : ErasedComponents C S ss ps args) :
    ErasedParams C S ss ps := by
  induction h with
  | nil => exact .nil
  | cons l w _ ih => exact .cons l (w.spelling C) ih

omit [FreshNames] in
/-- The Source component types are derived from the witnesses, in order. -/
theorem ErasedComponents.source {S ss ps args} (h : ErasedComponents C S ss ps args) :
    ps.tys S.env S.scope .memory = some args := by
  induction h with
  | nil => rfl
  | cons l w _ ih => simp [Source.Syn.tys, w.source C, ih]

omit [FreshNames] in
/-- The function witness is assembled from component witnesses; no Source type equation or
producer row is assumed. The erased signature alone does not determine `args` or `rets`. -/
theorem ErasedComponents.function {S ss ps args ts rs rets}
    (params : ErasedComponents C S ss ps args) (returns : ErasedComponents C S ts rs rets)
    (vis : Option Source.Visibility) (mutability : Option Source.Mutability)
    (plain : Semantics.lookupBy (fnTyStr ss ts (vis == some .external)) C.enums = none)
    (loc : Source.DataLoc) :
    ErasedWitness C S loc (.named (fnTyStr ss ts (vis == some .external))) .uint
      [("#" ++ fnTyStr ss ts (vis == some .external), 0)] (.fnType ps vis mutability rs)
      (.fn (vis == some .external) args rets mutability) :=
  .function vis mutability (params.params C) (returns.params C) (params.source C)
    (returns.source C) (by
      simpa only [plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
        CaptureComponents.Function.function_producer C ss ts (vis == some .external))

omit [FreshNames] in
/-- Every primitive-carried interpretation is a Source value type: no location is written. -/
theorem ErasedWitness.value_location {S loc raw p rows t τ}
    (h : ErasedWitness C S loc raw (.prim p) rows t τ) : Source.locOK τ none true = true := by
  cases h with
  | existing h =>
    cases h with
    | atom _ shape _ => cases shape <;> rfl
    | enumeration | function => rfl
  | contract | udvt | function => rfl

omit [FreshNames] in
/-- The declaration outcome is decided by the Source side of the witness alone. -/
theorem ErasedWitness.decl_outcome {S loc raw p rows stx τ}
    (h : ErasedWitness C S loc raw (.prim p) rows stx τ) (L : List (String × STy))
    (y : String) {a : Syn .expr} {σ : STy} {d : Typed (S.at L) a σ}
    (child : Typed.infer (S.at L) a = some ⟨σ, d⟩) : DeclOutcome S L stx y a σ τ := by
  have ht : stx.ty S.env S.scope ((none : Option Source.DataLoc).getD .memory) = some τ := by
    simp only [Source.Syn.ty, Option.getD_none, (h.primitive_location .memory).source C]
  cases conversion : σ.implicit S.isBase S.mapFree τ with
  | false => exact Or.inl ⟨conversion, infer_declInit_conversion_refused S L y ht
      (h.value_location C) child conversion⟩
  | true => exact Or.inr ⟨conversion, _, infer_declInit S L y ht (h.value_location C) child conversion⟩

/-- Actual scalar capture of any expression whose Source child is supplied locally: both
outcomes of declaring it at the supplied witness; the context extends only when accepted. -/
theorem capture_erased_scalar (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {raw q canonical stx τ σ bits} {d : Typed (S.at L) a σ} {locals : ECtx}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx q}
    (witness : ErasedWitness C S .memory raw (.prim q) canonical stx τ)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨q, v⟩)
    (hw : widthIn C locals e = bits) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧ Outcome C e locals next out locals1 next1 ∧
    ((out = ([], e) ∧ locals1 = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals1 = (toString x, .val q bits (scalarShape C locals e)) :: locals ∧
      DeclOutcome S L stx (toString x) a σ τ ∧
      (∃ d1, Typed.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) = some ⟨τ, d1⟩) ∧
      (σ.implicit S.isBase S.mapFree τ = true →
        RetainedRows (.prim q) canonical (("", bits) :: scalarShape C locals e) →
        RetainedContext locals L → RetainedContext locals1 ((toString x, τ) :: L))) := by
  obtain ⟨same, outcome, _⟩ := captureExpr_success C e sc locals next memo out locals1 next1
    memo1 run
  refine ⟨same, outcome, ?_⟩
  rcases outcome.scalar_shape C ht hv hw with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals1
    exact Or.inr ⟨x, output, spelling, rfl, witness.decl_outcome C L _ child.2,
      infer_capture S L _ τ (Syn.ident (toString x)).nodes.length,
      fun _ aligned prior => .cons _ (.scalar C S witness aligned) prior⟩

/-- Actual capture of a scalar name at any context depth. Its Source type is read from the
retained context; a nominal declaration succeeds exactly when that type converts. -/
theorem capture_erased_name (S : Source.Ctx) (locals : ECtx) (L : List (String × STy))
    (context : RetainedContext locals L) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p))
    (found : Semantics.lookupBy x locals = some (.val p bits rows))
    {raw q canonical stx τ} (witness : ErasedWitness C S .memory raw (.prim q) canonical stx τ)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    ∃ σ, Semantics.lookupBy x L = some σ ∧ RetainedBinding (.val p bits rows) σ ∧
      (∃ d, Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩) ∧ memo1 = memo ∧
      ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L) ∨
        (out.2 = .name y ∧
          locals1 = (y, .val p bits (scalarShape C locals (.name x))) :: locals ∧
          next1 = next + 1 ∧ Var.ofName y = .fresh "se" next ∧
          DeclOutcome S L stx y (.ident x) σ τ ∧
          (∃ d, Typed.infer (S.at ((y, τ) :: L)) (.ident y) = some ⟨τ, d⟩) ∧
          (σ.implicit S.isBase S.mapFree τ = true → p = q →
            RetainedRows (.prim q) canonical (("", bits) :: rows) →
            RetainedContext locals1 ((y, τ) :: L)))) := by
  obtain ⟨σ, lookup, ⟨d, child⟩, same, result⟩ := capture_scalar_name_retained C S locals L
    context x p bits rows selected found run
  obtain ⟨σ1, lookup1, binding⟩ := context.lookup x found
  cases Option.some.inj (lookup.symm.trans lookup1)
  refine ⟨σ, lookup, binding, ⟨d, child⟩, same, ?_⟩
  rcases result with kept | ⟨_, output, bindings, counter, name, _, _, _⟩
  · exact Or.inl kept
  · subst locals1
    refine Or.inr ⟨congrArg Prod.snd output, rfl, counter, name, witness.decl_outcome C L _ child,
      infer_capture S L _ τ (Syn.ident _).nodes.length, ?_⟩
    rintro _ rfl aligned
    refine .cons _ (.scalar C S witness ?_) context
    intro key position
    have root : key = "" := by simpa [metadataPositions] using position
    subst key
    exact (aligned "" (by simp [metadataPositions])).trans
      (scalar_lookup_observation C locals x p bits rows found).symm

omit [FreshNames] in
/-- A retained scalar slot read at a contract or interface type is a 256-bit `uint`, whatever
other rows it keeps: the address erasure. -/
theorem RetainedBinding.contract_exact {p : PrimTy} {bits : Nat} {rows : List (String × Nat)}
    {d : Source.DeclName} (binding : RetainedBinding (.val p bits rows) (.contract d)) :
    p = .uint ∧ bits = 256 := by
  generalize slotEq : LocalTy.val p bits rows = slot at binding
  generalize type : STy.contract d = τ at binding
  cases binding with
  | existing relation =>
    cases relation with
    | scalar scalar =>
      cases scalar with
      | ofKind j ws markers => rcases j with _ | _ | (_ | _) | _ <;> cases type
    | enumeration | function => cases type
    | storage | memory => cases slotEq
  | scalar C S witness retained =>
    cases slotEq
    cases witness with
    | existing structural =>
      cases structural with
      | atom spelling shape child => cases shape <;> cases type
      | _ => cases type
    | contract path decl lookup kind child =>
      refine ⟨rfl, ?_⟩
      have width := congrArg Prod.fst (retained "" (by simp [metadataPositions]))
      simpa [rowObservation, addressRows, Semantics.lookupBy] using width.symm
    | _ => cases type
  | _ => cases slotEq

omit [FreshNames] in
/-- A retained scalar slot read at a UDVT type has the primitive and width of the UDVT's
underlying elementary type's model, whatever other rows it keeps. -/
theorem RetainedBinding.udvt_exact {p : PrimTy} {bits : Nat} {rows : List (String × Nat)}
    {d : Source.DeclName} (binding : RetainedBinding (.val p bits rows) (.udvt d)) :
    ∃ el ws, AtomModel el (.prim p) ws ∧ (Semantics.lookupBy "" ws).getD 256 = bits := by
  generalize slotEq : LocalTy.val p bits rows = slot at binding
  generalize type : STy.udvt d = τ at binding
  cases binding with
  | existing relation =>
    cases relation with
    | scalar scalar =>
      cases scalar with
      | ofKind j ws markers => rcases j with _ | _ | (_ | _) | _ <;> cases type
    | enumeration | function => cases type
    | storage | memory => cases slotEq
  | scalar C S witness retained =>
    cases slotEq
    cases witness with
    | existing structural =>
      cases structural with
      | atom spelling shape child => cases shape <;> cases type
      | _ => cases type
    | udvt path name scope top lookup spelling shape child =>
      have width := congrArg Prod.fst (retained "" (by simp [metadataPositions]))
      exact ⟨_, _, shape, by simpa [rowObservation, Semantics.lookupBy] using width⟩
    | _ => cases type
  | _ => cases slotEq

/-- Capture of a name of contract or interface type at any context depth: the slot is a 256-bit
`uint` (address erasure) and Source infers the name at its nominal type; the run keeps the name, or
binds a fresh `se` slot of that nominal type with the retained context extended. -/
theorem capture_contract_name (S : Source.Ctx) (locals : ECtx) (L : List (String × STy))
    (context : RetainedContext locals L) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p))
    (found : Semantics.lookupBy x locals = some (.val p bits rows))
    (d : Source.DeclName) (named : Semantics.lookupBy x L = some (.contract d))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    p = .uint ∧ bits = 256 ∧ memo1 = memo ∧
      (∃ dd, Typed.infer (S.at L) (.ident x) = some ⟨.contract d, dd⟩) ∧
      ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L) ∨
        (out.2 = .name y ∧ locals1 = (y, .val p bits (scalarShape C locals (.name x))) :: locals ∧
          next1 = next + 1 ∧ RetainedContext locals1 ((y, .contract d) :: L))) := by
  obtain ⟨σ, lookup, child, same, result⟩ :=
    capture_scalar_name_retained C S locals L context x p bits rows selected found run
  cases Option.some.inj (lookup.symm.trans named)
  obtain ⟨σ1, lookup1, binding⟩ := context.lookup x found
  cases Option.some.inj (lookup1.symm.trans named)
  obtain ⟨primitive, width⟩ := binding.contract_exact
  refine ⟨primitive, width, same, child, ?_⟩
  rcases result with kept | ⟨_, output, bindings, counter, _, _, retained, _⟩
  · exact .inl kept
  · exact .inr ⟨congrArg Prod.snd output, bindings, counter, retained⟩

/-- The UDVT counterpart of `capture_contract_name`: the slot has the primitive and width of the
underlying type's model. -/
theorem capture_udvt_name (S : Source.Ctx) (locals : ECtx) (L : List (String × STy))
    (context : RetainedContext locals L) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p))
    (found : Semantics.lookupBy x locals = some (.val p bits rows))
    (d : Source.DeclName) (named : Semantics.lookupBy x L = some (.udvt d))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    (∃ el ws, AtomModel el (.prim p) ws ∧ (Semantics.lookupBy "" ws).getD 256 = bits) ∧
      memo1 = memo ∧ (∃ dd, Typed.infer (S.at L) (.ident x) = some ⟨.udvt d, dd⟩) ∧
      ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L) ∨
        (out.2 = .name y ∧ locals1 = (y, .val p bits (scalarShape C locals (.name x))) :: locals ∧
          next1 = next + 1 ∧ RetainedContext locals1 ((y, .udvt d) :: L))) := by
  obtain ⟨σ, lookup, child, same, result⟩ :=
    capture_scalar_name_retained C S locals L context x p bits rows selected found run
  cases Option.some.inj (lookup.symm.trans named)
  obtain ⟨σ1, lookup1, binding⟩ := context.lookup x found
  cases Option.some.inj (lookup1.symm.trans named)
  refine ⟨binding.udvt_exact, same, child, ?_⟩
  rcases result with kept | ⟨_, output, bindings, counter, _, _, retained, _⟩
  · exact .inl kept
  · exact .inr ⟨congrArg Prod.snd output, bindings, counter, retained⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
