import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FixedDeclaration
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.MemoryDeclaration
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndexDeclaration
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NominalErasure
/-!
A capture declares its slot at the initializer's own type. For every type an erasure witness
interprets, Source's location and initializer-conversion guards are decided here, so the
captured array children are accepted declarations and not a guarded disjunction.
The witness, the retained rows and the input context stay inputs of the composed theorems;
a declaration at another type or location is not treated (see the companion controls).
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

omit [FreshNames] in
/-- A fixed-point type converts to itself. -/
theorem fix_implicit_self (f : Source.FixTy) : f.implicitOK f = true := by
  have range : f.lo ≤ f.hi := by
    simp only [Source.FixTy.lo, Source.FixTy.hi]
    split <;> have := Nat.pow_pos (n := f.bits - 1) (show 0 < 2 by decide) <;> omega
  simp [Source.FixTy.implicitOK, Source.FixTy.solcImplicit, Source.FixTy.subsumes, range]

omit [FreshNames] in
private theorem array_self (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) (loc : Source.DataLoc) (τ : STy) (n : Option Nat)
    (ih : τ.withLoc loc = τ) :
    (STy.array loc τ n).withLoc loc = .array loc τ n ∧
      (STy.array loc τ n).implicit B M (.array loc τ n) = true := by
  refine ⟨by show STy.array loc (τ.withLoc loc) n = _; rw [ih], ?_⟩
  show ((τ.withLoc loc).same τ && n == n && loc.implicit loc &&
    (loc == loc || τ.noMapping M)) = true
  simp [ih, STy.same_refl, Source.DataLoc.implicit]

omit [FreshNames] in
private theorem mapping_self (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) (κ τ : STy) :
    (STy.mapping κ τ).implicit B M (.mapping κ τ) = true := by
  show (κ.same κ && τ.same τ) = true
  simp [STy.same_refl]

omit [FreshNames] in
private theorem fn_self (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) (e : Bool) (ps rs : List STy) (m : Option Source.Mutability) :
    (STy.fn e ps rs m).implicit B M (.fn e ps rs m) = true := by
  show (e == e && STy.sameList ps ps && STy.sameList rs rs && m == m) = true
  simp [STy.sameList_refl]

omit [FreshNames] in
/-- A witnessed type already lies at its location and converts implicitly to itself. -/
theorem TypeWitness.self_conversion {S loc raw model rows t τ}
    (h : TypeWitness C S loc raw model rows t τ) :
    τ.withLoc loc = τ ∧ τ.implicit S.isBase S.mapFree τ = true := by
  induction h with
  | @atom loc _ _ _ _ spelling _ _ =>
    cases spelling with
    | boolean | address | payable | uint | int => exact ⟨rfl, rfl⟩
    | bytes | string =>
      exact ⟨rfl, by show Source.DataLoc.implicit loc loc = true; simp [Source.DataLoc.implicit]⟩
    | integer signed bits valid =>
      refine ⟨rfl, ?_⟩
      show Source.IntTy.implicit ⟨signed, bits, valid⟩ ⟨signed, bits, valid⟩ = true
      simp [Source.IntTy.implicit]
    | fixedBytes n valid => exact ⟨rfl, by show decide (n ≤ n) = true; simp⟩
    | fixedDefault signed | fixed signed dims => exact ⟨rfl, fix_implicit_self _⟩
  | enumeration => exact ⟨rfl, beq_self_eq_true _⟩
  | @structureType loc _ decl =>
    refine ⟨rfl, ?_⟩
    show ((⟨decl.scope, decl.name⟩ : Source.DeclName) == ⟨decl.scope, decl.name⟩ &&
      loc.implicit loc && (loc == loc || S.mapFree ⟨decl.scope, decl.name⟩)) = true
    simp [Source.DataLoc.implicit]
  | function => exact ⟨rfl, fn_self _ _ _ _ _ _⟩
  | array _ ih | fixed _ _ _ ih => exact array_self _ _ _ _ _ ih.1
  | mapping | bytesMapping | stringMapping => exact ⟨rfl, mapping_self _ _ _ _⟩

omit [FreshNames] in
/-- Nominal erasure keeps both facts: a contract is its own base and a UDVT equals itself. -/
theorem ErasedWitness.self_conversion {S loc raw model rows t τ}
    (h : ErasedWitness C S loc raw model rows t τ) :
    τ.withLoc loc = τ ∧ τ.implicit S.isBase S.mapFree τ = true := by
  induction h with
  | existing h => exact h.self_conversion C
  | contract path decl =>
    refine ⟨rfl, ?_⟩
    show S.env.isBase ⟨decl.scope, decl.name⟩ ⟨decl.scope, decl.name⟩ = true
    simp [Source.Env.isBase]
  | udvt => exact ⟨rfl, beq_self_eq_true _⟩
  | function => exact ⟨rfl, fn_self _ _ _ _ _ _⟩
  | array _ ih | fixed _ _ _ ih => exact array_self _ _ _ _ _ ih.1
  | mapping | bytesMapping | stringMapping => exact ⟨rfl, mapping_self _ _ _ _⟩

omit [FreshNames] in
/-- Writing the witness location is admitted exactly for a Source reference type. A mapping
witness exists only at storage, and a UDVT over `bytes` is a value despite its array model. -/
theorem ErasedWitness.written_location {S loc raw model rows t τ}
    (h : ErasedWitness C S loc raw model rows t τ) :
    Source.locOK τ (some loc) true = τ.isRef := by
  cases h with
  | existing h =>
    cases h with
    | atom spelling _ _ => cases spelling <;> first | rfl | (cases loc <;> rfl)
    | enumeration | function | mapping | bytesMapping | stringMapping => rfl
    | structureType | array | fixed => cases loc <;> rfl
  | contract | udvt | function | mapping | bytesMapping | stringMapping => rfl
  | array | fixed => cases loc <;> rfl

omit [FreshNames] in
/-- A reference declared at the type and location of its own initializer is accepted:
neither Source guard is a premise. -/
theorem ErasedWitness.infer_reference_decl {S loc raw model rows t τ}
    (h : ErasedWitness C S loc raw model rows t τ) (ref : τ.isRef = true)
    (L : List (String × STy)) (x : String) {a : Syn .expr} {d : Typed (S.at L) a τ}
    (child : Typed.infer (S.at L) a = some ⟨τ, d⟩) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl t (some loc) x) (.some a)) = some ⟨(x, τ) :: L, sd⟩ :=
  h.infer_decl C L x (some loc) rfl child ((h.written_location C).trans ref)
    (h.self_conversion C).2

omit [FreshNames] in
/-- The same written location is refused for a witnessed value type, whatever its model. -/
theorem ErasedWitness.infer_value_location_refused {S loc raw model rows t τ}
    (h : ErasedWitness C S loc raw model rows t τ) (value : τ.isRef = false)
    (L : List (String × STy)) (x : String) (a : Syn .expr) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl t (some loc) x) (.some a)) = none :=
  infer_declInit_location_refused S L x a
    (by simp only [Source.Syn.ty, Option.getD_some, h.source C])
    ((h.written_location C).trans value)

omit [FreshNames] in
/-- A primitive-carried value declared at its own initializer's type is accepted. -/
theorem ErasedWitness.infer_scalar_decl {S loc raw p rows t τ}
    (h : ErasedWitness C S loc raw (.prim p) rows t τ)
    (L : List (String × STy)) (x : String) {a : Syn .expr} {d : Typed (S.at L) a τ}
    (child : Typed.infer (S.at L) a = some ⟨τ, d⟩) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl t none x) (.some a)) = some ⟨(x, τ) :: L, sd⟩ :=
  (h.primitive_location .memory).infer_decl C L x none rfl child (h.value_location C)
    (h.self_conversion C).2

/-- The capture slot extends the retained context, is read back at its Source type, and its
unchanged Source declaration is accepted. -/
def Accepted (S : Source.Ctx) (locals : ECtx) (L : List (String × STy)) (y : String)
    (stx : Syn .typeName) (l : Option Source.DataLoc) (a : Syn .expr) (τ : STy) : Prop :=
  RetainedContext locals ((y, τ) :: L) ∧
  (∃ d, Typed.infer (S.at ((y, τ) :: L)) (.ident y) = some ⟨τ, d⟩) ∧
  ∃ sd, Source.StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl stx l y) (.some a)) = some ⟨(y, τ) :: L, sd⟩

/-- The Source spelling of the captured child `x[0]`. -/
abbrev headZero (x : String) : Syn .expr :=
  .index (.ident x) (.some (.lit (.num (.dec 0 0 0))))

/-- Any successful storage capture whose Source child has the witnessed reference type:
`storage_retained_context_outcome` with both declaration guards discharged. The child
equations, the witness and the retained rows remain inputs for an arbitrary expression. -/
theorem storage_self_context_outcome (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {raw ref canonical stx τ} {d : Typed (S.at L) a τ}
    {path : SPath C locals.toNCtx.ctx (.ref ref)}
    (witness : ErasedWitness C S .storage raw (.ref ref) canonical stx τ)
    (reference : τ.isRef = true)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨τ, d⟩)
    (synthesis : synth C locals.toNCtx e = .ok (.path (.ref ref) path))
    (rows : RetainedRows (.ref ref) canonical (exprShape C locals e))
    (context : RetainedContext locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .alias ref (exprShape C locals e)) :: locals ∧
      Accepted S locals' L (toString x) stx (some .storage) a τ := by
  rcases storage_retained_context_outcome C S L witness child synthesis
    ((witness.written_location C).trans reference) (witness.self_conversion C).2 rows context
    outcome with kept | ⟨x, output, spelling, bindings, retained, declared, read⟩
  · exact .inl kept
  · exact .inr ⟨x, output, spelling, bindings, retained, read, declared⟩

/-- The memory and calldata counterpart of `storage_self_context_outcome`. -/
theorem memory_self_context_outcome (S : Source.Ctx) (L : List (String × STy))
    (loc : Source.DataLoc) (admitted : loc = .memory ∨ loc = .calldata)
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {raw ref canonical stx τ} {d : Typed (S.at L) a τ}
    {path : MPath C locals.toNCtx.ctx (.ref ref)}
    (witness : ErasedWitness C S loc raw (.ref ref) canonical stx τ)
    (reference : τ.isRef = true)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨τ, d⟩)
    (synthesis : synth C locals.toNCtx e = .ok (.mpath (.ref ref) path))
    (rows : RetainedRows (.ref ref) canonical (exprShape C locals e))
    (context : RetainedContext locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .mem ref (exprShape C locals e)) :: locals ∧
      Accepted S locals' L (toString x) stx (some loc) a τ := by
  rcases memory_retained_context_outcome C S L loc admitted witness child synthesis
    ((witness.written_location C).trans reference) (witness.self_conversion C).2 rows context
    outcome with kept | ⟨x, output, spelling, bindings, retained, declared, read⟩
  · exact .inl kept
  · exact .inr ⟨x, output, spelling, bindings, retained, read, declared⟩

/-- Actual storage capture of a nested dynamic array child: an accepted declaration. -/
theorem capture_nested_array_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) {raw model canonical t τ}
    (w : ErasedWitness C S .storage raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.array model))
      ((canonical.map fun (k,n) => ("[]" ++ k,n)).map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.array (.array model)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array .storage (.array .storage τ none) none) :: L)
      (toString (Var.fresh "sp" next)) (.array t .none) (some .storage) (headZero x)
      (.array .storage τ none) := by
  obtain ⟨d, child⟩ := infer_array_head_zero S L x .storage (.array .storage τ none)
  exact ⟨capture_nested_array_context C S L x w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "sp" next))).nodes.length,
    (ErasedWitness.array w).infer_reference_decl C rfl _ _ child⟩

/-- Actual memory or calldata capture of a nested dynamic array child. -/
theorem capture_mem_nested_array_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw model canonical t τ} (w : ErasedWitness C S loc raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.array model))
      ((canonical.map fun (k,n) => ("[]" ++ k,n)).map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.array (.array model)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array loc (.array loc τ none) none) :: L)
      (toString (Var.fresh "mv" next)) (.array t .none) (some loc) (headZero x)
      (.array loc τ none) := by
  obtain ⟨d, child⟩ := infer_array_head_zero S L x loc (.array loc τ none)
  exact ⟨capture_mem_nested_array_context C S L x loc hl w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "mv" next))).nodes.length,
    (ErasedWitness.array w).infer_reference_decl C rfl _ _ child⟩

/-- Actual storage capture of a fixed array's dynamic child; the run excludes length zero. -/
theorem capture_fixed_nested_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) (n : Nat) {raw model canonical t τ}
    (w : ErasedWitness C S .storage raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.array model) n)
      ((canonical.map fun (k,b) => ("[]" ++ k,b)).map fun (k,b) => ("[]" ++ k,b)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.fixed (.array model) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array .storage (.array .storage τ none) (some n)) :: L)
      (toString (Var.fresh "sp" next)) (.array t .none) (some .storage) (headZero x)
      (.array .storage τ none) := by
  have positive : 0 < n := by
    cases n with
    | zero =>
      rw [capture_alias_fixed_zero_refused C x (.array model) rows locals sc next memo] at run
      cases run
    | succ k => exact Nat.zero_lt_succ k
  obtain ⟨d, child⟩ := infer_fixed_head_zero S L x .storage (.array .storage τ none) n positive
  exact ⟨capture_fixed_nested_context C S L x n w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "sp" next))).nodes.length,
    (ErasedWitness.array w).infer_reference_decl C rfl _ _ child⟩

/-- Actual memory or calldata capture of a fixed array's dynamic child. -/
theorem capture_mem_fixed_nested_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) (n : Nat) (loc : Source.DataLoc)
    (hl : loc = .memory ∨ loc = .calldata) {raw model canonical t τ}
    (w : ErasedWitness C S loc raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.array model) n)
      ((canonical.map fun (k,b) => ("[]" ++ k,b)).map fun (k,b) => ("[]" ++ k,b)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.fixed (.array model) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array loc (.array loc τ none) (some n)) :: L)
      (toString (Var.fresh "mv" next)) (.array t .none) (some loc) (headZero x)
      (.array loc τ none) := by
  have positive : 0 < n := by
    cases n with
    | zero =>
      rw [capture_mem_fixed_zero_refused C x (.array model) rows locals sc next memo
        (capture_mem_fixed_mapFree C x (.array model) 0 rows locals run)] at run
      cases run
    | succ k => exact Nat.zero_lt_succ k
  obtain ⟨d, child⟩ := infer_fixed_head_zero S L x loc (.array loc τ none) n positive
  exact ⟨capture_mem_fixed_nested_context C S L x n loc hl w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "mv" next))).nodes.length,
    (ErasedWitness.array w).infer_reference_decl C rfl _ _ child⟩

/-- Actual scalar capture of a primitive array element at every input location, including
nominal elements: the location-free declaration at the element's own type is accepted. -/
theorem capture_scalar_array_accepted (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array loc τ none) :: L)
      (toString (Var.fresh "se" next)) t none (headZero x) τ := by
  obtain ⟨d, child⟩ := infer_array_head_zero S L x loc τ
  exact ⟨capture_scalar_array_context C S L memory x loc hl w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "se" next))).nodes.length,
    w.infer_scalar_decl C _ _ child⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
