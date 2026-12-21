import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarRetained

/-! Elementary scalar declarations retain the actual initializer-conversion outcome.
An actual scalar name capture keeps the verdict of the unchanged Source declaration `T z = x`
at every declared elementary kind: the capture slot has the initializer's own Source type, so
`T z = se` converts exactly when `T z = x` does. Rational initializers are not treated here.
The target `Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

/-- Actual Source child inference yields either conversion refusal or the selected scalar declaration. -/
theorem ScalarKind.decl_conversion_outcome (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (x : String) {a : Syn .expr} {σ : STy}
    {d : Typed (S.at L) a σ} (child : Typed.infer (S.at L) a = some ⟨σ, d⟩) :
    (σ.implicit S.isBase S.mapFree k.ty = false ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none x) (.some a)) = none) ∨
    (σ.implicit S.isBase S.mapFree k.ty = true ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none x) (.some a)) =
          some ⟨(x, k.ty) :: L, sd⟩) := by
  cases conversion : σ.implicit S.isBase S.mapFree k.ty with
  | false =>
    have location : Source.locOK k.ty none true = true := by
      cases k with
      | address payable => cases payable <;> rfl
      | _ => rfl
    exact .inl ⟨rfl, infer_declInit_conversion_refused S L x rfl location child conversion⟩
  | true => exact .inr ⟨rfl, k.infer_decl_conversion S L x child conversion⟩

/-- The actual Source verdict on `T z = a`: refusal makes no context or identifier claim;
acceptance fixes the declared head and the identifier that reads it. -/
def ScalarDeclResult (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z : String) (a : Syn .expr) (accepted : Bool) : Prop :=
  (accepted = false ∧ Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some a)) = none) ∨
  (accepted = true ∧
    (∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some a)) = some ⟨(z, k.ty) :: L, sd⟩) ∧
    ∃ d, Typed.infer (S.at ((z, k.ty) :: L)) (.ident z) = some ⟨k.ty, d⟩)

/-- Actual child inference decides the declaration by the Source conversion check alone. -/
theorem ScalarKind.decl_result (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (z : String) {a : Syn .expr} {σ : STy}
    {d : Typed (S.at L) a σ} (child : Typed.infer (S.at L) a = some ⟨σ, d⟩) :
    ScalarDeclResult k S L z a (σ.implicit S.isBase S.mapFree k.ty) := by
  rcases k.decl_conversion_outcome S L z child with ⟨verdict, refused⟩ | ⟨verdict, accepted⟩
  · exact .inl ⟨verdict, refused⟩
  · exact .inr ⟨verdict, accepted, infer_capture S L z k.ty (Syn.ident z).nodes.length⟩

/-- An accepted and a refused verdict cannot describe the same actual declaration. -/
theorem ScalarDeclResult.verdict {k : ScalarKind} {S : Source.Ctx}
    {L : List (String × STy)} {z : String} {a : Syn .expr} {accepted : Bool}
    (result : ScalarDeclResult k S L z a accepted) :
    accepted = (Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some a))).isSome := by
  rcases result with ⟨verdict, refused⟩ | ⟨verdict, ⟨_, inferred⟩, _⟩
  · rw [verdict, refused]; rfl
  · rw [verdict, inferred]; rfl

/-- A true verdict yields the accepted declaration at exactly the declared head. -/
theorem ScalarDeclResult.accepted {k : ScalarKind} {S : Source.Ctx}
    {L : List (String × STy)} {z : String} {a : Syn .expr}
    (result : ScalarDeclResult k S L z a true) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some a)) = some ⟨(z, k.ty) :: L, sd⟩ := by
  rcases result with ⟨bad, _⟩ | ⟨_, inferred, _⟩
  · cases bad
  · exact inferred

/-- A false verdict yields the actual Source refusal. -/
theorem ScalarDeclResult.refused {k : ScalarKind} {S : Source.Ctx}
    {L : List (String × STy)} {z : String} {a : Syn .expr}
    (result : ScalarDeclResult k S L z a false) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some a)) = none := by
  rcases result with ⟨_, none⟩ | ⟨bad, _⟩
  · exact none
  · cases bad

variable (C : Contract) [FreshNames]

omit [FreshNames] in
private theorem erased_kind {S : Source.Ctx} {loc raw model canonical t τ}
    (witness : ErasedWitness C S loc raw model canonical t τ) (k : ScalarKind)
    (type : τ = k.ty) :
    model = .prim k.prim ∧ (Semantics.lookupBy "" canonical).getD 256 = k.bits := by
  cases witness with
  | existing structural =>
    cases structural with
    | atom spelling shape child =>
      cases shape <;> rcases k with _ | _ | (_ | _) | ⟨n, valid⟩ <;> cases type <;>
        refine ⟨rfl, ?_⟩ <;> (try split) <;>
        simp_all [ScalarKind.bits, Semantics.lookupBy, addressRows] <;> omega
    | _ => rcases k with _ | _ | (_ | _) | _ <;> cases type
  | _ => rcases k with _ | _ | (_ | _) | _ <;> cases type

omit [FreshNames] in
private theorem kind_ty_exact (j k : ScalarKind) (type : j.ty = k.ty) :
    j.prim = k.prim ∧ j.bits = k.bits := by
  rcases j with _ | ⟨⟨_, _, _⟩⟩ | (_ | _) | _ <;>
    rcases k with _ | ⟨⟨_, _, _⟩⟩ | (_ | _) | _ <;> cases type <;> exact ⟨rfl, rfl⟩

omit [FreshNames] in
/-- Exact width and signedness: a retained scalar slot read at an elementary Source type has
that kind's primitive and bit width, whatever other rows it keeps. -/
theorem RetainedBinding.kind_exact {p : PrimTy} {bits : Nat} {rows : List (String × Nat)}
    (k : ScalarKind) (binding : RetainedBinding (.val p bits rows) k.ty) :
    p = k.prim ∧ bits = k.bits := by
  generalize slotEq : LocalTy.val p bits rows = slot at binding
  generalize type : k.ty = τ at binding
  cases binding with
  | existing relation =>
    cases relation with
    | scalar scalar =>
      cases scalar with
      | ofKind j ws markers => cases slotEq; exact kind_ty_exact j k type.symm
    | enumeration | function => rcases k with _ | _ | (_ | _) | _ <;> cases type
    | storage | memory => cases slotEq
  | scalar C S witness retained =>
    cases slotEq
    obtain ⟨model, canonical⟩ := erased_kind C witness k type.symm
    cases model
    have width := congrArg Prod.fst (retained "" (by simp [metadataPositions]))
    refine ⟨rfl, ?_⟩
    simpa [rowObservation, Semantics.lookupBy, canonical] using width.symm
  | _ => cases slotEq

omit [FreshNames] in
/-- The integer instance: sign and bit width are those of the Source integer type. -/
theorem RetainedBinding.int_exact {p : PrimTy} {bits : Nat} {rows : List (String × Nat)}
    {i : Source.IntTy} (binding : RetainedBinding (.val p bits rows) (.int i)) :
    p = (if i.signed then .int else .uint) ∧ bits = i.bits :=
  RetainedBinding.kind_exact (.integer i) binding

/-- Postcondition of capturing the scalar initializer `x` of the unchanged `T z = x`.
The passthrough branch leaves the declaration as written. The fresh branch records the exact
statement, primitive, width, metadata rows, canonical name and counter; the slot's Source type
is the initializer's own `σ`, so `T z = se` carries the same conversion verdict. -/
def ScalarInitializerConversion (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (x z : String) (σ : STy)
    (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx) (next : Nat)
    (out : SProg C × RawExpr) (locals1 : ECtx) (next1 : Nat) : Prop :=
  let y := toString (Var.fresh "se" next)
  let verdict := σ.implicit S.isBase S.mapFree k.ty
  ScalarDeclResult k S L z (.ident x) verdict ∧
  ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L) ∨
    ∃ v : Val C locals.toNCtx.ctx p,
      out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))], .name y) ∧
      locals1 = (y, .val p bits (scalarShape C locals (.name x))) :: locals ∧
      next1 = next + 1 ∧ Var.ofName y = .fresh "se" next ∧
      checkFresh C locals y = .ok () ∧
      rowObservation (("", bits) :: scalarShape C locals (.name x)) "" =
        rowObservation (("", bits) :: rows) "" ∧
      RetainedContext locals1 ((y, σ) :: L) ∧
      (∃ d, Typed.infer (S.at ((y, σ) :: L)) (.ident y) = some ⟨σ, d⟩) ∧
      -- the capture's own declaration, when `σ` has an elementary spelling
      (∀ j : ScalarKind, j.ty = σ → ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem j.elem) none y) (.some (.ident x))) =
          some ⟨(y, σ) :: L, sd⟩) ∧
      ScalarDeclResult k S ((y, σ) :: L) z (.ident y) verdict)

/-- Actual scalar name capture preserves the unchanged declaration's conversion verdict.
The run fixes the branch, statement, slot, name and counter; the retained input context fixes
Source child inference and the slot's Source type `σ`. Both verdicts then follow in Source
alone, because `x` and the capture have the same type; `k` and `z` are unconstrained and the
parent's own lowering of `T z = …` is not described. Only name initializers are covered.
The slot keeps the input binding's interpretation (`RetainedBinding.kind_exact` fixes its primitive and width).
A parsed alias with a different primitive is outside this theorem (`selected` and `raw` agree). -/
theorem capture_scalar_initializer_conversion (k : ScalarKind) (S : Source.Ctx)
    (locals : ECtx) (L : List (String × STy))
    (context : RetainedContext locals L) (x z : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p))
    (raw : Semantics.lookupBy x locals = some (.val p bits rows))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    ∃ σ, Semantics.lookupBy x L = some σ ∧ RetainedBinding (.val p bits rows) σ ∧
      (∃ d, Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩) ∧ memo1 = memo ∧
      ScalarInitializerConversion C k S L x z σ p bits rows locals next out locals1 next1 := by
  obtain ⟨σ, source, ⟨d, child⟩, memoEq, outcome⟩ :=
    capture_scalar_name_retained C S locals L context x p bits rows selected raw run
  obtain ⟨τ, selectedSource, binding⟩ := context.lookup x raw
  cases Option.some.inj (selectedSource.symm.trans source)
  refine ⟨σ, source, binding, ⟨d, child⟩, memoEq, k.decl_result S L z child, ?_⟩
  rcases outcome with ⟨output, same, counter, kept⟩ |
    ⟨v, output, bindings, counter, spelling, fresh, retained, d1, captured⟩
  · exact .inl ⟨output, same, counter, kept⟩
  · refine .inr ⟨v, output, bindings, counter, spelling, fresh,
      scalar_lookup_observation C locals x p bits rows raw, retained, ⟨d1, captured⟩, ?_,
      k.decl_result S _ z captured⟩
    rintro j rfl
    exact j.infer_decl S L _ child

/-- Refusal boundary: when Source refuses the unchanged `T z = x`, the conversion check failed
and the declaration reading the actual capture is refused as well. No context with `z` is
claimed; the capture slot itself still corresponds at the initializer's own type. -/
theorem ScalarInitializerConversion.refused {k S L x z σ p bits rows locals next}
    {out : SProg C × RawExpr} {locals1 next1}
    (result : ScalarInitializerConversion C k S L x z σ p bits rows locals next
      out locals1 next1)
    (refused : Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some (.ident x))) = none) :
    σ.implicit S.isBase S.mapFree k.ty = false ∧
    (out = ([], .name x) ∨ (out.2 = .name (toString (Var.fresh "se" next)) ∧
      Source.StmtD.inferSimple S (k := .body) ((toString (Var.fresh "se" next), σ) :: L)
        (.declVar (.varDecl (.elem k.elem) none z)
          (.some (.ident (toString (Var.fresh "se" next))))) = none)) := by
  obtain ⟨unchanged, branch⟩ := result
  have verdict : σ.implicit S.isBase S.mapFree k.ty = false := by
    rw [unchanged.verdict, refused]; rfl
  refine ⟨verdict, ?_⟩
  rcases branch with ⟨output, _⟩ | ⟨_, output, _, _, _, _, _, _, _, _, after⟩
  · exact .inl output
  · rcases after with ⟨_, none⟩ | ⟨bad, _⟩
    · exact .inr ⟨output ▸ rfl, none⟩
    · exact absurd (verdict.symm.trans bad) (by decide)

/-- Acceptance boundary: an accepted unchanged `T z = x` has exactly the declared head, and
the declaration reading the actual capture is accepted at the same head over the capture. -/
theorem ScalarInitializerConversion.accepted {k S L x z σ p bits rows locals next}
    {out : SProg C × RawExpr} {locals1 next1}
    (result : ScalarInitializerConversion C k S L x z σ p bits rows locals next
      out locals1 next1) {r}
    (accepted : Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some (.ident x))) = some r) :
    σ.implicit S.isBase S.mapFree k.ty = true ∧ r.1 = (z, k.ty) :: L ∧
    (out = ([], .name x) ∨ (out.2 = .name (toString (Var.fresh "se" next)) ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) ((toString (Var.fresh "se" next), σ) :: L)
        (.declVar (.varDecl (.elem k.elem) none z)
          (.some (.ident (toString (Var.fresh "se" next))))) =
        some ⟨(z, k.ty) :: (toString (Var.fresh "se" next), σ) :: L, sd⟩)) := by
  obtain ⟨unchanged, branch⟩ := result
  have verdict : σ.implicit S.isBase S.mapFree k.ty = true := by
    rw [unchanged.verdict, accepted]; rfl
  have head : r.1 = (z, k.ty) :: L := by
    rcases unchanged with ⟨_, none⟩ | ⟨_, ⟨_, inferred⟩, _⟩
    · cases none.symm.trans accepted
    · cases inferred.symm.trans accepted; rfl
  refine ⟨verdict, head, ?_⟩
  rcases branch with ⟨output, _⟩ | ⟨_, output, _, _, _, _, _, _, _, _, after⟩
  · exact .inl output
  · rcases after with ⟨bad, _⟩ | ⟨_, inferred, _⟩
    · exact absurd (verdict.symm.trans bad) (by decide)
    · exact .inr ⟨output ▸ rfl, inferred⟩
omit [FreshNames] in
/-- Nonempty integer/boolean metadata: a plain (integer or Boolean) witness retains any rows
that carry none of the observed markers and no function-type row, whatever else they hold. -/
theorem ScalarKind.retainedRows_plain (k : ScalarKind)
    (plain : k = .boolean ∨ ∃ i, k = .integer i)
    {S : Source.Ctx} {raw model canonical t τ}
    (witness : ErasedWitness C S .memory raw model canonical t τ) (type : τ = k.ty)
    (ws : List (String × Nat))
    (absent : ∀ m ∈ ["#address", "#bytes", "#enum", "#string", "#hash"],
      Semantics.lookupBy m ws = none)
    (fn : fnRow? ws "" = none) :
    RetainedRows model canonical (("", k.bits) :: ws) := by
  cases witness with
  | existing structural =>
    cases structural with
    | atom spelling shape child =>
      rcases plain with rfl | ⟨i, rfl⟩ <;> cases shape <;> cases type
      all_goals
        intro key hk
        simp only [metadataPositions, List.mem_singleton] at hk
        subst hk
        have ha := absent "#address" (by simp)
        have hb := absent "#bytes" (by simp)
        have he := absent "#enum" (by simp)
        have hs := absent "#string" (by simp)
        have hh := absent "#hash" (by simp)
        have hf (b : Nat) : fnRow? (("", b) :: ws) "" = none := by
          rw [FunctionTypeRoundTrip.fnRow?_skip "" b ws (by decide)]; exact fn
        simp only [rowObservation, hf, List.map_cons, List.map_nil, String.empty_append]
        simp [Semantics.lookupBy, ha, hb, he, hs, hh, fnRow?, ScalarKind.bits]
        try split <;> simp_all [fnRow?, Semantics.lookupBy]
    | _ => rcases plain with rfl | ⟨i, rfl⟩ <;> cases type
  | _ => rcases plain with rfl | ⟨i, rfl⟩ <;> cases type

omit [FreshNames] in
/-- A plain scalar binding with nonempty marker-free rows is retained at its kind's type. -/
theorem ScalarKind.retainedBinding_plain (k : ScalarKind)
    (plain : k = .boolean ∨ ∃ i, k = .integer i) {S : Source.Ctx} {raw canonical t}
    (witness : ErasedWitness C S .memory raw (.prim k.prim) canonical t k.ty)
    (ws : List (String × Nat))
    (absent : ∀ m ∈ ["#address", "#bytes", "#enum", "#string", "#hash"],
      Semantics.lookupBy m ws = none)
    (fn : fnRow? ws "" = none) :
    RetainedBinding (.val k.prim k.bits ws) k.ty :=
  .scalar C S witness (k.retainedRows_plain C plain witness rfl ws absent fn)

/-- Plain scalar captures with nonempty metadata: `scalar_retained_context_outcome` with its
output-rows premise discharged by `retainedRows_plain`; the captured shape needs only to carry
no observed marker and no function row. Child synthesis and inference stay premises. -/
theorem plain_retained_context_outcome (k : ScalarKind)
    (plain : k = .boolean ∨ ∃ i, k = .integer i) (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {raw canonical stx σ} {d : Typed (S.at L) a σ}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx k.prim}
    (witness : ErasedWitness C S .memory raw (.prim k.prim) canonical stx k.ty)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (location : Source.locOK k.ty none true = true)
    (conversion : σ.implicit S.isBase S.mapFree k.ty = true)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨k.prim, v⟩)
    (hw : widthIn C locals e = k.bits)
    (absent : ∀ m ∈ ["#address", "#bytes", "#enum", "#string", "#hash"],
      Semantics.lookupBy m (scalarShape C locals e) = none)
    (fn : fnRow? (scalarShape C locals e) "" = none)
    (context : RetainedContext locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val k.prim k.bits (scalarShape C locals e)) :: locals ∧
      RetainedContext locals' ((toString x, k.ty) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl stx none (toString x)) (.some a)) =
          some ⟨(toString x, k.ty) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, k.ty) :: L)) (.ident (toString x)) =
        some ⟨k.ty, d'⟩ :=
  scalar_retained_context_outcome C S L witness child location conversion ht hv hw
    (k.retainedRows_plain C plain witness rfl _ absent fn) context outcome

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
