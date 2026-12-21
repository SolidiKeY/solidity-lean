import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UDVT

/-! Conditional capture derives metadata transport and actual nominal child inference. -/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

theorem infer_udvt_condN (S : Source.Ctx) (L : List (String × STy))
    (x : String) (dn : Source.DeclName) (b : Bool) (n : Nat) :
    ∃ d, Typed.inferN (n + 2) (S.at ((x, .udvt dn) :: L))
      (.cond (.lit (.bool b)) (.ident x) (.ident x)) = some ⟨.udvt dn, d⟩ := by
  obtain ⟨d, child⟩ := infer_capture S L x (.udvt dn) n
  have common : STy.common? (S.at ((x, .udvt dn) :: L)).isBase
      (S.at ((x, .udvt dn) :: L)).mapFree (STy.udvt dn).mobile (STy.udvt dn).mobile =
      some (.udvt dn) := by
    change (if dn == dn then some (STy.udvt dn)
      else if dn == dn then some (STy.udvt dn) else none) = _
    simp only [beq_self_eq_true, ↓reduceIte]
  refine ⟨.cond (.bool b) d d common, ?_⟩
  show (Typed.inferN (n + 1) (S.at ((x, .udvt dn) :: L)) (.lit (.bool b)) >>= _) = _
  have hb : Typed.inferN (n + 1) (S.at ((x, .udvt dn) :: L)) (.lit (.bool b)) =
      some ⟨.bool, .bool b⟩ := rfl
  rw [hb]
  show (Typed.inferN (n + 1) (S.at ((x, .udvt dn) :: L)) (.ident x) >>= _) = _
  rw [child]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split <;> rename_i h <;> have he := h.symm.trans common <;> cases he <;> rfl

theorem infer_udvt_cond (S : Source.Ctx) (L : List (String × STy))
    (x : String) (dn : Source.DeclName) (b : Bool) :
    ∃ d, Typed.infer (S.at ((x, .udvt dn) :: L))
      (.cond (.lit (.bool b)) (.ident x) (.ident x)) = some ⟨.udvt dn, d⟩ :=
  infer_udvt_condN S L x dn b 3

theorem infer_udvt_cond_decl (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (b : Bool) (path : Source.IdPath) (name : String)
    (scope : Option String) (top : Bool) (el : Source.Elem)
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩]) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) ((x, .udvt ⟨scope, name⟩) :: L)
      (.declVar (.varDecl (.userType path) none y)
        (.some (.cond (.lit (.bool b)) (.ident x) (.ident x)))) =
      some ⟨(y, .udvt ⟨scope, name⟩) :: (x, .udvt ⟨scope, name⟩) :: L, sd⟩ := by
  obtain ⟨d, child⟩ := infer_udvt_cond S L x ⟨scope, name⟩ b
  exact infer_udvt_decl S _ y path name scope top el lookup child

theorem synth_scalar_conditional_head [FreshNames] (C : Contract) (x : String) (b : Bool)
    (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx ((x, .val p bits rows) :: locals))
      (.ternary (.bool b) (.name x) (.name x)) =
      .ok (.val p (.ternary (.simple (.bool b)) (.simple (.local .here))
        (.simple (.local .here)))) := by
  simp [synth, check, checkVia, ECtx.toNCtx, NCtx.lookupTy, NCtx.idx, NCtx.find,
    RawExpr.litVal?, RawExpr.isLit, TExpr.toVal?, LocalTy.toLTy]
  rfl

theorem udvt_cond_distinct_refused (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (b : Bool) (input : Source.DeclName) (path : Source.IdPath)
    (name : String) (scope : Option String) (top : Bool) (el : Source.Elem)
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (different : (input == (⟨scope, name⟩ : Source.DeclName)) = false) :
    Source.StmtD.inferSimple S (k := .body) ((x, .udvt input) :: L)
      (.declVar (.varDecl (.userType path) none y)
        (.some (.cond (.lit (.bool b)) (.ident x) (.ident x)))) = none := by
  obtain ⟨d, child⟩ := infer_udvt_cond S L x input b
  have ht : (Syn.userType path).ty S.env S.scope .memory = some (.udvt ⟨scope, name⟩) := by
    simp [Source.Syn.ty, Source.Syn.tys, Source.Env.userTy, lookup]
  exact infer_declInit_conversion_refused S _ y (t := .userType path) (l := none)
    (e := .cond (.lit (.bool b)) (.ident x) (.ident x)) ht rfl child different

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

private theorem function_marker_absence (ss ts : List String) (ext : Bool) :
    Semantics.lookupBy "#string" [("#" ++ fnTyStr ss ts ext, 0)] = none ∧
    Semantics.lookupBy "#hash" [("#" ++ fnTyStr ss ts ext, 0)] = none := by
  have hs : "#string" ≠ "#" ++ fnTyStr ss ts ext := by
    intro h
    have hd := congrArg String.data h
    simp [String.data_append, FunctionTypeParserLaws.fnTyStr_data,
      FunctionTypeParserLaws.spellL] at hd
  have hh : "#hash" ≠ "#" ++ fnTyStr ss ts ext := by
    intro h
    have hd := congrArg String.data h
    simp [String.data_append, FunctionTypeParserLaws.fnTyStr_data,
      FunctionTypeParserLaws.spellL] at hd
  simp [Semantics.lookupBy, hs, hh]

private theorem ErasedWitness.scalar_marker_absence {C : Contract} {S : Source.Ctx}
    {raw p canonical t τ} (w : ErasedWitness C S .memory raw (.prim p) canonical t τ) :
    Semantics.lookupBy "#string" canonical = none ∧
      Semantics.lookupBy "#hash" canonical = none := by
  cases w with
  | existing old =>
    cases old with
    | atom spelling shape child => exact shape.scalar_marker_absence
    | enumeration => exact ⟨rfl, rfl⟩
    | function => exact function_marker_absence _ _ _
  | contract => exact ⟨rfl, rfl⟩
  | udvt path name scope top lookup spelling shape child => exact shape.scalar_marker_absence
  | function => exact function_marker_absence _ _ _

private theorem retainedRows_scalar_conditional_head (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows canonical : List (String × Nat))
    (locals : ECtx) (condition : RawExpr)
    (absent : Semantics.lookupBy "#string" canonical = none ∧
      Semantics.lookupBy "#hash" canonical = none)
    (h : RetainedRows (.prim p) canonical (("", bits) :: rows)) :
    RetainedRows (.prim p) canonical (("", bits) :: scalarShape C
      ((x, .val p bits rows) :: locals) (.ternary condition (.name x) (.name x))) := by
  intro key member
  have hk : key = "" := by simpa [metadataPositions] using member
  subst key
  have root := h "" (by simp [metadataPositions])
  have hs := congrArg (fun z => z.2.1[3]?) root
  have hh := congrArg (fun z => z.2.1[4]?) root
  have hs' : Semantics.lookupBy "#string" rows = none := by
    simpa [rowObservation, Semantics.lookupBy, absent.1] using hs.symm
  have hh' : Semantics.lookupBy "#hash" rows = none := by
    simpa [rowObservation, Semantics.lookupBy, absent.2] using hh.symm
  rw [scalar_conditional_head_observation]
  simpa [rowObservation, Semantics.lookupBy, hs', hh'] using root

/-- Input interpretation determines the selected metadata of identical conditional branches.
Existing component premises are retained; this does not establish component typing. -/
theorem retainedBinding_scalar_conditional_head (C : Contract) [FreshNames]
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat)) (locals : ECtx)
    (condition : RawExpr) {τ : Source.STy} (h : RetainedBinding (.val p bits rows) τ) :
    RetainedBinding (.val p bits (scalarShape C ((x, .val p bits rows) :: locals)
      (.ternary condition (.name x) (.name x)))) τ := by
  cases h with
  | existing old =>
    cases old with
    | scalar b =>
      cases b with
      | ofKind k _ hm =>
        apply RetainedBinding.existing
        apply Binding.scalar
        apply ScalarBinding.ofKind k
        cases k with
        | boolean =>
          subst rows
          simp [ScalarKind.markers, scalar_conditional_head_shape, Semantics.lookupBy, fnRow?]
        | integer i =>
          subst rows
          simp [ScalarKind.markers, scalar_conditional_head_shape, Semantics.lookupBy, fnRow?]
        | address payable =>
          change Semantics.lookupBy "#address" rows = some 20 at hm
          have eq := congrArg (fun z => z.2.1[0]?)
            (scalar_conditional_head_observation C x .uint 256 rows locals condition)
          simpa [ScalarKind.markers, ScalarKind.prim, ScalarKind.bits, rowObservation, Semantics.lookupBy, hm] using eq
        | bytes n valid =>
          change Semantics.lookupBy "#bytes" rows = some n at hm
          have eq := congrArg (fun z => z.2.1[1]?)
            (scalar_conditional_head_observation C x .uint (8*n) rows locals condition)
          simpa [ScalarKind.markers, ScalarKind.prim, ScalarKind.bits, rowObservation, Semantics.lookupBy, hm] using eq
    | enumeration d _ hm =>
      apply RetainedBinding.existing
      apply Binding.enumeration d
      have eq := congrArg (fun z => z.2.1[2]?)
        (scalar_conditional_head_observation C x .uint 256 rows locals condition)
      simpa [rowObservation, Semantics.lookupBy, hm] using eq
    | function S vis mutability params returns hp hr hm =>
      apply RetainedBinding.existing
      apply Binding.function S vis mutability params returns hp hr
      have skip (rs : List (String × Nat)) : fnRow? (("", 256) :: rs) "" = fnRow? rs "" :=
        FunctionTypeRoundTrip.fnRow?_skip "" 256 rs rfl
      have eq := congrArg (fun z => z.2.2)
        (scalar_conditional_head_observation C x .uint 256 rows locals condition)
      simpa only [rowObservation, skip, hm] using eq
  | scalar C' S' witness observations =>
    exact .scalar C' S' witness (retainedRows_scalar_conditional_head C x p bits rows _
      locals condition witness.scalar_marker_absence observations)

/-- Exact conditional allocation, including freshness refusal, for arbitrary retained rows.
The conditional is not a passthrough even when its two branches are capture names. -/
theorem capture_scalar_conditional_eq (C : Contract) [FreshNames]
    (x : String) (b : Bool) (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (locals : ECtx) (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, LocalTy.val p bits rows) :: locals
    let e := RawExpr.ternary (.bool b) (.name x) (.name x)
    let y := toString (Var.fresh "se" next)
    captureExpr C e sc (ec, next) memo = (checkFresh C ec y).map (fun _ =>
      ((([.of ec.toNCtx (.declLocal p (.fresh "se" next)
        (some (.ternary (.simple (.bool b)) (.simple (.local .here))
          (.simple (.local .here)))))], .name y),
        ((y, .val p bits (scalarShape C ec e)) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_scalar_conditional_head, TExpr.toVal?]
  cases hf : (rawFnTyOfExpr? C ((x, .val p bits rows) :: locals)
      (.ternary (.bool b) (.name x) (.name x))).orElse
      (fun _ => fnTyOfExpr C ((x, .val p bits rows) :: locals)
        (.ternary (.bool b) (.name x) (.name x))) <;>
    cases hb : bytesOf? C ((x, .val p bits rows) :: locals)
      (.ternary (.bool b) (.name x) (.name x)) <;>
    cases ha : markOf? C ((x, .val p bits rows) :: locals) "#address"
      (.ternary (.bool b) (.name x) (.name x)) <;>
    cases he : markOf? C ((x, .val p bits rows) :: locals) "#enum"
      (.ternary (.bool b) (.name x) (.name x)) <;>
    cases fresh : checkFresh C ((x, .val p bits rows) :: locals)
      (toString (Var.fresh "se" next)) <;>
    simp only [scalarShape, hf, hb, ha, he, List.forIn_cons, List.forIn_nil,
      bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, SuccessfulExpr.captureAs_run, fresh, Except.map,
      SuccessfulExpr.declareShape_run, ECtx.setShape, beq_self_eq_true, ↓reduceIte,
      scalar_conditional_head_width] <;> rfl

/-- Actual conditional capture derives nominal child/declaration inference and transports
an existing input interpretation; neither output metadata nor child inference is assumed. -/
theorem capture_udvt_conditional (C : Contract) [FreshNames]
    (S : Source.Ctx) (L : List (String × Source.STy)) (T : Tables)
    (registry : CallSpellExt.Registry) (path : Source.IdPath) (name : String)
    (scope : Option String) (top : Bool) (el : Source.Elem)
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (x : String) (b : Bool) (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (locals : ECtx) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.ternary (.bool b) (.name x) (.name x)) sc
      (((x, .val p bits rows) :: locals), next) memo = .ok ((out, (locals1, next1)), memo1)) :
    let τ := Source.STy.udvt ⟨scope, name⟩
    let e := RawExpr.ternary (.bool b) (.name x) (.name x)
    let a := Source.Syn.cond (.lit (.bool b)) (.ident x) (.ident x)
    let y := toString (Var.fresh "se" next)
    memo1 = memo ∧ out.2 = .name y ∧
    locals1 = (y, .val p bits (scalarShape C ((x, .val p bits rows) :: locals) e)) ::
      (x, .val p bits rows) :: locals ∧ next1 = next + 1 ∧
    Var.ofName y = .fresh "se" next ∧ CallSpellExt.ExprX T registry e a ∧
    (∃ d, Source.Typed.infer (S.at ((x, τ) :: L)) a = some ⟨τ, d⟩) ∧
    (RetainedBinding (.val p bits rows) τ → RetainedContext locals L →
      RetainedContext locals1 ((y, τ) :: (x, τ) :: L)) ∧
    (∃ sd, Source.StmtD.inferSimple S (k := .body) ((x, τ) :: L)
      (.declVar (.varDecl (.userType path) none y) (.some a)) =
        some ⟨(y, τ) :: (x, τ) :: L, sd⟩) ∧
    ∃ d, Source.Typed.infer (S.at ((y, τ) :: (x, τ) :: L)) (.ident y) = some ⟨τ, d⟩ := by
  rw [capture_scalar_conditional_eq] at run
  cases fresh : checkFresh C ((x, .val p bits rows) :: locals)
      (toString (Var.fresh "se" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok unit =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have output := congrArg (fun z => z.1.1.2) eq
    have bindings := congrArg (fun z => z.1.2.1) eq
    have counter := congrArg (fun z => z.1.2.2) eq
    have same := congrArg (fun z => z.2) eq
    dsimp only at output bindings counter same
    subst locals1 next1 memo1
    refine ⟨rfl, output.symm, rfl, rfl, fresh_roundTrip "se" (by simp) next,
      .ternary (.bool b) (.name x) (.name x), infer_udvt_cond S L x ⟨scope, name⟩ b,
      ?_, infer_udvt_cond_decl S L x _ b path name scope top el lookup,
      infer_capture S _ _ _ (Source.Syn.ident _).nodes.length⟩
    intro binding prior
    exact .cons _ (retainedBinding_scalar_conditional_head C x p bits rows locals (.bool b) binding)
      (.cons x binding prior)

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
