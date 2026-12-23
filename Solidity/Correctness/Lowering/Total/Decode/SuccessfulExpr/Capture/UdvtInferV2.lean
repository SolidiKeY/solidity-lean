import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NominalErasure
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UDVT
import Solidity.Source.InferV2.UdvtTyping

/-!
Actual scalar capture of UDVT `T.wrap(a)` and `T.unwrap(a)` under Source inference v2
(`Solidity/Source/InferV2/Udvt.lean`), beside the v1 capture facts: the v2 type of a conversion,
its correlation with the conversion over a captured operand, and nominal erasure of both.
`DeclV2` is v1's `declInit` premise list with the initializer typed by v2; Source has no v2
declaration judgment, so no v2 `StmtD.inferSimple` equation is stated. v1's refusal of a
conversion call is a premise of `capture_wrap_v2` and `capture_unwrap_v2`, as in the Source
bridge; where `T` resolves to the UDVT declaration it is derived (`conversion_v1_refused`,
`capture_wrap_resolved`, `capture_unwrap_resolved`). The difference between a slot name and the
type name stays a premise. `Solidity.Goals.lowerLoopsCorrect` is not touched.
-/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed StmtD)
open Source.InferV2

variable {Γ : Source.Ctx} {T : String} {x : Syn .expr}

/-- v1 agreement on types: a v1 answer is the v2 type. -/
theorem inferTy_of_v1 {e : Syn .expr} {σ : STy} {d : Typed Γ e σ}
    (h : Typed.infer Γ e = some ⟨σ, d⟩) : inferTy Γ e = some σ := by
  rw [inferTy, infer_of_v1 h]; rfl

/-- `T.wrap` of an operand typed `σ?` has type `τ`: the premises of `TypedV2.wrap`, by types. -/
def WrapTy (Γ : Source.Ctx) (T : String) (σ? : Option STy) (τ : STy) : Prop :=
  ∃ (d : Source.Decl) (el : Source.Elem) (σ : STy),
    Γ.resolve T = some (.decls [d]) ∧ d.underlying? = some el ∧ σ? = some σ ∧
    σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = true ∧ τ = .udvt ⟨d.scope, d.name⟩
/-- `T.unwrap` of an operand typed `σ?` has type `τ`: the operand has exactly `T`'s identity. -/
def UnwrapTy (Γ : Source.Ctx) (T : String) (σ? : Option STy) (τ : STy) : Prop :=
  ∃ (d : Source.Decl) (el : Source.Elem), Γ.resolve T = some (.decls [d]) ∧
    d.underlying? = some el ∧ σ? = some (.udvt ⟨d.scope, d.name⟩) ∧ τ = el.ty .memory

/-- **`wrap` typing**: where v1 refuses the call, its v2 type is read from the operand's. -/
theorem inferTy_wrap_iff (v1 : Typed.infer Γ (wrapE T x) = none) {τ : STy} :
    inferTy Γ (wrapE T x) = some τ ↔ WrapTy Γ T (inferTy Γ x) τ := by
  rw [inferTy, infer_wrapE, v1OrElse_none v1]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨d, el, σ, dx, hr, hl, hx, hi, rfl⟩ := wrapStep_inv h
    exact ⟨d, el, σ, hr, hl, by rw [inferTy, hx]; rfl, hi, rfl⟩
  · rintro ⟨d, el, σ, hr, hl, hx, hi, rfl⟩
    cases hx' : TypedV2.infer Γ x with
    | none => rw [inferTy, hx'] at hx; cases hx
    | some r =>
      obtain ⟨σ1, dx⟩ := r
      obtain rfl : σ1 = σ := by rw [inferTy, hx'] at hx; exact Option.some.inj hx
      rw [wrapStep_some hr hl dx hi]; rfl
/-- **`unwrap` typing**: where v1 refuses the call, the operand decides. -/
theorem inferTy_unwrap_iff (v1 : Typed.infer Γ (unwrapE T x) = none) {τ : STy} :
    inferTy Γ (unwrapE T x) = some τ ↔ UnwrapTy Γ T (inferTy Γ x) τ := by
  rw [inferTy, infer_unwrapE, v1OrElse_none v1]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨d, el, dx, hr, hl, hx, rfl⟩ := unwrapStep_inv h
    exact ⟨d, el, hr, hl, by rw [inferTy, hx]; rfl, rfl⟩
  · rintro ⟨d, el, hr, hl, hx, rfl⟩
    cases hx' : TypedV2.infer Γ x with
    | none => rw [inferTy, hx'] at hx; cases hx
    | some r =>
      obtain ⟨σ1, dx⟩ := r
      obtain rfl : σ1 = .udvt ⟨d.scope, d.name⟩ := by
        rw [inferTy, hx'] at hx; exact Option.some.inj hx
      rw [unwrapStep_some hr hl dx]; rfl

/-- A name resolved to declarations is the type-path lookup. -/
theorem lookup_of_resolve (S : Source.Ctx) (L : List (String × STy)) (T : String)
    (ds : List Source.Decl) (h : (S.at L).resolve T = some (.decls ds)) :
    S.env.lookupPath S.scope ⟨T, []⟩ = ds := by
  change S.env.resolve (L.map Prod.fst) S.scope T = some (.decls ds) at h
  unfold Source.Env.resolve at h
  cases hi : (L.map Prod.fst).idxOf? T with
  | some i => rw [hi] at h; cases h
  | none =>
    rw [hi] at h
    change S.env.lookup S.scope T = ds
    cases hl : S.env.lookup S.scope T with
    | nil => rw [hl] at h; cases hb : Source.Builtin.ofName T <;> rw [hb] at h <;> cases h
    | cons d rest => rw [hl] at h; cases h; rfl
/-- A capture slot of another name does not change which declarations a name resolves to. -/
theorem resolve_decls_push (S : Source.Ctx) (L : List (String × STy)) (y : String) (σ : STy)
    (T : String) (fresh : T ≠ y) (ds : List Source.Decl) :
    (S.at ((y, σ) :: L)).resolve T = some (.decls ds) ↔
      (S.at L).resolve T = some (.decls ds) := by
  have step : ((y, σ) :: L).map Prod.fst = y :: L.map Prod.fst := rfl
  change S.env.resolve (((y, σ) :: L).map Prod.fst) S.scope T = _ ↔
    S.env.resolve (L.map Prod.fst) S.scope T = _
  have ne : (y == T) = false := beq_false_of_ne fun e => fresh e.symm
  unfold Source.Env.resolve
  rw [step, List.idxOf?_cons, ne]
  cases (L.map Prod.fst).idxOf? T <;> simp
/-- Reading a capture slot has the slot's type under v2 as under v1. -/
theorem inferTy_capture (S : Source.Ctx) (L : List (String × STy)) (y : String) (σ : STy) :
    ∃ d, TypedV2.infer (S.at ((y, σ) :: L)) (.ident y) = some (ofV1 ⟨σ, d⟩) := by
  obtain ⟨d, read⟩ := infer_capture S L y σ (Syn.ident y).nodes.length
  exact ⟨d, infer_of_v1 read⟩

/-- **Nested `wrap`**: for a v2-typed operand `a` captured in the slot `y`, `T.wrap(y)` has
the v2 type of `T.wrap(a)`, acceptance and refusal of the conversion alike. -/
theorem inferTy_wrap_captured (S : Source.Ctx) (L : List (String × STy)) {T y : String}
    {a : Syn .expr} {σ : STy} (fresh : T ≠ y) (inner : inferTy (S.at L) a = some σ)
    (v1 : Typed.infer (S.at L) (wrapE T a) = none)
    (v1' : Typed.infer (S.at ((y, σ) :: L)) (wrapE T (.ident y)) = none) :
    inferTy (S.at ((y, σ) :: L)) (wrapE T (.ident y)) = inferTy (S.at L) (wrapE T a) := by
  obtain ⟨d0, read0⟩ := inferTy_capture S L y σ
  have read : inferTy (S.at ((y, σ) :: L)) (.ident y) = some σ := by rw [inferTy, read0]; rfl
  refine Option.ext fun τ => ?_
  rw [inferTy_wrap_iff v1', inferTy_wrap_iff v1, read, inner]
  constructor <;> rintro ⟨d, el, σ1, hr, hl, hx, hi, rfl⟩
  · exact ⟨d, el, σ1, (resolve_decls_push S L y σ T fresh _).1 hr, hl, hx, hi, rfl⟩
  · exact ⟨d, el, σ1, (resolve_decls_push S L y σ T fresh _).2 hr, hl, hx, hi, rfl⟩
/-- **Nested `unwrap`**: likewise for `T.unwrap(y)` and `T.unwrap(a)`. -/
theorem inferTy_unwrap_captured (S : Source.Ctx) (L : List (String × STy)) {T y : String}
    {a : Syn .expr} {σ : STy} (fresh : T ≠ y) (inner : inferTy (S.at L) a = some σ)
    (v1 : Typed.infer (S.at L) (unwrapE T a) = none)
    (v1' : Typed.infer (S.at ((y, σ) :: L)) (unwrapE T (.ident y)) = none) :
    inferTy (S.at ((y, σ) :: L)) (unwrapE T (.ident y)) = inferTy (S.at L) (unwrapE T a) := by
  obtain ⟨d0, read0⟩ := inferTy_capture S L y σ
  have read : inferTy (S.at ((y, σ) :: L)) (.ident y) = some σ := by rw [inferTy, read0]; rfl
  refine Option.ext fun τ => ?_
  rw [inferTy_unwrap_iff v1', inferTy_unwrap_iff v1, read, inner]
  constructor <;> rintro ⟨d, el, hr, hl, hx, rfl⟩
  · exact ⟨d, el, (resolve_decls_push S L y σ T fresh _).1 hr, hl, hx, rfl⟩
  · exact ⟨d, el, (resolve_decls_push S L y σ T fresh _).2 hr, hl, hx, rfl⟩

/-- v1 refuses an initialized declaration whose initializer it does not type. -/
theorem infer_declInit_child_refused (S : Source.Ctx) (L : List (String × STy)) (x : String)
    {k : Source.SCtx} {t : Syn .typeName} {l : Option Source.DataLoc} {e : Syn .expr}
    (he : Typed.infer (S.at L) e = none) :
    StmtD.inferSimple S (k := k) L (.declVar (.varDecl t l x) (.some e)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · split <;> simp [he]
  · rfl

/-- The premises of v1's `declInit` rule for `stx y = a`, with the initializer typed by v2.
Source has no v2 declaration judgment; this is what such a judgment has to accept. -/
structure DeclV2 (S : Source.Ctx) (L : List (String × STy)) (stx : Syn .typeName)
    (a : Syn .expr) (σ τ : STy) : Prop where
  target : stx.ty S.env S.scope .memory = some τ
  location : Source.locOK τ none true = true
  child : inferTy (S.at L) a = some σ
  conversion : σ.implicit S.isBase S.mapFree τ = true

/-- **v1 agreement**: where v1 types the initializer, the v2 premises are v1's actual
declaration inference. -/
theorem DeclV2.v1 {S L stx a σ τ} (h : DeclV2 S L stx a σ τ) (y : String) {σ1 : STy}
    {d : Typed (S.at L) a σ1} (he : Typed.infer (S.at L) a = some ⟨σ1, d⟩) :
    σ1 = σ ∧ ∃ sd, StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl stx none y) (.some a)) = some ⟨(y, τ) :: L, sd⟩ := by
  obtain rfl : σ1 = σ := Option.some.inj ((inferTy_of_v1 he).symm.trans h.child)
  exact ⟨rfl, _, infer_declInit S L y (l := none) h.target h.location he h.conversion⟩
/-- A UDVT target accepts the v2 initializer exactly at its own identity. -/
theorem DeclV2.udvt_target {S L stx a σ d} (h : DeclV2 S L stx a σ (.udvt d)) : σ = .udvt d :=
  (udvt_target_iff S.isBase S.mapFree σ d).1 h.conversion
/-- A UDVT initializer is accepted exactly by its own identity. -/
theorem DeclV2.udvt_source {S L stx a d τ} (h : DeclV2 S L stx a (.udvt d) τ) : τ = .udvt d :=
  (udvt_source_iff S.isBase S.mapFree d τ).1.1 h.conversion

variable (C : Contract) [FreshNames]

omit [FreshNames] in
/-- The witness supplies the target and location premises; the conversion decides. -/
theorem ErasedWitness.decl_v2 {S loc raw p rows stx τ}
    (h : ErasedWitness C S loc raw (.prim p) rows stx τ) (L : List (String × STy))
    {a : Syn .expr} {σ : STy} (child : inferTy (S.at L) a = some σ) :
    σ.implicit S.isBase S.mapFree τ = true ↔ DeclV2 S L stx a σ τ := by
  have ht : stx.ty S.env S.scope .memory = some τ := by
    simp [Source.Syn.ty, (h.primitive_location .memory).source C]
  exact ⟨fun conversion => ⟨ht, h.value_location C, child, conversion⟩, fun d => d.conversion⟩

/-- Actual scalar capture of an expression typed by v2. The v1 verdict on the declaration is
kept as it is: `DeclOutcome` where v1 types the initializer, a refusal where it does not.
The v2 premises hold exactly when the initializer converts; the context then extends. -/
theorem capture_erased_scalar_v2 (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {raw q canonical stx τ σ bits} {locals : ECtx}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx q}
    (witness : ErasedWitness C S .memory raw (.prim q) canonical stx τ)
    (child : CallSpellExt.ExprX T registry e a ∧ inferTy (S.at L) a = some σ)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨q, v⟩)
    (hw : widthIn C locals e = bits) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧ Outcome C e locals next out locals1 next1 ∧
    ((out = ([], e) ∧ locals1 = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals1 = (toString x, .val q bits (scalarShape C locals e)) :: locals ∧
      (∀ (σ1 : STy) (d : Typed (S.at L) a σ1), Typed.infer (S.at L) a = some ⟨σ1, d⟩ →
        σ1 = σ ∧ DeclOutcome S L stx (toString x) a σ τ) ∧
      (Typed.infer (S.at L) a = none → StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl stx none (toString x)) (.some a)) = none) ∧
      (σ.implicit S.isBase S.mapFree τ = true ↔ DeclV2 S L stx a σ τ) ∧
      (∃ d1, TypedV2.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) =
        some (ofV1 ⟨τ, d1⟩)) ∧
      (σ.implicit S.isBase S.mapFree τ = true →
        RetainedRows (.prim q) canonical (("", bits) :: scalarShape C locals e) →
        RetainedContext locals L → RetainedContext locals1 ((toString x, τ) :: L))) := by
  obtain ⟨same, outcome, _⟩ := captureExpr_success C e sc locals next memo out locals1 next1
    memo1 run
  refine ⟨same, outcome, ?_⟩
  rcases outcome.scalar_shape C ht hv hw with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals1
    refine Or.inr ⟨x, output, spelling, rfl, ?_, infer_declInit_child_refused S L _,
      witness.decl_v2 C L child.2, inferTy_capture S L _ τ,
      fun _ aligned prior => .cons _ (.scalar C S witness aligned) prior⟩
    intro σ1 d he
    obtain rfl : σ1 = σ := Option.some.inj ((inferTy_of_v1 he).symm.trans child.2)
    exact ⟨rfl, witness.decl_outcome C L _ he⟩

omit [FreshNames] in
/-- A scalar elementary type converts to itself. -/
theorem atom_implicit_self (B : Source.DeclName → Source.DeclName → Bool)
    (M : Source.DeclName → Bool) {el : Source.Elem} {q : PrimTy} {canonical : List (String × Nat)}
    (shape : AtomModel el (.prim q) canonical) :
    (el.ty .memory).implicit B M (el.ty .memory) = true := by
  cases shape with
  | integer signed bits valid =>
    change Source.IntTy.implicit ⟨signed, bits, valid⟩ ⟨signed, bits, valid⟩ = true
    simp [Source.IntTy.implicit]
  | fixedBytes n valid => change decide (n ≤ n) = true; simp
  | _ => rfl
omit [FreshNames] in
/-- **Nominal erasure**: one raw spelling, carrier and row list is read as the UDVT and as its
underlying type. Only the Source identity tells a wrapped value from an unwrapped one. -/
theorem udvt_erasure_pair (S : Source.Ctx) (path : Source.IdPath) (name : String)
    (scope : Option String) (top : Bool) (el : Source.Elem) {s : String} {q : PrimTy}
    {canonical : List (String × Nat)}
    (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical)
    (plain : Semantics.lookupBy s C.enums = none) :
    ErasedWitness C S .memory (.named s) (.prim q) canonical (.userType path)
      (.udvt ⟨scope, name⟩) ∧
    ErasedWitness C S .memory (.named s) (.prim q) canonical (.elem el) (el.ty .memory) :=
  have raw := scalar_atom_elab C spelling shape plain
  ⟨.udvt path name scope top lookup spelling shape raw, .existing (.atom spelling shape raw)⟩

/-- The slot of an accepted conversion `a` declared `stx y = a` at its own v2 type `τ`: kept, or
a fresh scalar that v1 does not declare, whose v2 premises hold and which is retained at `τ`. -/
def ConvSlot (S : Source.Ctx) (L : List (String × STy)) (stx : Syn .typeName) (a : Syn .expr)
    (τ : STy) (q : PrimTy) (bits : Nat) (canonical : List (String × Nat)) (e : RawExpr)
    (locals : ECtx) (out : SProg C × RawExpr) (locals1 : ECtx) : Prop :=
  (out = ([], e) ∧ locals1 = locals) ∨ ∃ x : Var,
    out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
    locals1 = (toString x, .val q bits (scalarShape C locals e)) :: locals ∧
    StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl stx none (toString x)) (.some a)) = none ∧
    DeclV2 S L stx a τ τ ∧
    (∃ d1, TypedV2.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) =
      some (ofV1 ⟨τ, d1⟩)) ∧
    (RetainedRows (.prim q) canonical (("", bits) :: scalarShape C locals e) →
      RetainedContext locals L → RetainedContext locals1 ((toString x, τ) :: L))

variable {S : Source.Ctx} {L : List (String × STy)} {Tb : Tables}
  {registry : CallSpellExt.Registry} {e : RawExpr} {T : String} {a : Syn .expr} {name : String}
  {scope : Option String} {top : Bool} {el : Source.Elem} {s : String} {q : PrimTy}
  {canonical : List (String × Nat)} {τ : STy} {bits : Nat} {locals : ECtx}
  {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx q}
  {sc : ElabScope} {next next1 : Nat} {memo memo1 : CallMemo} {out : SProg C × RawExpr}
  {locals1 : ECtx}

/-- **Actual `wrap` capture.** Given v1's refusal of the call, a successful v2 inference of
`T.wrap(a)` and an actual scalar capture of its raw expression: the type is `T`'s identity,
the operand converts to the underlying type, and the slot declared `T y = T.wrap(a)` is a
`ConvSlot` at the UDVT. The spelling `ExprX` is carried, as in `capture_erased_scalar`. -/
theorem capture_wrap_v2
    (lookup : S.env.lookupPath S.scope ⟨T, []⟩ = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical) (plain : Semantics.lookupBy s C.enums = none)
    (spelled : CallSpellExt.ExprX Tb registry e (wrapE T a))
    (v1 : Typed.infer (S.at L) (wrapE T a) = none)
    (typed : inferTy (S.at L) (wrapE T a) = some τ)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨q, v⟩) (hw : widthIn C locals e = bits)
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    τ = .udvt ⟨scope, name⟩ ∧
    (∃ σ, inferTy (S.at L) a = some σ ∧
      σ.implicit S.isBase S.mapFree (el.ty .memory) = true) ∧
    memo1 = memo ∧ Outcome C e locals next out locals1 next1 ∧
    ConvSlot C S L (.userType ⟨T, []⟩) (wrapE T a) τ q bits canonical e locals out locals1 := by
  obtain ⟨d, el1, σ, hr, hl, operand, hi, rfl⟩ := (inferTy_wrap_iff v1).1 typed
  obtain rfl : d = ⟨.udvt, name, scope, top, .udvt name el⟩ :=
    (List.cons.inj ((lookup_of_resolve S L T _ hr).symm.trans lookup)).1
  obtain rfl : el = el1 := Option.some.inj hl
  have self : (STy.udvt ⟨scope, name⟩).implicit S.isBase S.mapFree (.udvt ⟨scope, name⟩) = true :=
    (udvt_target_iff _ _ _ _).2 rfl
  have witness := (udvt_erasure_pair C S ⟨T, []⟩ name scope top el lookup spelling shape plain).1
  obtain ⟨same, outcome, result⟩ := capture_erased_scalar_v2 C S L witness ⟨spelled, typed⟩
    ht hv hw run
  refine ⟨rfl, ⟨σ, operand, hi⟩, same, outcome, ?_⟩
  rcases result with kept | ⟨x, output, name1, bindings, _, refused, premises, read, extend⟩
  · exact Or.inl kept
  · exact Or.inr ⟨x, output, name1, bindings, refused v1, premises.1 self, read, extend self⟩
/-- **Actual `unwrap` capture.** Given v1's refusal of the call, a successful v2 inference of
`T.unwrap(a)` and an actual scalar capture of its raw expression: the type is the underlying
one, the operand has exactly `T`'s identity, and the slot declared `el y = T.unwrap(a)` is a
`ConvSlot` at the underlying type. -/
theorem capture_unwrap_v2
    (lookup : S.env.lookupPath S.scope ⟨T, []⟩ = [⟨.udvt, name, scope, top, .udvt name el⟩])
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical) (plain : Semantics.lookupBy s C.enums = none)
    (spelled : CallSpellExt.ExprX Tb registry e (unwrapE T a))
    (v1 : Typed.infer (S.at L) (unwrapE T a) = none)
    (typed : inferTy (S.at L) (unwrapE T a) = some τ)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨q, v⟩) (hw : widthIn C locals e = bits)
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    τ = el.ty .memory ∧ inferTy (S.at L) a = some (.udvt ⟨scope, name⟩) ∧
    memo1 = memo ∧ Outcome C e locals next out locals1 next1 ∧
    ConvSlot C S L (.elem el) (unwrapE T a) τ q bits canonical e locals out locals1 := by
  obtain ⟨d, el1, hr, hl, operand, rfl⟩ := (inferTy_unwrap_iff v1).1 typed
  obtain rfl : d = ⟨.udvt, name, scope, top, .udvt name el⟩ :=
    (List.cons.inj ((lookup_of_resolve S L T _ hr).symm.trans lookup)).1
  obtain rfl : el = el1 := Option.some.inj hl
  have self := atom_implicit_self S.isBase S.mapFree shape
  have witness := (udvt_erasure_pair C S ⟨T, []⟩ name scope top el lookup spelling shape plain).2
  obtain ⟨same, outcome, result⟩ := capture_erased_scalar_v2 C S L witness ⟨spelled, typed⟩
    ht hv hw run
  refine ⟨rfl, operand, same, outcome, ?_⟩
  rcases result with kept | ⟨x, output, name1, bindings, _, refused, premises, read, extend⟩
  · exact Or.inl kept
  · exact Or.inr ⟨x, output, name1, bindings, refused v1, premises.1 self, read, extend self⟩

omit [FreshNames] in
/-- v1 refuses a name that resolves to one declaration with no variable type, at every fuel. -/
private theorem inferN_udvt_ident_none {Γ : Source.Ctx} {T : String} {d : Source.Decl}
    (n : Nat) (hr : Γ.resolve T = some (.decls [d])) (refused : d.varTy Γ.env = none) :
    Typed.inferN n Γ (.ident T) = none := by
  cases n with
  | zero => rfl
  | succ n =>
    show Option.orElse none _ = _
    simp only [Option.orElse]
    split
    all_goals try (rename_i h; rw [hr] at h; cases h)
    all_goals first
      | rfl
      | (split
         · rename_i hv; rw [refused] at hv; cases hv
         · rfl)

omit [FreshNames] in
/-- **v1 refusal of `T.wrap(x)` and `T.unwrap(x)`**: where `T` resolves to one declaration with no
variable type (a UDVT), v1 types neither call: the argument is no `abi.decode` pair, `T` is not
the `abi` builtin, and the receiver `T` has no v1 type. -/
theorem conversion_v1_refused {Γ : Source.Ctx} {T f : String} {d : Source.Decl} (x : Syn .expr)
    (member : f = "wrap" ∨ f = "unwrap")
    (hr : Γ.resolve T = some (.decls [d])) (refused : d.varTy Γ.env = none) :
    Typed.infer Γ (.call (.member (.ident T) f) (.positional (.cons x .nil))) = none := by
  unfold Typed.infer
  generalize (Syn.call (.member (.ident T) f) (.positional (.cons x .nil))).nodes.length = n
  rcases member with rfl | rfl
  all_goals
    rw [Typed.inferN]
    conv => lhs; whnf
    cases hA : Source.TypedArgs.inferN n Γ (x.cons Syn.nil) with
    | none => rfl
    | some r =>
      conv => lhs; whnf
      split
      · rename_i h
        have ho : Source.AbiKind.ofMember "wrap" = none ∧ Source.AbiKind.ofMember "unwrap" = none :=
          ⟨rfl, rfl⟩
        dsimp only at h
        split at h
        · rename_i hk; first | rw [ho.1] at hk | rw [ho.2] at hk
          cases hk
        · cases h
      · show (Typed.inferN n Γ (.ident T) >>= _) = none
        rw [inferN_udvt_ident_none n hr refused]
        rfl

omit [FreshNames] in
/-- A UDVT declaration has no variable type. -/
theorem udvt_varTy_none (E : Source.Env) (name : String) (scope : Option String) (top : Bool)
    (el : Source.Elem) :
    Source.Decl.varTy E ⟨.udvt, name, scope, top, .udvt name el⟩ = none := by
  unfold Source.Decl.varTy
  split <;> simp_all

/-- `capture_wrap_v2` with its v1-refusal premise derived (`conversion_v1_refused`) and its
lookup read from the resolution of `T` at the declaration's context. -/
theorem capture_wrap_resolved
    (hr : (S.at L).resolve T = some (.decls [⟨.udvt, name, scope, top, .udvt name el⟩]))
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical) (plain : Semantics.lookupBy s C.enums = none)
    (spelled : CallSpellExt.ExprX Tb registry e (wrapE T a))
    (typed : inferTy (S.at L) (wrapE T a) = some τ)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨q, v⟩) (hw : widthIn C locals e = bits)
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    τ = .udvt ⟨scope, name⟩ ∧
    (∃ σ, inferTy (S.at L) a = some σ ∧
      σ.implicit S.isBase S.mapFree (el.ty .memory) = true) ∧
    memo1 = memo ∧ Outcome C e locals next out locals1 next1 ∧
    ConvSlot C S L (.userType ⟨T, []⟩) (wrapE T a) τ q bits canonical e locals out locals1 :=
  capture_wrap_v2 C (lookup_of_resolve S L T _ hr) spelling shape plain spelled
    (conversion_v1_refused a (.inl rfl) hr (udvt_varTy_none _ _ _ _ _)) typed ht hv hw run

/-- `capture_unwrap_v2` with its v1-refusal premise derived, as `capture_wrap_resolved`. -/
theorem capture_unwrap_resolved
    (hr : (S.at L).resolve T = some (.decls [⟨.udvt, name, scope, top, .udvt name el⟩]))
    (spelling : AtomSpelling s el) (shape : AtomModel el (.prim q) canonical) (plain : Semantics.lookupBy s C.enums = none)
    (spelled : CallSpellExt.ExprX Tb registry e (unwrapE T a))
    (typed : inferTy (S.at L) (unwrapE T a) = some τ)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨q, v⟩) (hw : widthIn C locals e = bits)
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    τ = el.ty .memory ∧ inferTy (S.at L) a = some (.udvt ⟨scope, name⟩) ∧
    memo1 = memo ∧ Outcome C e locals next out locals1 next1 ∧
    ConvSlot C S L (.elem el) (unwrapE T a) τ q bits canonical e locals out locals1 :=
  capture_unwrap_v2 C (lookup_of_resolve S L T _ hr) spelling shape plain spelled
    (conversion_v1_refused a (.inr rfl) hr (udvt_varTy_none _ _ _ _ _)) typed ht hv hw run

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
