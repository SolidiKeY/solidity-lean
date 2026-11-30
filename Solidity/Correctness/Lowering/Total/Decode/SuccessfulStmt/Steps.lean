import Solidity.Source.Infer

/-! One-step equations for Source statement inference. Recursive successes are
explicit hypotheses at the exact fuel and local context used by the procedure.
These facts do not assert producer completeness. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
open Source

variable {C : Ctx} {k : SCtx} {n : Nat} {L L₁ L₂ : List (String × STy)}

theorem inferN_simple {i : Syn .simple} {d : StmtD C (k := k) L (.simpleStmt i) L₁}
    (h : StmtD.inferSimple C L i = some ⟨L₁, d⟩) :
    StmtD.inferN (n + 1) C L (.simpleStmt i) = some ⟨L₁, d⟩ := h

theorem inferSimple_placeholder (hm : C.inModifier = true) :
    StmtD.inferSimple C (k := k) L (.exprStmt (.ident "_")) =
      some ⟨L, .placeholder hm⟩ := by
  simp [StmtD.inferSimple, hm]

theorem inferSimple_expr {e : Syn .expr} {τ : STy} {d : Typed (C.at L) e τ}
    (h : Typed.infer (C.at L) e = some ⟨τ, d⟩)
    (hu : (C.inModifier && e.isUnderscore) = false) :
    StmtD.inferSimple C (k := k) L (.exprStmt e) = some ⟨L, .expr d hu⟩ := by
  cases e <;> simp_all [StmtD.inferSimple, Syn.isUnderscore]
  split <;> try simp_all
  split <;> simp_all
  subst_vars
  change (C.inModifier && true) = false at hu
  have hm : C.inModifier = true := by assumption
  rw [hm] at hu
  cases hu

theorem inferSimple_decl {t : Syn .typeName} {l : Option DataLoc} {x : String} {τ : STy}
    (ht : t.ty C.env C.scope (l.getD .memory) = some τ)
    (hl : locOK τ l false = true) :
    StmtD.inferSimple C (k := k) L (.declVar (.varDecl t l x) .none) =
      some ⟨(x, τ) :: L, .declVar ht hl⟩ := by
  simp only [StmtD.inferSimple]
  split
  · rename_i value hv
    have eq := Option.some.inj (hv.symm.trans ht)
    subst value
    simp_all
  · simp_all

theorem inferSimple_declInit {t : Syn .typeName} {l : Option DataLoc} {x : String}
    {e : Syn .expr} {τ σ : STy} {d : Typed (C.at L) e σ}
    (ht : t.ty C.env C.scope (l.getD .memory) = some τ)
    (hl : locOK τ l true = true) (he : Typed.infer (C.at L) e = some ⟨σ, d⟩)
    (hi : σ.implicit C.isBase C.mapFree τ = true) :
    StmtD.inferSimple C (k := k) L (.declVar (.varDecl t l x) (.some e)) =
      some ⟨(x, τ) :: L, .declInit ht hl d hi⟩ := by
  simp only [StmtD.inferSimple]
  split
  · rename_i value hv
    have eq := Option.some.inj (hv.symm.trans ht)
    subst value
    simp_all
  · simp_all

theorem inferSimple_declTuple {h : Nat} {v : Syn .varDecl}
    {vs : Syn (.list (.opt .varDecl))} {e : Syn .expr}
    {slots : List (Option (String × STy))} {σs : List STy}
    {d : Typed (C.at L) e (.tuple σs)}
    (hs : C.tupleSlots h v vs = some slots)
    (he : Typed.infer (C.at L) e = some ⟨.tuple σs, d⟩)
    (hf : slotsFit C.isBase C.mapFree (slots.map (Option.map Prod.snd)) σs = true) :
    StmtD.inferSimple C (k := k) L (.declTuple h v vs e) =
      some ⟨pushSlots slots L, .declTuple hs d hf⟩ := by
  simp only [StmtD.inferSimple]
  split
  · rename_i value hv
    have eq := Option.some.inj (hv.symm.trans hs)
    subst value
    simp_all
  · simp_all

theorem inferN_block {b : Syn (.list (.item k))} {d : ItemsD C L b L₁}
    (h : ItemsD.inferN n C L b = some ⟨L₁, d⟩) :
    StmtD.inferN (n + 1) C L (.blockStmt (.block b)) = some ⟨L, .block d⟩ := by
  simp [StmtD.inferN, h]

theorem inferN_ifThen {c : Syn .expr} {s : Syn (.stmt k)}
    {dc : Typed (C.at L) c .bool} {ds : StmtD C L s L₁}
    (hc : Typed.infer (C.at L) c = some ⟨.bool, dc⟩) (hd : s.isDecl = false)
    (hs : StmtD.inferN n C L s = some ⟨L₁, ds⟩) :
    StmtD.inferN (n + 1) C L (.ifStmt c s .none) = some ⟨L, .ifThen dc hd ds⟩ := by
  simp [StmtD.inferN, hc, hd, hs]

theorem inferN_ifElse {c : Syn .expr} {s t : Syn (.stmt k)}
    {dc : Typed (C.at L) c .bool} {ds : StmtD C L s L₁} {dt : StmtD C L t L₂}
    (hc : Typed.infer (C.at L) c = some ⟨.bool, dc⟩)
    (hd : s.isDecl = false) (ht : t.isDecl = false)
    (hs : StmtD.inferN n C L s = some ⟨L₁, ds⟩)
    (he : StmtD.inferN n C L t = some ⟨L₂, dt⟩) :
    StmtD.inferN (n + 1) C L (.ifStmt c s (.some t)) =
      some ⟨L, .ifElse dc hd ht ds dt⟩ := by
  simp [StmtD.inferN, hc, hd, ht, hs, he]

theorem inferN_while {l u : Bool} {c : Syn .expr} {s : Syn (.stmt ⟨true, u⟩)}
    {dc : Typed (C.at L) c .bool} {ds : StmtD C L s L₁}
    (hc : Typed.infer (C.at L) c = some ⟨.bool, dc⟩) (hd : s.isDecl = false)
    (hs : StmtD.inferN n C L s = some ⟨L₁, ds⟩) :
    StmtD.inferN (n + 1) C (k := ⟨l, u⟩) L (.whileStmt c s) =
      some ⟨L, .whileLoop dc hd ds⟩ := by
  simp [StmtD.inferN, hc, hd, hs]

theorem inferN_doWhile {l u : Bool} {c : Syn .expr} {s : Syn (.stmt ⟨true, u⟩)}
    {dc : Typed (C.at L) c .bool} {ds : StmtD C L s L₁}
    (hc : Typed.infer (C.at L) c = some ⟨.bool, dc⟩) (hd : s.isDecl = false)
    (hs : StmtD.inferN n C L s = some ⟨L₁, ds⟩) :
    StmtD.inferN (n + 1) C (k := ⟨l, u⟩) L (.doWhile s c) =
      some ⟨L, .doWhile hd ds dc⟩ := by
  simp [StmtD.inferN, hc, hd, hs]

theorem inferOptCond_none : OptCond.infer (C.at L) .none = some .none := rfl

theorem inferOptCond_some {e : Syn .expr} {d : Typed (C.at L) e .bool}
    (h : Typed.infer (C.at L) e = some ⟨.bool, d⟩) :
    OptCond.infer (C.at L) (.some e) = some (.some d) := by
  simp [OptCond.infer, h]

theorem inferOptExpr_none : OptExpr.infer (C.at L) .none = some .none := rfl

theorem inferOptExpr_some {e : Syn .expr} {τ : STy} {d : Typed (C.at L) e τ}
    (h : Typed.infer (C.at L) e = some ⟨τ, d⟩) :
    OptExpr.infer (C.at L) (.some e) = some (.some d) := by
  simp [OptExpr.infer, h]

theorem inferN_for {l u : Bool} {c post : Syn (.opt .expr)}
    {s : Syn (.stmt ⟨true, u⟩)} {dc : OptCond (C.at L) c} {dp : OptExpr (C.at L) post}
    {ds : StmtD C L s L₁} (hc : OptCond.infer (C.at L) c = some dc)
    (hp : OptExpr.infer (C.at L) post = some dp) (hd : s.isDecl = false)
    (hs : StmtD.inferN n C L s = some ⟨L₁, ds⟩) :
    StmtD.inferN (n + 1) C (k := ⟨l, u⟩) L (.forStmt .none c post s) =
      some ⟨L, .forLoop dc dp hd ds⟩ := by
  simp [StmtD.inferN, hc, hp, hd, hs]

theorem inferN_forInit {l u : Bool} {i : Syn .simple} {c post : Syn (.opt .expr)}
    {s : Syn (.stmt ⟨true, u⟩)} {di : StmtD C (k := ⟨true, u⟩) L (.simpleStmt i) L₁}
    {dc : OptCond (C.at L₁) c} {dp : OptExpr (C.at L₁) post} {ds : StmtD C L₁ s L₂}
    (hi : StmtD.inferSimple C L i = some ⟨L₁, di⟩)
    (hc : OptCond.infer (C.at L₁) c = some dc)
    (hp : OptExpr.infer (C.at L₁) post = some dp) (hd : s.isDecl = false)
    (hs : StmtD.inferN n C L₁ s = some ⟨L₂, ds⟩) :
    StmtD.inferN (n + 1) C (k := ⟨l, u⟩) L (.forStmt (.some i) c post s) =
      some ⟨L, .forInit di dc dp hd ds⟩ := by
  simp [StmtD.inferN, hi, hc, hp, hd, hs]

theorem inferN_break {u : Bool} :
    StmtD.inferN (n + 1) C (k := ⟨true, u⟩) L .breakStmt = some ⟨L, .brk⟩ := rfl

theorem inferN_continue {u : Bool} :
    StmtD.inferN (n + 1) C (k := ⟨true, u⟩) L .continueStmt = some ⟨L, .cont⟩ := rfl

theorem inferN_return (hr : C.rets = []) :
    StmtD.inferN (n + 1) C (k := k) L (.returnStmt .none) = some ⟨L, .ret hr⟩ := by
  unfold StmtD.inferN
  split <;> simp_all

theorem inferN_returnExpr {e : Syn .expr} {d : StmtD C (k := k) L (.returnStmt (.some e)) L}
    (h : StmtD.inferReturn C L e = some ⟨L, d⟩) :
    StmtD.inferN (n + 1) C L (.returnStmt (.some e)) = some ⟨L, d⟩ := h

theorem inferSingle {e : Syn .expr} {τ σ : STy} {d : Typed (C.at L) e σ}
    (hr : C.rets = [τ]) (he : Typed.infer (C.at L) e = some ⟨σ, d⟩)
    (hi : σ.implicit C.isBase C.mapFree τ = true) :
    StmtD.inferSingle C (k := k) L e = some ⟨L, .retVal hr d hi⟩ := by
  simp only [StmtD.inferSingle]
  split
  · rename_i value hv
    have eq : τ = value := by simpa [hr] using hv
    subst value
    simp [he, hi]
  · simp_all

/-- All return shapes except the tuple-priority branch use scalar inference. -/
theorem inferReturn_single {e : Syn .expr}
    {d : StmtD C (k := k) L (.returnStmt (.some e)) L}
    (hne : ∀ a es, e ≠ .tuple (.some a) es)
    (hs : StmtD.inferSingle C L e = some ⟨L, d⟩) :
    StmtD.inferReturn C L e = some ⟨L, d⟩ := by
  cases e <;> try exact hs
  rename_i head tail
  cases head with
  | none => exact hs
  | some a => exact False.elim (hne a tail rfl)

/-- An empty slot inference falls back to scalar inference of the whole tuple. -/
theorem inferReturn_tupleEmpty {e : Syn .expr} {es : Syn (.list (.opt .expr))}
    {σ : STy} {de : Typed (C.at L) e σ} {ds : TypedSlots (C.at L) es []}
    {d : StmtD C (k := k) L (.returnStmt (.some (.tuple (.some e) es))) L}
    (he : Typed.infer (C.at L) e = some ⟨σ, de⟩)
    (ht : TypedSlots.infer (C.at L) es = some ⟨[], ds⟩)
    (hs : StmtD.inferSingle C L (.tuple (.some e) es) = some ⟨L, d⟩) :
    StmtD.inferReturn C L (.tuple (.some e) es) = some ⟨L, d⟩ := by
  simp [StmtD.inferReturn, he, ht, hs]

/-- Failed tuple argument fitting retains Source's scalar fallback. -/
theorem inferReturn_tupleFallback {e : Syn .expr} {es : Syn (.list (.opt .expr))}
    {σ σ' : STy} {σs : List STy} {de : Typed (C.at L) e σ}
    {ds : TypedSlots (C.at L) es (σ' :: σs)}
    {d : StmtD C (k := k) L (.returnStmt (.some (.tuple (.some e) es))) L}
    (he : Typed.infer (C.at L) e = some ⟨σ, de⟩)
    (ht : TypedSlots.infer (C.at L) es = some ⟨σ' :: σs, ds⟩)
    (hf : argsFit C.isBase C.mapFree (σ :: σ' :: σs) C.rets = false)
    (hs : StmtD.inferSingle C L (.tuple (.some e) es) = some ⟨L, d⟩) :
    StmtD.inferReturn C L (.tuple (.some e) es) = some ⟨L, d⟩ := by
  simp [StmtD.inferReturn, he, ht, hf, hs]

theorem inferReturn_tuple {e : Syn .expr} {es : Syn (.list (.opt .expr))}
    {σ σ' : STy} {σs : List STy} {d : Typed (C.at L) e σ}
    {ds : TypedSlots (C.at L) es (σ' :: σs)}
    (he : Typed.infer (C.at L) e = some ⟨σ, d⟩)
    (hs : TypedSlots.infer (C.at L) es = some ⟨σ' :: σs, ds⟩)
    (hf : argsFit C.isBase C.mapFree (σ :: σ' :: σs) C.rets = true) :
    StmtD.inferReturn C (k := k) L (.tuple (.some e) es) =
      some ⟨L, .retTuple d ds (List.cons_ne_nil σ' σs) hf⟩ := by
  simp [StmtD.inferReturn, he, hs, hf]

theorem inferItems_nil :
    ItemsD.inferN (n + 1) C (k := k) L .nil = some ⟨L, .nil⟩ := rfl

theorem inferItems_stmt {s : Syn (.stmt k)} {rest : Syn (.list (.item k))}
    {ds : StmtD C L s L₁} {dr : ItemsD C L₁ rest L₂}
    (hs : StmtD.inferN n C L s = some ⟨L₁, ds⟩)
    (hr : ItemsD.inferN n C L₁ rest = some ⟨L₂, dr⟩) :
    ItemsD.inferN (n + 1) C L (.cons (.stmtItem s) rest) = some ⟨L₂, .stmt ds dr⟩ := by
  simp [ItemsD.inferN, hs, hr]

theorem inferItems_unchecked {l : Bool} {b : Syn (.list (.item ⟨l, true⟩))}
    {rest : Syn (.list (.item ⟨l, false⟩))} {db : ItemsD C L b L₁} {dr : ItemsD C L rest L₂}
    (hb : ItemsD.inferN n C L b = some ⟨L₁, db⟩)
    (hr : ItemsD.inferN n C L rest = some ⟨L₂, dr⟩) :
    ItemsD.inferN (n + 1) C L (.cons (.uncheckedItem (.block b)) rest) =
      some ⟨L₂, .unchecked db dr⟩ := by
  simp [ItemsD.inferN, hb, hr]

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
