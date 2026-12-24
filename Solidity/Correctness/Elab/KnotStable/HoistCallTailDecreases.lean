import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Preparation
import Solidity.Correctness.Elab.KnotStable.CallDecreases.Prefixes

/-! # Decreases of the generic call tail

`CallTailBelow` (`HoistConditional.lean`) holds at the scope-first rank
`ElabV3.weightedRank C p`, with the call's own rank as cutoff, for every knot,
reader, state and memo, once the potential `p` satisfies the inequalities
`CallTailBounds`. Those speak of raw syntax and scopes only.

The clauses of `CallTailBelow μ cutoff k f args sc st memo`, and what each needs:

* **conversion** (`Conversion.select` is `some`, one argument `a`): every
  request of hoisting `a` — `argument`;
* **struct literal** (`f` undeclared, a struct): the captures of the members
  under the source-order schedule — `structCapture` — then the allocation and
  the member writes, over the sources or the captures — `structWrite`;
* **function value through `callValueName`**: the base of a `.push()` receiver
  — `argument` — and the alias it leaves — `push`; the call a declared name
  redirects to — `redirect`; a memory result's captures, destination and
  dispatch — `dispatchCapture`, `dispatchTree`; a scalar result — `callRet`;
* **function value through a local name** (`f` undeclared, `fnTyOf?`): the same
  memory dispatch — `dispatchCapture`, `dispatchTree` — or `callRet`;
* **declared call** (also the refusing default): argument preparation —
  `argument`, `lateCopy` — then the result — `callRet`.

**The `.callRet` request.** A hoisted call requests a `.callRet` at its own
scope in the last three clauses, with `ctor = false`, so the scope component of
the rank is unchanged and only `p` can decrease: `CallTailBounds.callRet` asks
`p (.callRet f args' …) sc < p (.hoist (.call f args)) sc` for every prepared
`args'`. The `.callRet` potential of a call must stay strictly below its
`.hoist` potential, also after captures replaced arguments by names.

`R` relates an expression to what the knot may return for hoisting it. At
`R := ⊤` (`callTailBelow`) no premise on the knot remains. For a smaller `R`
(`callTailBelow_of_outputs`) the outputs of structural hoisting over the knot,
`(callBodyRec C k).hoist`, have to respect it.
`Examples/ElabTotal/HoistCallTailDecreases.lean` shows why a rank for the whole
elaborator needs the second form.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`: it
reduces one arm to inequalities that a later rank has to satisfy. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof HoistConditional ElabKnotLaws.CallArm
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}
  {p : Call → ElabScope → Nat}

/-- Below the call at its own scope. -/
private abbrev Below (C : Contract) (p : Call → ElabScope → Nat) (f : String)
    (args : List RawExpr) (sc : ElabScope) (i : Call) : Prop :=
  WellFoundedRelation.rel (ElabV3.weightedRank C p i sc)
    (ElabV3.weightedRank C p (.hoist (.call f args)) sc)

omit [FreshNames] in
private theorem stmt_below {f args sc s} (h : p (.stmt s) sc < p (.hoist (.call f args)) sc) :
    Below C p f args sc (.stmt s) := Prod.Lex.right _ h

omit [FreshNames] in
private theorem request_below (bounds : CallTailBounds C R p) {f args sc a i} (ha : a ∈ args)
    (r : Requests C R a i) : Below C p f args sc i := by
  have h := bounds.argument sc f args a i ha r
  clear ha
  induction r with
  | operand _ _ ih => exact ih h
  | _ => exact Prod.Lex.right _ h

variable {k : DecodeKnot C} {f : String} {args : List RawExpr} {sc : ElabScope}

private theorem hoist_below (bounds : CallTailBounds C R p)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    {a : RawExpr} (ha : a ∈ args) (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :
    WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) := by
  obtain ⟨hs, r⟩ := covered_reached (hoist_covered outputs a sc st memo) site reached
  rw [hs]
  exact request_below bounds ha r

omit [FreshNames] in
private theorem stmts_below (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (h : ∀ s ∈ ss, p (.stmt s) sc < p (.hoist (.call f args)) sc) :
    HoistEncodeConditional.StmtsBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k sc ss st memo := by
  induction ss generalizing st memo with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨stmt_below (h s List.mem_cons_self), fun _ st' memo' _ =>
      ih st' memo' fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

/-- **Struct clause**: member captures, then the allocation and the writes. -/
theorem struct_below (bounds : CallTailBounds C R p) (st : ECtx × Nat) (memo : CallMemo) :
    HoistStructConditional.Below C (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k sc f args st memo := by
  have final (values) (h : values = args ∨ ∃ ys : List String, values = ys.map .name) (st memo) :
      HoistStructConditional.FinalBelow C (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k sc f values st memo :=
    stmts_below _ _ _ fun s hs => bounds.structWrite sc f args values _ s h hs
  refine fun _ => ⟨fun _ n _ => ?_, fun _ => final args (.inl rfl) st memo⟩
  have fields (ms : List ((Name × Ty) × RawExpr)) (hm : ∀ m ∈ ms, m.2 ∈ args) (ys : List String)
      (st memo) : HoistStructConditional.FieldsBelow C (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k sc n
        (HoistStructConditional.FinalBelow C (ElabV3.weightedRank C p)
          (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k sc f)
        ms (ys.map .name) st memo := by
    induction ms generalizing ys st memo with
    | nil => exact final _ (.inr ⟨ys, rfl⟩) st memo
    | cons m ms ih =>
      refine ⟨stmt_below (bounds.structCapture sc f args m.2 n m.1 _ (hm m List.mem_cons_self)),
        fun _ st' memo' _ => ?_⟩
      rw [← ElabV3.StructLiterals.captured_append]
      exact ih (fun m h => hm m (List.mem_cons_of_mem _ h)) _ st' memo'
  exact fields _ (fun m h => (List.of_mem_zip h).2) [] st memo

/-- **Memory dispatch**: the captures and the destination, then the dispatch. -/
theorem memory_below (bounds : CallTailBounds C R p) {h : RawExpr} {rest : List RawExpr}
    (callee : Callee sc f args h rest) (ty : String) (st : ECtx × Nat) (memo : CallMemo) :
    CallDispatchConditional.MemoryDecrease C (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k sc h ty rest st memo := by
  intro d st₁ m₁ run
  obtain ⟨pre, tag, names, len, count, declared⟩ := memoryPrefix_out C ⟨_, _, _, _, run⟩
    (fun e => e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) (.inl rfl) (fun _ ha => .inr (.inl ha))
    fun z => .inr (.inr ⟨z, rfl⟩)
  refine ⟨statementsDecrease_of_mem (fun s hs => stmt_below ?_) _ _, fun _ st₂ m₂ _ =>
    statementsDecrease_of_mem (fun s hs => stmt_below ?_) _ _⟩
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, T, y, he, hs⟩ := pre s hs
      exact bounds.dispatchCapture sc f args h rest callee T y e s he
        (by rcases hs with rfl | rfl | rfl <;> simp)
    · cases List.mem_singleton.mp hs
      exact bounds.dispatchCapture sc f args h rest callee d.dstTy d.dst h _ (.inl rfl) (by simp)
  · cases List.mem_singleton.mp hs
    obtain ⟨ys, actuals⟩ : ∃ ys : List String, d.actuals = ys.map .name := by
      generalize d.actuals = as at names
      clear len
      induction as with
      | nil => exact ⟨[], rfl⟩
      | cons a as ih =>
        obtain ⟨y, rfl⟩ := names a List.mem_cons_self
        obtain ⟨ys, rfl⟩ := ih fun b hb => names b (List.mem_cons_of_mem _ hb)
        exact ⟨y :: ys, rfl⟩
    have := bounds.dispatchTree sc f args h rest callee d.tag d.dst
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert)
      ys d.cands tag (by simpa [actuals] using len) count declared (by split <;> simp)
    rw [← actuals] at this
    exact this

/-- **Declared call**: argument preparation, then the one `.callRet`. -/
theorem declared_below (bounds : CallTailBounds C R p)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (ordinary : (f == callValueName) = false) (st : ECtx × Nat) (memo : CallMemo)
    (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site) :
    WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) := by
  refine covered_reached (P := fun site => WellFoundedRelation.rel
    (ElabV3.weightedRank C p site.entry site.scope)
    (ElabV3.weightedRank C p (.hoist (.call f args)) sc)) ?_ site reached
  refine .bind (arguments_covered (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha st memo => (hoist_covered outputs a sc st memo).mono fun site ⟨hs, r⟩ => ?_)
    fun T y x st memo => stmt_below (bounds.lateCopy sc f args T y x)) fun v next nextMemo run => ?_
  · rw [hs]
    exact request_below bounds ha r
  · have prepared := prepared_of_outputs outputs _ f args _ _ _ _ _ _ run
    obtain ⟨sites, trace, shape⟩ :=
      HoistCallResult.declaredCallResult_trace C k f v.1 v.2 sc next nextMemo ordinary
    refine ⟨sites, trace, fun site hs => ?_⟩
    obtain ⟨scope, _, _, _, _, _, ⟨_, _, _, entry⟩ | ⟨_, _, _, entry⟩⟩ := shape site hs
    all_goals
      rw [scope, entry]
      exact Prod.Lex.right _ (bounds.callRet sc f args v.2 _ _ _ prepared)

/-- **Function value through the reserved name.** -/
theorem callValue_below (bounds : CallTailBounds C R p)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (st : ECtx × Nat) (memo : CallMemo) :
    CallValueBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call callValueName args)) sc) k args sc st memo where
  base b h site reached := by
    subst h
    obtain ⟨hs, r⟩ := covered_reached (hoist_covered outputs b sc st memo) site reached
    rw [hs]
    exact request_below bounds List.mem_cons_self (.operand (e := .field b "push") List.mem_cons_self r)
  push b out s m T q h run _ := by
    subst h
    exact stmt_below (bounds.push sc b out.2 _ _ (outputs b sc st memo out s m run))
  redirect g rest h declared := by
    subst h
    exact Prod.Lex.right _ (bounds.redirect sc g rest declared)
  memory h rest s m ty ps r ext e _ _ _ _ := memory_below bounds (.inl ⟨rfl, e⟩) ty s m
  scalar h rest s m ty ps r ext q n e _ _ _ _ _ := by
    subst e
    exact Prod.Lex.right _ (bounds.callRet sc _ _ _ _ _ _ fun _ h => .inl h)

/-- **Function value through a local name.** -/
theorem namedValue_below (bounds : CallTailBounds C R p)
    (undeclared : sc.funs.all (·.1 != f) = true) (ty : String) (st : ECtx × Nat) (memo : CallMemo) :
    NamedValueBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f ty args sc st memo where
  memory _ _ _ _ _ := memory_below bounds (.inr ⟨undeclared, rfl, rfl⟩) ty st memo
  scalar _ _ _ _ _ _ _ _ := Prod.Lex.right _ (bounds.callRet sc _ _ _ _ _ _ fun _ h => .inl h)

/-- **The call tail decreases** at any potential within `CallTailBounds`, for
every knot whose hoisted outputs respect `R`. -/
theorem callTailBelow_of_outputs (bounds : CallTailBounds C R p) (k : DecodeKnot C)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    CallTailBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have dispatch : DispatchBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
    unfold DispatchBelow
    split
    · rename_i h
      cases eq_of_beq h
      exact callValue_below bounds outputs st memo
    · rename_i h
      have declared := declared_below (args := args) (sc := sc) bounds outputs
        (Bool.eq_false_iff.mpr h) st memo
      split
      · rename_i undeclared
        split
        · exact namedValue_below bounds undeclared _ st memo
        · exact declared
      · exact declared
  unfold CallTailBelow
  split
  · rename_i selected
    unfold ConversionDispatchBelow
    rw [selected]
    rintro a rfl
    exact hoist_below bounds outputs List.mem_cons_self st memo
  · split
    · exact struct_below bounds st memo
    · exact dispatch

/-- **The call tail decreases for an arbitrary knot**, reader, state and memo,
when the inequalities hold for every hoisted output. -/
theorem callTailBelow (bounds : CallTailBounds C (fun _ _ => True) p) (k : DecodeKnot C)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    CallTailBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  callTailBelow_of_outputs bounds k (fun _ _ _ _ _ _ _ _ => trivial) f args sc st memo

/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.callTailBelow_of_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms callTailBelow_of_outputs
/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.callTailBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callTailBelow
end Solidity.ElabAgree.HoistCallTailDecreases
