import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.BoundsV2
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Bounds
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation

/-! # Decreases of the generic call tail, version 2

`callTailBelow_of_outputsV2`: `CallTailBelow` holds at `ElabV3.weightedRank C p`, with the
call's own rank as cutoff, for every knot whose hoisted outputs respect `R`, every reader,
state and memo, when `p` satisfies `CallTailBoundsV2 C R p`. Its conclusion is the statement
of the field `RankCompose.OpenRoutes.tail`, side conditions included. The potential takes
values in any type with a well-founded relation; no transitivity is used.
No potential within the bounds is given, and `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof HoistConditional HoistBuiltinDecreases
  ElabKnotLaws.CallArm
variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
  {k : DecodeKnot C} {f : String} {args : List RawExpr} {sc : ElabScope}

local notation "rank" => ElabV3.weightedRank C p
/-- The rank of the call itself; the lemmas on one route name its parts alike. -/
local notation "own" => ElabV3.weightedRank C p (Call.hoist (RawExpr.call f args)) sc

private theorem request_belowV2 {e a : RawExpr} {i : Call} (r : Requests C R a i)
    (h : WellFoundedRelation.rel (p i sc) (p (.hoist e) sc)) : LowerV2 C p e sc i sc := by
  induction r with
  | operand _ _ ih => exact ih h
  | _ => exact Prod.Lex.right _ h

private theorem stmtsBelow_of_memV2 {e : RawExpr} (ss : List RawStmt) (st : ECtx × Nat)
    (memo : CallMemo) (h : ∀ s ∈ ss, LowerV2 C p e sc (.stmt s) sc) :
    HoistEncodeConditional.StmtsBelow rank (rank (.hoist e) sc) k sc ss st memo := by
  induction ss generalizing st memo with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨h s List.mem_cons_self, fun _ st' memo' _ =>
      ih st' memo' fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

variable [FreshNames]

/-- The sites of hoisting `a` lie below the call when its requests do. -/
private theorem hoist_belowV2
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2)) {e a : RawExpr}
    (low : ∀ i, Requests C R a i → WellFoundedRelation.rel (p i sc) (p (.hoist e) sc))
    (st : ECtx × Nat) (memo : CallMemo) : Covered C k (fun K => (callBodyRec C K).hoist a) sc st memo
      fun site => LowerV2 C p e sc site.entry site.scope :=
  (hoist_covered outputs a sc st memo).mono fun site ⟨hs, r⟩ => by
    rw [hs]; exact request_belowV2 r (low _ r)

/-- **Struct clause**: member captures, then the allocation and the writes. -/
theorem struct_belowV2 (bounds : CallTailBoundsV2 C R p) (enters : Enters sc f args)
    (unselected : Conversion.select C sc f args = none)
    (struct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = true)
    (st : ECtx × Nat) (memo : CallMemo) :
    HoistStructConditional.Below C rank own k sc f args st memo := by
  intro arity
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at struct
  have lit : Literal C sc f args := ⟨enters, unselected, struct.1, struct.2, eq_of_beq arity⟩
  have final (values) (h) (st memo) :
      HoistStructConditional.FinalBelow C rank own k sc f values st memo :=
    stmtsBelow_of_memV2 _ _ _ fun s hs =>
      lowerV2_stmt (bounds.structWrite sc f args values _ s lit h hs)
  refine ⟨fun left n name => ?_, fun right => final args (.inl ⟨right, rfl⟩) st memo⟩
  have fields (ms : List ((Name × Ty) × RawExpr)) (hm : ∀ m ∈ ms, m ∈ (C.structFields f).zip args)
      (ys : List String) (st memo) : HoistStructConditional.FieldsBelow C rank own k sc n
        (HoistStructConditional.FinalBelow C rank own k sc f)
        ms (ys.map .name) st memo := by
    induction ms generalizing ys st memo with
    | nil => exact final _ (.inr ⟨left, ys, rfl⟩) st memo
    | cons m ms ih =>
      refine ⟨lowerV2_stmt (bounds.structCapture sc f args m n _ lit left name
        (hm m List.mem_cons_self)), fun _ st' memo' _ => ?_⟩
      rw [← ElabV3.StructLiterals.captured_append]
      exact ih (fun m h => hm m (List.mem_cons_of_mem _ h)) _ st' memo'
  exact fields _ (fun _ h => h) [] st memo

/-- **Memory dispatch**: the captures and the destination, then the dispatch. -/
theorem memory_belowV2 (bounds : CallTailBoundsV2 C R p) {h : RawExpr} {rest : List RawExpr}
    (value : ValueCall C sc f args h rest) (ty : String) (st : ECtx × Nat) (memo : CallMemo) :
    CallDispatchConditional.MemoryDecrease C rank own k sc h ty rest st memo := by
  intro d st₁ m₁ run
  obtain ⟨pre, tag, names, len, count, declared⟩ := memoryPrefix_out C ⟨_, _, _, _, run⟩
    (fun e => e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) (.inl rfl) (fun _ ha => .inr (.inl ha))
    fun z => .inr (.inr ⟨z, rfl⟩)
  refine ⟨statementsDecrease_of_mem (fun s hs => lowerV2_stmt ?_) _ _, fun _ st₂ m₂ _ =>
    statementsDecrease_of_mem (fun s hs => lowerV2_stmt ?_) _ _⟩
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, T, y, he, hs⟩ := pre s hs
      exact bounds.dispatchCapture sc f args h rest value T y e s he
        (by rcases hs with rfl | rfl | rfl <;> simp)
    · cases List.mem_singleton.mp hs
      exact bounds.dispatchCapture sc f args h rest value d.dstTy d.dst h _ (.inl rfl) (by simp)
  · cases List.mem_singleton.mp hs
    obtain ⟨ys, actuals⟩ : ∃ ys : List String, d.actuals = ys.map .name :=
      ⟨d.actuals.map fun | .name y => y | _ => "", by
        rw [List.map_map]
        exact (List.map_id _).symm.trans (List.map_congr_left fun a ha => by
          obtain ⟨y, rfl⟩ := names a ha; rfl)⟩
    rw [MemoryDispatchInput.dispatch, actuals]
    exact bounds.dispatchTree sc f args h rest value d.tag d.dst _ ys d.cands tag
      (by simpa [actuals] using len) count declared (by split <;> simp [panicRevert])

/-- **Declared call**: argument preparation, then the one `.callRet`. -/
theorem declared_belowV2 (bounds : CallTailBoundsV2 C R p)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName) (st : ECtx × Nat)
    (memo : CallMemo) (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site) :
    LowerV2 C p (.call f args) sc site.entry site.scope := by
  refine covered_reached (P := fun site => LowerV2 C p (.call f args) sc site.entry site.scope)
    ?_ site reached
  refine .bind (arguments_coveredV2 (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha => hoist_belowV2 outputs fun i => bounds.argument sc f args a i call ordinary ha)
    fun known T y x st memo => lowerV2_stmt (bounds.lateCopy sc f args T y x call ordinary known))
    fun v next nextMemo run => ?_
  have prepared := prepared_of_outputs outputs _ f args _ _ _ _ _ _ run
  have length := prepared_length _ _ f args _ _ _ _ _ _ run
  obtain ⟨sites, trace, shape⟩ := HoistCallResult.declaredCallResult_trace C k f v.1 v.2 sc
    next nextMemo (beq_eq_false_iff_ne.mpr ordinary)
  refine ⟨sites, trace, fun site hs => ?_⟩
  obtain ⟨scope, _, _, _, _, found, ⟨_, _, _, entry⟩ | ⟨_, _, _, entry⟩⟩ := shape site hs
  all_goals
    rw [scope, entry]
    exact Prod.Lex.right _ (bounds.declaredResult sc f args v.2 _ _ _ call ordinary
      (List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩)
      prepared length (by simp))

/-- **Function value through the reserved name.** -/
theorem callValue_belowV2 (bounds : CallTailBoundsV2 C R p)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (call : Dispatched C sc callValueName args) (st : ECtx × Nat) (memo : CallMemo) :
    CallValueBelow rank (rank (.hoist (.call callValueName args)) sc) k args sc st memo where
  base := by
    rintro b rfl
    exact covered_reached (hoist_belowV2 outputs (bounds.base sc b · call) st memo)
  push := by
    rintro b out s m T q rfl run _
    exact lowerV2_stmt (bounds.push sc b out.2 _ _ call (outputs b sc st memo out s m run))
  redirect := by rintro g rest rfl declared; exact Prod.Lex.right _ (bounds.redirect sc g rest call declared)
  memory h rest s m ty ps r ext e reached _ _ _ :=
    memory_belowV2 bounds ⟨call, .inl ⟨rfl, e⟩, reached.2⟩ ty s m
  scalar := by
    rintro h rest s m ty ps r ext q n rfl reached _ _ _ _
    exact Prod.Lex.right _ (bounds.valueResult sc _ _ h rest _ _ ⟨call, .inl ⟨rfl, rfl⟩, reached.2⟩)

/-- **Function value through a local name.** -/
theorem namedValue_belowV2 (bounds : CallTailBoundsV2 C R p) (call : Dispatched C sc f args)
    (undeclared : sc.funs.all (·.1 != f) = true) (ty : String) (st : ECtx × Nat) (memo : CallMemo) :
    NamedValueBelow rank own k f ty args sc st memo :=
  have value : ValueCall C sc f args (.name f) args :=
    ⟨call, .inr ⟨undeclared, rfl, rfl⟩, by
      rintro _ ⟨⟩; exact List.any_eq_false.mpr fun d hd => by simpa using List.all_eq_true.mp undeclared d hd⟩
  { memory := fun _ _ _ _ _ => memory_belowV2 bounds value ty st memo
    scalar := fun _ _ _ _ _ _ _ _ => Prod.Lex.right _ (bounds.valueResult sc _ _ _ _ _ _ value) }

/-- **The call tail decreases** at any potential within `CallTailBoundsV2`, for every knot
whose hoisted outputs respect `R`: the statement of `RankCompose.OpenRoutes.tail`. -/
theorem callTailBelow_of_outputsV2 (bounds : CallTailBoundsV2 C R p) (k : DecodeKnot C)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2)) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  intro f args sc st memo generic literal later
  have enters : Enters sc f args := ⟨generic, literal, later⟩
  unfold CallTailBelow
  cases selected : Conversion.select C sc f args with
  | some arm =>
    dsimp only [ConversionDispatchBelow]
    rw [selected]
    rintro a rfl
    exact covered_reached (hoist_belowV2 outputs
      (fun i => bounds.conversion sc f a i enters (by rw [selected]; rfl)) st memo)
  | none =>
    dsimp only [DispatchBelow]
    split
    · exact struct_belowV2 bounds enters selected ‹_› st memo
    next plain =>
    have call : Dispatched C sc f args := ⟨enters, selected, Bool.eq_false_iff.mpr plain⟩
    split
    next h => cases eq_of_beq h; exact callValue_belowV2 bounds outputs call st memo
    next h =>
    have declared := declared_belowV2 bounds outputs call (fun e => h (beq_iff_eq.mpr e)) st memo
    split
    · split
      · exact namedValue_belowV2 bounds call ‹_› _ st memo
      · exact declared
    · exact declared

/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.callTailBelow_of_outputsV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callTailBelow_of_outputsV2
end Solidity.ElabAgree.HoistCallTailDecreases
