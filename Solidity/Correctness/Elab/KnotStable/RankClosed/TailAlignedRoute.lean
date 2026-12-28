import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDeclaredReached
import Solidity.Correctness.Elab.KnotStable.RankCompose

/-! # The whole call tail from bounds on aligned declared results

`CallTailBoundsV2.declaredResult` ranges over every `args'` with `Prepared R args args'`, which may
hold one argument twice; `TailCodings.declaredResult_raised` shows that a count of calls rises there.
Production prepares position by position (`TailCodings.aligned_of_outputs`). Here:

* `AlignedTailBounds C R p`: the inequalities of `CallTailBoundsV2 C R p`, with `Aligned R args args'`
  as a further premise of `declaredResult` (`alignedTailBounds_iff`). `CallTailBoundsV2` implies it
  (`AlignedTailBounds.of_boundsV2`).
* `alignedCallTailBelow`: the statement of `RankCompose.OpenRoutes.tail` from these bounds, for every
  knot whose hoisted outputs respect `R` (the hypothesis `outputs`).
* `lexAlignedCallTailBelow`: the same at a pair `(g, p)`, when at each request `g` drops, or `g` is
  equal and `p` drops. The type of `g` is any with a well-founded relation, so also a pair.
* `steadyAlignedCallTailBelow`: the case in which `p` meets the bounds alone and `g` drops or stays
  equal at each request.

No potential, leading component or charge is chosen here, `outputs` is proved for no knot, and
`Solidity.Goals.elabKernelTotal` is not proved. The step `et3r-rank-open-discharge` is to discharge
the inequalities at the final rank, from `TailCodings.lean` and the any-charge payment files for the
tail, and `outputs` at the measured knot. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailAlignedRoute
open Semantics ElabV2 CallArm ElabAgree ElabAgree.HoistCallTailDecreases ElabAgree.HoistConditional
  ElabAgree.HoistBuiltinDecreases ElabControlProof HoistSlice TailCodings TailLexLift

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {f : String}
  {args : List RawExpr} {i : Call} {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
  {g : Call → ElabScope → α} {p : Call → ElabScope → β} {k : DecodeKnot C}

/-! ## The bounds -/

/-- If `i` asks for the result of a call, its arguments prepare `args` position by position.
Every other request satisfies this. -/
def Placed (R : RawExpr → RawExpr → Prop) (args : List RawExpr) : Call → Prop
  | .callRet _ args' .. => Aligned R args args'
  | _ => True

theorem aligned_refl : ∀ args, Aligned R args args
  | [] => .nil
  | _ :: args => .cons (.inl rfl) (aligned_refl args)

/-- **The inequalities of the call tail, for aligned arguments**: one per request that
`CallTailBoundsV2` bounds (`TailLexLift.TailRequest`), under the guards of its clause, where the
arguments of a result call are also `Aligned`. This restricts `declaredResult` alone: `valueResult`
keeps the source arguments, and no other clause requests a result. The step
`et3r-rank-open-discharge` is to prove these inequalities at the final rank, from `TailCodings.lean`
and the any-charge payment files for the tail. -/
def AlignedTailBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → β) : Prop :=
  ∀ sc f args i, TailRequest C R sc f args i → Placed R args i → Lowers p sc f args i

/-- **The landed bounds imply the aligned ones.** -/
theorem AlignedTailBounds.of_boundsV2 (b : CallTailBoundsV2 C R p) : AlignedTailBounds C R p :=
  fun sc f args i r _ => boundsV2_iff_requests.mp b sc f args i r

/-- Hoisting an argument requests no result call. -/
theorem requests_no_result {a : RawExpr} {args' res w targets ctor resNew selfFrame} :
    ¬ Requests C R a (.callRet f args' res w targets ctor resNew selfFrame) := by
  intro r
  generalize same : Call.callRet .. = i at r
  induction r with
  | operand _ _ ih => exact ih same
  | _ => cases same

/-- So alignment asks nothing of the requests of an argument. -/
theorem requests_placed {a : RawExpr} (r : Requests C R a i) (args : List RawExpr) :
    Placed R args i := by
  cases i with
  | callRet => exact (requests_no_result r).elim
  | _ => trivial

/-- **What the aligned bounds ask**: the clause `declaredResult` of `CallTailBoundsV2` with the
premise `Aligned R args args'` added, and every other request without a new premise. -/
theorem alignedTailBounds_iff : AlignedTailBounds C R p ↔
    (∀ sc f args args' res w resNew, Dispatched C sc f args → f ≠ callValueName →
      sc.funs.any (·.1 == f) = true → Prepared R args args' → args'.length ≤ args.length →
      (res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) →
      Aligned R args args' →
      Lowers p sc f args (.callRet f args' res w false false resNew false)) ∧
    ∀ sc f args i, TailRequest C R sc f args i →
      (∀ args' res w resNew, i = .callRet f args' res w false false resNew false →
        f = callValueName ∨ sc.funs.any (·.1 == f) = false) →
      Lowers p sc f args i where
  mp b := by
    refine ⟨fun _ _ _ _ _ _ _ d n k a l s h => b _ _ _ _ (.declaredResult d n k a l s) h,
      fun sc f args i r other => b _ _ _ _ r ?_⟩
    cases r with
    | declaredResult d n k => exact absurd k (by simp [(other _ _ _ _ rfl).resolve_left n])
    | valueResult => exact aligned_refl _
    | conversion _ _ r | argument _ _ _ r | base _ r => exact requests_placed r _
    | _ => trivial
  mpr b sc f args i r placed := by
    by_cases other : ∀ args' res w resNew, i = .callRet f args' res w false false resNew false →
        f = callValueName ∨ sc.funs.any (·.1 == f) = false
    · exact b.2 _ _ _ _ r other
    cases r with
    | declaredResult d n k a l s => exact b.1 _ _ _ _ _ _ _ d n k a l s placed
    | valueResult x w v =>
      refine absurd (fun _ _ _ _ _ => ?_) other
      exact v.callee.imp And.left fun h => List.any_eq_false.mpr fun d hd => by
        simpa using List.all_eq_true.mp h.1 d hd
    | conversion _ _ r | argument _ _ _ r | base _ r =>
      exact absurd (fun _ _ _ _ e => (requests_no_result (e ▸ r)).elim) other
    | _ => exact absurd (fun _ _ _ _ e => nomatch e) other

/-! ## Arms taken from the landed route

The struct and memory arms request statements alone. The landed lemmas prove them from
`CallTailBoundsV2`, which the aligned bounds give at the pair `(statementLead, p)`: there every
result call drops. At a statement that pair lowers only if `p` does. -/

/-- Lower at a result call than at any other request. -/
private def statementLead (i : Call) (_ : ElabScope) : Nat :=
  match i with
  | .callRet .. => 0
  | _ => 1

private theorem AlignedTailBounds.lead (b : AlignedTailBounds C R p) :
    CallTailBoundsV2 C R (pair statementLead p) :=
  boundsV2_iff_requests.mpr fun sc f args i r => pays_iff.mp <| by
    cases i with
    | callRet => exact .inl Nat.zero_lt_one
    | _ => exact .inr ⟨rfl, b sc f args _ r trivial⟩

/-- Below a call at a pair whose first component does not drop, the second one does. -/
private theorem lower_second {e : RawExpr} {sc' : ElabScope}
    (keep : ¬ WellFoundedRelation.rel (g i sc') (g (.hoist e) sc))
    (h : LowerV2 C (pair g p) e sc i sc') : LowerV2 C p e sc i sc' :=
  Prod.lex_def.mpr <| (Prod.lex_def.mp h).imp_right fun ⟨same, h⟩ =>
    ⟨same, ((Prod.lex_def.mp h).resolve_left keep).2⟩

private theorem lower_statement {e : RawExpr} (s : RawStmt)
    (h : LowerV2 C (pair statementLead p) e sc (.stmt s) sc) : LowerV2 C p e sc (.stmt s) sc :=
  lower_second (Nat.lt_irrefl 1) h

section Transport
variable {μ : Call → ElabScope → α} {ν : Call → ElabScope → β} {a : α} {b : β}
  (low : ∀ s, WellFoundedRelation.rel (μ (.stmt s) sc) a →
    WellFoundedRelation.rel (ν (.stmt s) sc) b)
include low

private theorem stmtsBelow_mono (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (h : HoistEncodeConditional.StmtsBelow μ a k sc ss st memo) :
    HoistEncodeConditional.StmtsBelow ν b k sc ss st memo := by
  induction ss generalizing st memo with
  | nil => trivial
  | cons s ss ih => exact ⟨low s h.1, fun P st' memo' run => ih _ _ (h.2 P st' memo' run)⟩

private theorem statementsDecrease_mono (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (h : CallDispatchConditional.StatementsDecrease C μ a k sc ss st memo) :
    CallDispatchConditional.StatementsDecrease C ν b k sc ss st memo := by
  induction ss generalizing st memo with
  | nil => trivial
  | cons s ss ih => exact ⟨low s h.1, fun P st' memo' run => ih _ _ (h.2 P st' memo' run)⟩

variable [FreshNames]

private theorem struct_mono {st : ECtx × Nat} {memo : CallMemo}
    (h : HoistStructConditional.Below C μ a k sc f args st memo) :
    HoistStructConditional.Below C ν b k sc f args st memo := by
  refine fun arity => ⟨fun left n name => ?_, fun right =>
    stmtsBelow_mono low _ _ _ ((h arity).2 right)⟩
  have fields := (h arity).1 left n name
  clear h
  generalize (C.structFields f).zip args = ms at fields ⊢
  generalize ([] : List RawExpr) = values at fields ⊢
  induction ms generalizing values st memo with
  | nil => exact stmtsBelow_mono low _ _ _ fields
  | cons m ms ih => exact ⟨low _ fields.1, fun P st' memo' run => ih _ (fields.2 P st' memo' run)⟩

private theorem memory_mono {h : RawExpr} {ty : String} {rest : List RawExpr}
    {st : ECtx × Nat} {memo : CallMemo}
    (d : CallDispatchConditional.MemoryDecrease C μ a k sc h ty rest st memo) :
    CallDispatchConditional.MemoryDecrease C ν b k sc h ty rest st memo :=
  fun v st₁ m₁ run => ⟨statementsDecrease_mono low _ _ _ (d v st₁ m₁ run).1,
    fun P st₂ m₂ next => statementsDecrease_mono low _ _ _ ((d v st₁ m₁ run).2 P st₂ m₂ next)⟩
end Transport

/-! ## The route -/
section Route
variable [FreshNames]

/-- The sites of hoisting `a` lie below the call when the requests of `a` do. -/
private theorem hoist_below {e a : RawExpr}
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) fun out => R e out.2)
    (low : ∀ i, Requests C R a i → WellFoundedRelation.rel (p i sc) (p (.hoist e) sc))
    {st : ECtx × Nat} {memo : CallMemo} (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :
    LowerV2 C p e sc site.entry site.scope := by
  obtain ⟨scope, r⟩ := covered_reached (hoist_covered outputs a sc st memo) site reached
  rw [scope]
  have below := low _ r
  clear low reached
  generalize site.entry = i at r below
  induction r with
  | operand _ _ ih => exact ih below
  | _ => exact Prod.Lex.right _ below

/-- **Declared call**: `TailDeclaredReached.lexBelow` at a count and a charge that are zero, where
only `p` can drop. There the alignment comes from the preparation that ran. -/
private theorem declared_below (b : AlignedTailBounds C R p)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) fun out => R e out.2)
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName) (st : ECtx × Nat)
    (memo : CallMemo) (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site) :
    LowerV2 C p (.call f args) sc site.entry site.scope := by
  have zero (es : List RawExpr) : total (fun _ => 0) es = 0 := by
    induction es <;> simp_all [total]
  refine lower_second (Nat.not_lt_zero _) (TailDeclaredReached.lexBelow
    (g := fun _ _ => 0) (charge := fun _ _ => 0) (R := R)
    (by constructor <;> simp [zero]) (fun _ _ _ => Nat.le_refl 0)
    ⟨fun _ _ _ _ _ _ => Nat.le_refl 0, fun _ _ _ _ _ _ _ => Nat.le_refl 0,
      fun _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl 0⟩
    ⟨fun a i d n ha r => b _ _ _ _ (.argument d n ha r) (requests_placed r _),
      fun T y x d n on known => b _ _ _ _ (.lateCopy T y x d n on known) trivial,
      fun _ _ _ _ d n known aligned prepared length shape =>
        b _ _ _ _ (.declaredResult d n known prepared length shape) aligned⟩
    outputs call ordinary site reached)

/-- **The call tail decreases from the aligned bounds**, at `ElabV3.weightedRank C p` with the
call's own rank as cutoff, for every knot whose hoisted outputs respect `R`: the statement of
`RankCompose.OpenRoutes.tail`. The step `et3r-rank-open-discharge` is to discharge `b` at the final
rank, from `TailCodings.lean` and the any-charge payment files for the tail, and `outputs` at the
measured knot. -/
theorem alignedCallTailBelow (b : AlignedTailBounds C R p) (k : DecodeKnot C)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) fun out => R e out.2) :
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
    exact hoist_below outputs fun i r =>
      b _ _ _ i (.conversion enters (by rw [selected]; rfl) r) (requests_placed r _)
  | none =>
    dsimp only [DispatchBelow]
    split
    · exact struct_mono lower_statement (struct_belowV2 b.lead enters selected ‹_› st memo)
    next plain =>
    have call : Dispatched C sc f args := ⟨enters, selected, Bool.eq_false_iff.mpr plain⟩
    have scalar {h rest} (v : ValueCall C sc f args h rest) (x w) :
        LowerV2 C p (.call f args) sc (.callRet f args (some x) w false false true false) sc :=
      Prod.Lex.right _ (b _ _ _ _ (.valueResult x w v) (aligned_refl _))
    split
    next h =>
      cases eq_of_beq h
      exact
        { base := by
            rintro a rfl
            exact hoist_below outputs fun i r => b _ _ _ i (.base call r) (requests_placed r _)
          push := by
            rintro a out s m T q rfl run _
            exact lowerV2_stmt (b _ _ _ _ (.push _ _ call (outputs a sc st memo out s m run)) trivial)
          redirect := by
            rintro d rest rfl declared
            exact lowerV2_hoist (b _ _ _ _ (.redirect call declared) trivial)
          memory := fun h rest s m ty ps r ext e reached _ _ _ =>
            memory_mono lower_statement
              (memory_belowV2 b.lead ⟨call, .inl ⟨rfl, e⟩, reached.2⟩ ty s m)
          scalar := by
            rintro h rest s m ty ps r ext q n rfl reached _ _ _ _
            exact scalar ⟨call, .inl ⟨rfl, rfl⟩, reached.2⟩ _ _ }
    next h =>
    have declared := declared_below b outputs call (fun e => h (beq_iff_eq.mpr e)) st memo
    split
    next undeclared =>
      split
      next ty _ =>
        have named := namedValue_belowV2 b.lead (k := k) call undeclared ty st memo
        have value : ValueCall C sc f args (.name f) args :=
          ⟨call, .inr ⟨undeclared, rfl, rfl⟩, by
            rintro _ ⟨⟩
            exact List.any_eq_false.mpr fun d hd => by
              simpa using List.all_eq_true.mp undeclared d hd⟩
        exact ⟨fun ps r ext parts ret => memory_mono lower_statement (named.memory ps r ext parts ret),
          fun _ _ _ _ _ _ _ _ => scalar value _ _⟩
      · exact declared
    · exact declared

/-- `alignedCallTailBelow` has the type of the field `OpenRoutes.tail`. -/
example (routes : RankCompose.OpenRoutes C p k) (b : AlignedTailBounds C R p)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) fun out => R e out.2) :
    RankCompose.OpenRoutes C p k :=
  { routes with tail := alignedCallTailBelow b k outputs }

/-- **The call tail decreases at a pair**: at each request `g` drops, or `g` is equal and `p`
drops. The step `et3r-rank-open-discharge` is to discharge `pays` at the final rank, from
`TailCodings.lean` and the any-charge payment files for the tail, and `outputs` at the measured
knot. -/
theorem lexAlignedCallTailBelow
    (pays : ∀ sc f args i, TailRequest C R sc f args i → Placed R args i → Pays g p sc f args i)
    (k : DecodeKnot C) (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) fun out => R e out.2) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (pair g p))
        (ElabV3.weightedRank C (pair g p) (.hoist (.call f args)) sc) k f args sc st memo :=
  alignedCallTailBelow (fun sc f args i r h => pays_iff.mp (pays sc f args i r h)) k outputs

/-- **The call tail decreases at a pair whose first component never rises**: `p` meets the aligned
bounds alone, and `g` drops or stays equal at each request. The step `et3r-rank-open-discharge` is
to discharge `b` and `steady` at the final rank, from `TailCodings.lean` and the any-charge payment
files for the tail, and `outputs` at the measured knot. -/
theorem steadyAlignedCallTailBelow (b : AlignedTailBounds C R p)
    (steady : ∀ sc f args i, TailRequest C R sc f args i → Placed R args i →
      Lowers g sc f args i ∨ g i sc = g (.hoist (.call f args)) sc)
    (k : DecodeKnot C) (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) fun out => R e out.2) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (pair g p))
        (ElabV3.weightedRank C (pair g p) (.hoist (.call f args)) sc) k f args sc st memo :=
  lexAlignedCallTailBelow (fun sc f args i r h => (steady sc f args i r h).imp_right
    (⟨·, b sc f args i r h⟩)) k outputs

/-- The first component may be a pair itself. -/
example {lead payment : Call → ElabScope → Nat} (b : AlignedTailBounds C R p)
    (steady : ∀ sc f args i, TailRequest C R sc f args i → Placed R args i →
      Pays lead payment sc f args i ∨
        pair lead payment i sc = pair lead payment (.hoist (.call f args)) sc)
    (routes : RankCompose.OpenRoutes C (pair (pair lead payment) p) k)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) fun out => R e out.2) :
    RankCompose.OpenRoutes C (pair (pair lead payment) p) k :=
  { routes with
    tail := steadyAlignedCallTailBelow b
      (fun sc f args i r h => (steady sc f args i r h).imp_left pays_iff.mp) k outputs }
end Route

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailAlignedRoute.alignedCallTailBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms alignedCallTailBelow
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailAlignedRoute.steadyAlignedCallTailBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steadyAlignedCallTailBelow
end Solidity.ElabKnotLaws.RankClosed.TailAlignedRoute
