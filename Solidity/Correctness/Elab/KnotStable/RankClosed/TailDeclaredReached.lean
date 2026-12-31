import Solidity.Correctness.Elab.KnotStable.RankClosed.TailCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-! # Bounds for the reached declared-call tail

Argument preparation supplies positional alignment for the actual result call.
The additive and lexicographic bounds below apply to the sites of this arm. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailDeclaredReached
open Semantics ElabV2 ElabAgree ElabControlProof HoistSlice HoistConditional
  HoistCallTailDecreases HoistBuiltinDecreases TailCodings

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {k : DecodeKnot C}
  {sc : ElabScope} {f : String} {args : List RawExpr} {st : ECtx × Nat} {memo : CallMemo}

/-- Inequalities at the three kinds of site in the declared arm. The result field
uses positional alignment, which is recovered only after preparation returns. -/
structure Bounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) (f : String) (args : List RawExpr) (P : Call → Prop) : Prop where
  argument : ∀ a i, Dispatched C sc f args → f ≠ callValueName → a ∈ args →
    Requests C R a i → P i
  lateCopy : ∀ T y x, Dispatched C sc f args → f ≠ callValueName →
    C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ Declared sc f) →
    P (.stmt (.declMemory T y (some (.name x))))
  declaredResult : ∀ args' (res : Option (Var × PrimTy)) w resNew,
    Dispatched C sc f args → f ≠ callValueName → Declared sc f →
    Aligned R args args' → Prepared R args args' → args'.length ≤ args.length →
    (res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) →
    P (.callRet f args' res w false false resNew false)

private theorem reached_of_bounds {P : Call → Prop} {Q : DecodeSite → Prop}
    (bounds : Bounds C R sc f args P)
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (atScope : ∀ site, site.scope = sc →
      (ElabV3.weightedRank C (fun _ _ => ()) site.entry sc).1 = sc.callRank C false →
      P site.entry → Q site)
    (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site) : Q site := by
  apply covered_reached (P := Q) _ site reached
  refine .bind (arguments_coveredV2 (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha s m => (hoist_covered outputs a sc s m).mono ?_)
    (fun on known T y x s m => atScope _ rfl rfl (bounds.lateCopy T y x call ordinary on known)))
    fun v next nextMemo run => ?_
  · intro site hs
    obtain ⟨scope, request⟩ := hs
    refine atScope site scope ?_ (bounds.argument a site.entry call ordinary ha request)
    have sameRank {a i} (r : Requests C R a i) :
        (ElabV3.weightedRank C (fun _ _ => ()) i sc).1 = sc.callRank C false := by
      induction r with
      | operand _ _ ih => exact ih
      | _ => rfl
    exact sameRank request
  · have aligned := aligned_of_outputs outputs (fun s => k (.stmt s)) f args
      sc st memo v next nextMemo run
    have prepared := prepared_of_outputs outputs (fun s => k (.stmt s)) f args
      sc st memo v next nextMemo run
    have length := prepared_length ((callBodyRec C k).hoist) (fun s => k (.stmt s)) f args
      sc st memo v next nextMemo run
    obtain ⟨sites, trace, shape⟩ := HoistCallResult.declaredCallResult_trace C k f v.1 v.2 sc
      next nextMemo (beq_eq_false_iff_ne.mpr ordinary)
    refine ⟨sites, trace, fun site hs => ?_⟩
    obtain ⟨scope, _, _, _, _, found, result⟩ := shape site hs
    have declared : Declared sc f := List.any_eq_true.mpr
      ⟨_, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
    obtain ⟨_, _, _, entry⟩ | ⟨_, _, _, entry⟩ := result
    all_goals
      apply atScope site scope
      · rw [entry]
        rfl
      · rw [entry]
        exact bounds.declaredResult v.2 _ _ _ call ordinary declared aligned prepared length (by simp)

variable {g : ElabScope → RawExpr → Nat} {charge : Call → ElabScope → Nat}
local notation "lead" => (fun i s => value (g s) i + charge i s)

/-- At every reached site, its count plus its charge is bounded by the same
sum at the enclosing call. The three inequalities are the fields of `Bounds`. -/
theorem additive
    (bounds : Bounds C R sc f args (fun i => lead i sc ≤ lead (.hoist (.call f args)) sc))
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site) :
    lead site.entry site.scope ≤ lead (.hoist (.call f args)) sc :=
  reached_of_bounds (Q := fun s => lead s.entry s.scope ≤ lead (.hoist (.call f args)) sc)
    bounds outputs call ordinary
    (fun s scope _ low => by
      change lead s.entry s.scope ≤ lead (.hoist (.call f args)) sc
      exact scope.symm ▸ low) site reached

/-- At the scope-first rank, the charged count and the trailing potential
pay all reached sites of the declared arm. The charge must be nonincreasing
at argument requests, late copies and aligned result calls under their guards. -/
theorem lexBelow {β : Type} [WellFoundedRelation β] {p : Call → ElabScope → β}
    (count : TailCount (Declared sc) (g sc)) (keeps : Keeps (g sc) R)
    (chargeBounds : Bounds C R sc f args (fun i => charge i sc ≤ charge (.hoist (.call f args)) sc))
    (trailing : Bounds C R sc f args (Lowers p sc f args))
    (outputs : ∀ e, Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (site : DecodeSite) (reached : DecodeReached k
      (fun K => HoistCallResult.declaredCall C K f args) sc st memo site) :
    LowerV2 C (TailLexLift.pair lead p) (.call f args) sc site.entry site.scope := by
  apply reached_of_bounds (P := fun i => TailLexLift.Pays lead p sc f args i)
    _ outputs call ordinary _ site reached
  · have pay {i : Call} (h : value (g sc) i ≤ g sc (.call f args))
        (hc : charge i sc ≤ charge (.hoist (.call f args)) sc)
        (hp : Lowers p sc f args i) : TailLexLift.Pays lead p sc f args i :=
      (Nat.lt_or_eq_of_le (Nat.add_le_add h hc)).imp_right fun eq => ⟨eq, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a i d n ha r
      exact pay (TailCodings.argument count keeps a i d n ha r).call
        (chargeBounds.argument a i d n ha r) (trailing.argument a i d n ha r)
    · intro T y x d n on known
      exact pay (TailCodings.lateCopy count T y x d n on known).call
        (chargeBounds.lateCopy T y x d n on known) (trailing.lateCopy T y x d n on known)
    · intro args' res w resNew d n found aligned prepared length shape
      exact pay (TailCodings.declaredResult count keeps res w resNew d n found aligned length shape)
        (chargeBounds.declaredResult args' res w resNew d n found aligned prepared length shape)
        (trailing.declaredResult args' res w resNew d n found aligned prepared length shape)
  · intro site scope prefixRank paid
    unfold LowerV2
    rw [scope]
    change WellFoundedRelation.rel
      ((ElabV3.weightedRank C (fun _ _ => ()) site.entry sc).1,
        TailLexLift.pair lead p site.entry sc)
      (sc.callRank C false, TailLexLift.pair lead p (.hoist (.call f args)) sc)
    rw [prefixRank]
    exact Prod.Lex.right _ (TailLexLift.pays_iff.mp paid)

end Solidity.ElabKnotLaws.RankClosed.TailDeclaredReached
