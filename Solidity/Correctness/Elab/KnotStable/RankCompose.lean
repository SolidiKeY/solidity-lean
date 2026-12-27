import Solidity.Correctness.Elab.KnotStable.Assembly
import Solidity.Correctness.Elab.KnotStable.CallDecreases.Dispatching
import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EarlyBuiltins
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases

/-!
# The landed arm decreases composed

`RankOpen.decreases` gives `RankDecreases C p`, and `elabKernelTotal_of_open` the
public goal, **from hypotheses that are all still open**: this module does not
prove `Solidity.Goals.elabKernelTotal`. The potential takes values in any
transitive well-founded order, and one relation `R` admits the hoisted values
throughout. The running step that is to discharge each hypothesis:

* `RankOpen.bounds` and `RankOpen.early`: `et3r-rank-potential-core`, which owns the potential;
* `RankOpen.outputs`: no step proves it at the measured knot. The always-true `R`
  makes it trivial but is no way out: `bounds` then puts `bool x = address(a && b);`
  below `a && b`, while the statement arm hoists that initializer;
* `OpenRoutes.slices`, `encoding`, `decode`: `et3r-hoist-builtin-call-decreases`;
* `OpenRoutes.tail`: `et3r-hoist-call-tail-decreases`, landed for potentials in `Nat`
  (`tail_of_bounds`); its `CallTailBounds` also oppose the statement arm
  at one literal (`dispatch_literal_conflict`), so the route stays open;
* `RankOpen.stmt`: `et3r-stmt-decrease-bounds`;
* the Call hypotheses `reached`, `reserve`, `dispatch` and `others`:
  `et3r-call-decrease-bounds-rest`. Its landed part (`call_cut_agreeV2`) is used below
  for the parents that do not dispatch; the reserves are left to the potential;
* `DeclaredCallValue`: no step, see **Scope**;
* the equalities `record` and `call` with production: no step yet.

Where the arm lemmas do not fit together:

* **Relation.** `callEntry_below` takes `BuiltinBounds`, whose `request` excludes
  the reached call tail in every contract without an enum named `#callValue`
  (`builtinBounds_tail_conflict`). Composed at every call it
  would be vacuous, so `callEntry_of_routes` uses `BuiltinBoundsV2` at
  `MemberRequest C` and the open routes are reached predicates.
* **Order.** `reachedDecreases` and `CallTailBounds` are for potentials in `Nat`; the
  hoist part holds in any transitive order, and `encoding_unbounded` speaks against
  `Nat` there. So they enter only through `reached_of_reserves` and `tail_of_bounds`.
* **Scope.** `RankDecreases.call` also constrains a call of a function in scope, where
  `reached_conflict` (in the examples of `ElabTotal`) opposes the statement arm at
  `g();`. `RankDecreasesV2` drops those parents except a declared function named
  `#callValue`, for which its guard `Dispatches` still holds. `elabKernelTotal_of_open_guarded`
  asks that parent only for the cut agreement of the Call arm (`DeclaredCallValue`).

No potential is shown to meet all hypotheses of either version together.
-/
namespace Solidity.ElabKnotLaws.RankCompose
open Semantics ElabV2 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases

variable {α : Type} [WellFoundedRelation α] [FreshNames]
  {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → α}

/-- The routes of a call entry that stay open in a general order, each asked only
where production selects it and below the call's own weighted rank. -/
structure OpenRoutes (C : Contract) (p : Call → ElabScope → α) (k : DecodeKnot C) : Prop where
  /-- The dedicated slice and index shapes. -/
  slices : ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
    SliceEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo
  /-- The encoders and the two concatenations. -/
  encoding : ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
    (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" ||
      f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" ||
      f == "bytes.concat") = true →
    EncodingEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo
  /-- `abi.decode`. -/
  decode : ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
    (f == "abi.decode" || f == abiDecodeName) = true →
    ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
      LowerV2 C p (.call f args) sc site.entry site.scope
  /-- Conversions, struct literals and function calls. -/
  tail : ∀ f args sc st memo, Conversion.dedicated f args = false →
    (RawExpr.call f args).bytesLit? = none →
    (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
    CallTailBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo

/-- `OpenRoutes.tail` for a potential in `Nat`, from the bounds of the call tail.
As landed these exclude `BuiltinBounds` (`named_redirect_conflict`) and the
descent of `revertRaw` (`dispatch_literal_conflict`), so they do not close the route. -/
theorem tail_of_bounds {p : Call → ElabScope → Nat} (k : DecodeKnot C)
    (bounds : HoistCallTailDecreases.CallTailBounds C R p)
    (outputs : ∀ e, ElabControlProof.Obs ((callBodyRec C k).hoist e) fun out => R e out.2) :
    ∀ f args sc st memo, CallTailBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  HoistCallTailDecreases.callTailBelow_of_outputs bounds k outputs

omit [FreshNames] in
private theorem of_ite {c P Q : Prop} [Decidable c] (yes : c → P) (no : ¬c → Q) :
    if c then P else Q := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- The generic calls: hashes and early built-ins from the bounds, the other
routes from `OpenRoutes`. -/
theorem genericCall_of_routes (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (routes : OpenRoutes C p k) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (literal : (RawExpr.call f args).bytesLit? = none) :
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have tail := routes.tail f args sc st memo generic literal
  unfold GenericCallBelow
  refine of_ite (fun builtin => ?_) fun shadowed =>
    tail (by rw [Bool.eq_false_iff.mpr shadowed, Bool.false_and])
  have low := early_below trans B E out f args sc st memo builtin
  have rest : (f.startsWith "#bytesPrefix" || f == "erc7201") = false →
      Conversion.earlierBuiltin f = (isHashName f || f == "abi.encodeWithSelector" ||
        f == "abi.encodeWithSignature" || f == "abi.encodeCall" || f == "abi.encode" ||
        f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat" ||
        f == "abi.decode" || f == abiDecodeName) := fun h => by
    unfold Conversion.earlierBuiltin; rw [h, Bool.false_or]
  -- Lean would otherwise evaluate `startsWith` while checking the branches.
  generalize (f.startsWith "#bytesPrefix" || f == "erc7201") = early at low rest ⊢
  cases early with
  | true => exact low rfl
  | false =>
  replace rest := rest rfl
  rw [if_neg Bool.false_ne_true]
  cases named : HashKind.ofName? f with
  | some kind =>
    have name : f = kind.toStr := by
      unfold HashKind.ofName? at named
      split at named <;> cases named <;> rfl
    subst name
    exact hash_belowV2 trans B out kind args sc st memo
  | none =>
    refine of_ite (routes.encoding f args sc st memo builtin) fun encoder =>
      of_ite (routes.decode f args sc st memo builtin) fun decoder => tail ?_
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at encoder decoder
    simp only [rest, isHashName, named, Option.isSome_none, encoder,
      decoder, Bool.or_false, Bool.and_false]

/-- **The call entry** in any transitive order: arrays, byte literals, hashes
and early built-ins from the bounds, every other route from `OpenRoutes`. -/
theorem callEntry_of_routes (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (routes : OpenRoutes C p k) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    CallEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold CallEntryBelow
  by_cases array : f = "#array"
  · subst f; rw [if_pos rfl]; exact array_belowV2 B k args sc st memo
  rw [if_neg array]
  by_cases slice : Conversion.dedicated f args = true
  · rw [if_pos slice]; exact routes.slices f args sc st memo array slice
  rw [if_neg slice]
  cases literal : (RawExpr.call f args).bytesLit? with
  | some bs => exact bytesLiteral_belowV2 B k f args bs literal sc st memo
  | none =>
    exact genericCall_of_routes trans B E out routes f args sc st memo
      (Bool.eq_false_iff.mpr slice) literal

/-- **`HoistEntryBelow` at every expression**, at the entry's own weighted rank,
for every knot whose hoisted values `R` admits. -/
theorem hoistEntryBelow (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (routes : OpenRoutes C p k) (e : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    HoistEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist e) sc) k e sc st memo := by
  by_cases called : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := called
    exact callEntry_of_routes trans B E out routes f args sc st memo
  · exact HoistStructuralDecreases.hoistEntryBelow_structural
      { operand := fun e _ a ha => B.request sc e a (.operand ha)
        named := fun f ns args => B.request sc _ _ (.named f ns args)
        statement := fun e _ s hs => B.statement sc e s hs }
      trans out e (fun f args h => called ⟨f, args, h⟩) st memo

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- What the hoist and statement arms leave open at one potential and one `R`,
at the measured knot. -/
structure RankOpen (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) : Prop where
  /-- The inequalities of the structural traversal, arrays, byte literals and hashes. -/
  bounds : BuiltinBoundsV2 (MemberRequest C) (Generated R) p
  /-- The inequalities of `#bytesPrefix<n>` and `erc7201`. -/
  early : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p
  /-- The hoisted values of the measured knot lie in `R`. -/
  outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)
  /-- The call routes without a landed bound. -/
  routes : OpenRoutes C p (knotWith (ElabV3.weightedRank C p) C)
  /-- The whole statement arm. -/
  stmt : StmtArmConditional.StmtSelectedDecreases C p

/-- **`RankDecreases` from the open parts.** Its `call` clause covers every
parent, so it opposes `RankOpen.stmt` wherever `reached_conflict` applies. -/
theorem RankOpen.decreases (o : RankOpen C R p) (trans : Transitive α)
    (call : ∀ f args res w t c rn sf sc, CallArm.ReachedDecreases C p
      (knotWith (ElabV3.weightedRank C p) C) sc f args res w t c rn sf) :
    RankDecreases C p :=
  ⟨hoistEntryBelow trans o.bounds o.early o.outputs o.routes, o.stmt, call⟩

/-- A parent call of no function in scope, and no constructor: a candidate
of its dispatches is a function in scope, so never its own callee. A declared `#callValue`
dispatches too but is left out, since its candidates include itself. -/
abbrev Outside (sc : ElabScope) (f : String) (ctor : Bool) : Prop :=
  ctor = false ∧ sc.funs.all (·.1 != f) = true

omit [DecidableRel (WellFoundedRelation.rel (α := α))] [WellFoundedRelation α] in
/-- For a potential in `Nat`, the Call decreases of the parents that are
`Outside` follow from their reserves, at any knot. -/
theorem reached_of_reserves {p : Call → ElabScope → Nat} {k : DecodeKnot C}
    (reserve : ∀ f args res w t c rn sf sc, Outside sc f c →
      CallArm.CallBounds C p sc f args res w rn (p (.callRet f args res w t c rn sf) sc)) :
    ∀ f args res w t c rn sf sc, Outside sc f c →
      CallArm.ReachedDecreases C p k sc f args res w t c rn sf :=
  fun f args res w t c rn sf sc h =>
    CallArm.reachedDecreases C (reserve f args res w t c rn sf sc h)

/-- `RankDecreases` for a potential in `Nat`, with the Call arm through
`reachedDecreases` at the parents that are `Outside`. The other parents owe their
decreases as they stand, since `CallBounds` there opposes the statement arm (`bounds_conflict`). -/
theorem RankOpen.decreases_of_reserves {p : Call → ElabScope → Nat} (o : RankOpen C R p)
    (reserve : ∀ f args res w t c rn sf sc, Outside sc f c →
      CallArm.CallBounds C p sc f args res w rn (p (.callRet f args res w t c rn sf) sc))
    (others : ∀ f args res w t c rn sf sc, ¬Outside sc f c → CallArm.ReachedDecreases C p
      (knotWith (ElabV3.weightedRank C p) C) sc f args res w t c rn sf) :
    RankDecreases C p :=
  o.decreases Nat.lt_trans fun f args res w t c rn sf sc =>
    if h : Outside sc f c then reached_of_reserves reserve f args res w t c rn sf sc h
    else others f args res w t c rn sf sc h

/-- The cut agreement of the Call arm at `#callValue(…)` where a function of that
name is in scope: the one parent that dispatches without being `Outside`. -/
def DeclaredCallValue (C : Contract) (p : Call → ElabScope → α) : Prop :=
  ∀ args res w t rn sf sc, sc.funs.all (·.1 != callValueName) = false →
    Agree sc (knotF C (knotWith (ElabV3.weightedRank C p) C)
        (.callRet callValueName args res w t false rn sf))
      (knotF C (cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet callValueName args res w t false rn sf) sc)
        (knotWith (ElabV3.weightedRank C p) C)) (.callRet callValueName args res w t false rn sf))

/-- Stability with the Call decreases asked only of the parents that are `Outside`.
A parent that does not dispatch owes nothing (`call_cut_agreeV2`). -/
theorem RankOpen.stable_guarded (o : RankOpen C R p) (trans : Transitive α)
    (dispatch : ∀ f args res w t c rn sf sc, Outside sc f c → CallArm.ReachedDecreases C p
      (knotWith (ElabV3.weightedRank C p) C) sc f args res w t c rn sf)
    (declared : DeclaredCallValue C p) :
    Stable (ElabV3.weightedRank C p) (knotF C) (knotWith (ElabV3.weightedRank C p) C) :=
  stableOfArms C _
    (fun e sc => funext fun st => funext fun memo => hoist_cut_agreement _ _ e sc st memo
      (hoistEntryBelow trans o.bounds o.early o.outputs o.routes e sc st memo))
    (StmtArmConditional.stmtArm C p o.stmt)
    fun f args res w t c rn sf sc => funext fun st => funext fun memo => Eq.symm <|
      if h : Outside sc f c then CallArm.call_cut_agree C p _ sc f args res w t c rn sf
        (dispatch f args res w t c rn sf sc h) st memo
      else if d : CallArm.Dispatches sc f c then by
        obtain ⟨rfl, rfl | all⟩ := d
        · exact declared args res w t rn sf sc
            (Bool.eq_false_iff.mpr fun all => h ⟨rfl, all⟩) st memo
        · exact absurd ⟨rfl, all⟩ h
      else CallArm.call_cut_agreeV2 C p _ sc f args res w t c rn sf (fun hd => absurd hd d) st memo

omit [FreshNames] in
/-- **The public goal conditionally**, through `elabKernelTotal_of_decreases`. No
hypothesis is proved here, and `reached` covers every parent (see `RankOpen.decreases`). -/
theorem elabKernelTotal_of_open (trans : Transitive α) (p : Contract → Call → ElabScope → α)
    (R : ∀ [FreshNames], Contract → RawExpr → RawExpr → Prop)
    (parts : ∀ [FreshNames] (C : Contract), RankOpen C (R C) (p C))
    (reached : ∀ [FreshNames] (C : Contract) f args res w t c rn sf sc,
      CallArm.ReachedDecreases C (p C) (knotWith (ElabV3.weightedRank C (p C)) C) sc
        f args res w t c rn sf)
    (record : ∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal :=
  elabKernelTotal_of_decreases p (fun C => (parts C).decreases trans (reached C)) record call

omit [FreshNames] in
/-- **The public goal conditionally, with the guarded Call arm.** No hypothesis
is proved here. It does not pass through `RankDecreases`, whose `call` clause is
stronger than stability needs. -/
theorem elabKernelTotal_of_open_guarded (trans : Transitive α)
    (p : Contract → Call → ElabScope → α)
    (R : ∀ [FreshNames], Contract → RawExpr → RawExpr → Prop)
    (parts : ∀ [FreshNames] (C : Contract), RankOpen C (R C) (p C))
    (dispatch : ∀ [FreshNames] (C : Contract) f args res w t c rn sf sc, Outside sc f c →
      CallArm.ReachedDecreases C (p C) (knotWith (ElabV3.weightedRank C (p C)) C) sc
        f args res w t c rn sf)
    (declared : ∀ [FreshNames] (C : Contract), DeclaredCallValue C (p C))
    (record : ∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal :=
  kernelTotalOfMeasured (fun C => ElabV3.weightedRank C (p C))
    (fun C => (parts C).stable_guarded trans (dispatch C) (declared C)) record call

/-! ## Why `callEntry_below` is not used at every call -/

/-- **`BuiltinBounds` excludes the open premise of `callEntry_below` at every
call**, for every potential in `Nat`, knot and relation, in a contract without an
enum named `#callValue`. Hoisting `#callValue(g, as…)` reaches `g(as…)` for a
declared `g`, so the potential grows with the argument count; `Request.named`
bounds it. This is `named_redirect_conflict` at the reached predicate. -/
theorem builtinBounds_tail_conflict {p : Potential} {k : DecodeKnot C}
    (enums : lookupBy callValueName C.enums = none) (B : BuiltinBounds R p)
    (rest : ∀ args sc st memo, GenericOpen C p k callValueName args sc st memo) : False := by
  let sc : ElabScope := { funs := [(callValueName, { params := [], body := [] })] }
  let args (n : Nat) : List RawExpr := List.replicate n (.name callValueName)
  have shadowed : sc.funs.all (·.1 != callValueName) = false := by simp [sc]
  have cast : castTy? callValueName = none := by
    have unsigned : callValueName.startsWith "uint" = false :=
      prefix_first_ne_export _ _ (by decide) (by decide)
    have signed : callValueName.startsWith "int" = false :=
      prefix_first_ne_export _ _ (by decide) (by decide)
    unfold castTy? narrowTy?
    rw [unsigned, signed]
    rfl
  have irrefl (a : Nat × Nat × Nat) : ¬WellFoundedRelation.rel a a :=
    WellFoundedRelation.wf.induction (C := fun a => ¬WellFoundedRelation.rel a a) a
      fun a ih h => ih a h h
  have redirect (n : Nat) : p (.hoist (.call callValueName (args n))) sc <
      p (.hoist (.call callValueName (args (n + 1)))) sc := by
    have generic : Conversion.dedicated callValueName (args (n + 1)) = false := rfl
    have literal : (RawExpr.call callValueName (args (n + 1))).bytesLit? = none := rfl
    have below := rest (args (n + 1)) sc ([], 0) {} generic literal
      (fun h => by rw [shadowed] at h; cases h)
    have select : Conversion.select C sc callValueName (args (n + 1)) = none := by
      simp [Conversion.select, generic, literal, shadowed, enums, cast]
    simp only [GenericCallBelow, shadowed, CallTailBelow, select, DispatchBelow, beq_self_eq_true,
      Bool.false_and, Bool.false_eq_true, if_false, if_true] at below
    have low := below.redirect callValueName (args n) rfl (by simp [sc])
    cases low with
    | left _ _ h => exact (irrefl _ h).elim
    | right _ h => exact h
  have growth (n : Nat) : n ≤ p (.hoist (.call callValueName (args n))) sc := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (redirect n)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (growth _)
    (B.request sc (.named callValueName [] [.name callValueName]) _
      (.named callValueName [] _ (args _) fun a h => .inl (by simp [List.eq_of_mem_replicate h]))))

/-- info: 'Solidity.ElabKnotLaws.RankCompose.hoistEntryBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoistEntryBelow

/-- info: 'Solidity.ElabKnotLaws.RankCompose.RankOpen.decreases_of_reserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RankOpen.decreases_of_reserves

/-- info: 'Solidity.ElabKnotLaws.RankCompose.elabKernelTotal_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabKernelTotal_of_open

/-- info: 'Solidity.ElabKnotLaws.RankCompose.elabKernelTotal_of_open_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabKernelTotal_of_open_guarded

/-- info: 'Solidity.ElabKnotLaws.RankCompose.builtinBounds_tail_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms builtinBounds_tail_conflict

end Solidity.ElabKnotLaws.RankCompose
