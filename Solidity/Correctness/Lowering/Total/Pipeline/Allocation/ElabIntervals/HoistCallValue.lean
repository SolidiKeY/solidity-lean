import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Floors for call-through-value elaboration. The recursive callback obligations
are local; discharging them for the tied recursion belongs to the allocation lane.
The immutable Above framework is supplied by joint integration. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics

/-- Only calls selected by the continuation after the storage-push probe.
The receiver-hoist obligation belongs to the attempted-probe lemma, not here. -/
structure CallValueFloors [FreshNames] (C : Contract) (n : Nat) (rc : ElabRec C)
    (h : RawExpr) (args : List RawExpr) : Prop where
  named : ∀ g, h = .name g → Above n (rc.hoist (.call g args))
  memory : ∀ Γ ty ps r ext,
    fnTyOfExpr C Γ h = some ty → fnParts? ty = some (ps, [r], ext) →
    fnMemRet C r = true → Above n (rc.fnMemoryDispatch h ty args)
  scalar : ∀ Γ ty ps r ext p w k,
    fnTyOfExpr C Γ h = some ty → fnParts? ty = some (ps, [r], ext) →
    fnMemRet C r = false → fnCompTy? C r = some (p, w) →
    Above n (rc.elabCall callValueName (h :: args) (some (.fresh "se" k, p)) w true)

private theorem above_fresh_bind {α : Type} {n : Nat} (base : String)
    (f : Var → ElabM α) (hf : ∀ k, Above n (f (.fresh base k))) :
    Above n (freshCapture base >>= f) := by
  intro sc st m out st' m' hn hr
  obtain ⟨x, st1, m1, hx, hr⟩ := (bind_ran _ _ _ _ _ _).1 hr
  obtain ⟨rfl, rfl, rfl⟩ := freshCapture_ran hx
  exact hf st.2 sc (st.1, st.2 + 1) _ out st' m'
    (Nat.le_trans hn (Nat.le_succ _)) hr

private theorem elab_throw_bind {α β : Type} (e : String) (f : α → ElabM β) :
    ((throw e : ElabM α) >>= f) = throw e := rfl

private theorem above_throw_bind {α β : Type} (n : Nat) (e : String) (f : α → ElabM β) :
    Above n ((throw e : ElabM α) >>= f) := by
  rw [elab_throw_bind]
  exact above_throw _ _

-- Prove the extracted production continuation, including its unreachable
-- post-throw suffixes, without introducing a second evaluator.
namespace CallValueTactics
set_option hygiene false in
scoped macro "value_continuation_floor" : tactic => `(tactic| (
  have ht : ∀ u, Above n (tail u) := by
    intro u
    dsimp only [tail]
    apply above_bind (ctx_above n)
    intro Γ
    split
    · rename_i ty hty
      split
      · rename_i ps r ext hparts
        split
        · apply above_bind (hf.memory Γ ty ps r ext hty hparts (by assumption))
          rintro ⟨Q, result⟩
          exact above_pure _ _
        · try simp only [pure_bind]
          split
          · rename_i p w hcomp
            apply above_bind (nctx_above n)
            intro Γ'
            apply above_fresh_bind
            intro k
            apply above_bind (hf.scalar Γ ty ps r ext p w k hty hparts
              (by simp_all only [Bool.not_eq_true]) hcomp)
            intro Q
            apply above_bind (declare_above C n _ _)
            intro _
            apply above_bind (above_of_keeps (keeps_lift _) n)
            intro ws
            apply above_bind (declareShape_above n _ _)
            intro _
            exact above_pure _ _
          · exact above_throw_bind _ _ _
      · exact above_throw_bind _ _ _
    · exact above_throw_bind _ _ _
  clear_value tail
  dsimp only [continuation]
  first
  | exact ht PUnit.unit
  | (split
     · apply above_read
       intro sc
       split
       · apply above_bind (hf.named _ rfl)
         intro result
         exact above_pure _ _
       · simpa only [pure_bind] using ht PUnit.unit
     · simpa only [pure_bind] using ht PUnit.unit)))

end CallValueTactics

private theorem callValue_not_cast : (castTy? callValueName).isSome = false := by
  have hu : callValueName.startsWith "uint" = false := by
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      callValueName.data "uint".data]
    rfl
  have hi : callValueName.startsWith "int" = false := by
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      callValueName.data "int".data]
    rfl
  have he : ("" : String).isEmpty = true :=
    Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.isEmpty_mk []
  have heNat : ("" : String).toNat? = none := by
    simp only [String.toNat?, String.isNat, he, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  have hn : narrowTy? callValueName = none := by
    unfold narrowTy?
    rw [hu, hi, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    dsimp only
    rw [heNat]
  unfold castTy?
  rw [hn]
  split
  · contradiction
  · split <;> simp_all only [callValueName, String.reduceEq, Option.isSome_none]

-- Route through the actual generated suffixes, keeping discarded suffixes opaque.
namespace CallValueTactics
set_option hygiene false in
scoped macro "call_value_route" actual:term : tactic => `(tactic| (
  unfold hoistWith
  extract_lets
  have hlift : (liftM (RawExpr.call callValueName $actual).foldConst : ElabM RawExpr) =
      pure (.call callValueName $actual) := rfl
  rw [hlift]
  simp -zeta only [pure_bind]
  split
  all_goals first
    | contradiction
    | exact (‹∀ f0 as0, RawExpr.call callValueName $actual = .call f0 as0 → False›
        callValueName $actual rfl).elim
    | (exfalso; simp_all only [RawExpr.call.injEq, callValueName, String.reduceEq,
        false_and, and_false]; done)
    | (injections; subst_vars)
  extract_lets flds declared direct value finish alloc structArm castArm enumArm normArgs builtins
  have hs : run (structArm PUnit.unit) sc st m = run (value PUnit.unit) sc st m := by
    dsimp only [structArm]
    rw [read_bind_run]
    simp only [flds, hstruct, Bool.false_eq_true, ↓reduceIte]
  clear_value structArm
  have hc : run (castArm PUnit.unit) sc st m = run (structArm PUnit.unit) sc st m := by
    simp only [castArm, callValue_not_cast, Bool.false_eq_true, ↓reduceIte]
  clear_value castArm
  have he : run (enumArm PUnit.unit) sc st m = run (castArm PUnit.unit) sc st m := by
    simp only [enumArm, noEnum]
  clear_value enumArm
  clear_value declared direct finish alloc
  have hb : (RawExpr.call callValueName $actual).bytesLit? = none := rfl
  rw [hb]
  dsimp only [builtins]
  rw [read_bind_run]
  have hp : callValueName.startsWith "#bytesPrefix" = false := rfl
  have hh : isHashName callValueName = false := rfl
  simp only [hp, hh, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  simp only [callValueName, abiDecodeName, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    String.reduceEq, and_false, or_self, ↓reduceIte]
  rw [he, hc, hs]))

end CallValueTactics

open scoped CallValueTactics

/-- The actual call-value suffix refuses an empty callee list. The struct
premise is its exact scope-dependent guard, permitting nonempty struct fields. -/
theorem hoistWith_callValue_empty_run [FreshNames] (C : Contract) (rc : ElabRec C)
    (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false) :
    run (hoistWith C rc (.call callValueName [])) sc st m =
      .error "internal: a call through a value with no callee" := by
  call_value_route []
  simp only [value, beq_self_eq_true, ↓reduceIte]
  rfl

/-- Empty-callee refusal keeps every floor without any callback premise. -/
theorem hoistWith_callValue_empty_above [FreshNames] (C : Contract) (n : Nat)
    (rc : ElabRec C) (noEnum : lookupBy callValueName C.enums = none)
    (noStruct : C.structFields callValueName = []) :
    Above n (hoistWith C rc (.call callValueName [])) := by
  intro sc st m b st' m' _ h
  rw [hoistWith_callValue_empty_run C rc noEnum sc st m
    (by simp only [noStruct, List.isEmpty_nil, Bool.not_true, Bool.and_false])] at h
  cases h

/-- Nonempty argument lists and non-push callees skip the receiver probe;
only callbacks selected by the original callee's continuation need floors. -/
theorem hoistWith_callValue_noProbe_floor [FreshNames] (C : Contract) (n : Nat)
    (rc : ElabRec C) (h : RawExpr) (args : List RawExpr)
    (hf : CallValueFloors C n rc h args)
    (skip : ∀ b, h = .field b "push" → args.isEmpty = false)
    (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false) (hn : n ≤ st.2) :
    ∀ out st' m', run (hoistWith C rc (.call callValueName (h :: args))) sc st m =
      .ok ((out, st'), m') → n ≤ st'.2 := by
  call_value_route (h :: args)
  have hv : Above n (value PUnit.unit) := by
    simp -zeta only [value, beq_self_eq_true, ↓reduceIte]
    extract_lets tail continuation
    have hk : ∀ u, Above n (continuation u) := by
      intro u
      value_continuation_floor
    clear_value continuation
    split
    · rw [skip _ rfl]
      exact hk PUnit.unit
    · exact hk PUnit.unit
  intro out st' m' hr
  exact hv sc st m out st' m' hn hr

/-- The non-probe branch as an Above obligation when no struct shadows the
internal call name. The run-level lemma also admits the exact scope guard. -/
theorem hoistWith_callValue_noProbe_above [FreshNames] (C : Contract) (n : Nat)
    (rc : ElabRec C) (h : RawExpr) (args : List RawExpr)
    (hf : CallValueFloors C n rc h args)
    (skip : ∀ b, h = .field b "push" → args.isEmpty = false)
    (noEnum : lookupBy callValueName C.enums = none)
    (noStruct : C.structFields callValueName = []) :
    Above n (hoistWith C rc (.call callValueName (h :: args))) := by
  intro sc st m out st' m' hn hr
  exact hoistWith_callValue_noProbe_floor C n rc h args hf skip noEnum sc st m
    (by simp only [noStruct, List.isEmpty_nil, Bool.not_true, Bool.and_false]) hn out st' m' hr

private theorem ctx_bind_run [FreshNames] {α : Type} (k : ECtx → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    run (ctx >>= k) sc st m = run (k st.1) sc st m := rfl

/-- Every unsuccessful storage-push synthesis probe continues in the receiver's
returned state and memo. Only the matching storage-reference array success is
excluded; errors and all other synthesis constructors are covered. -/
theorem hoistWith_callValue_probeMiss_floor [FreshNames] (C : Contract) (n : Nat)
    (rc : ElabRec C) (b : RawExpr)
    (receiver : Above n (rc.hoist b))
    (hf : CallValueFloors C n rc (.field b "push") [])
    (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false) (hn : n ≤ st.2)
    (miss : ∀ P b' st1 m1, run (rc.hoist b) sc st m = .ok (((P, b'), st1), m1) →
      ∀ R p, synth C st1.1.toNCtx b' ≠ .ok (.path (.ref (.array (.ref R))) p)) :
    ∀ out st' m', run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m =
      .ok ((out, st'), m') → n ≤ st'.2 := by
  call_value_route [.field b "push"]
  simp -zeta only [value, beq_self_eq_true, ↓reduceIte]
  extract_lets tail continuation
  have hk : ∀ u, Above n (continuation u) := by
    intro u
    value_continuation_floor
  clear_value continuation
  intro out st' m' hr
  simp only [List.isEmpty_nil, ↓reduceIte] at hr
  obtain ⟨⟨P, b'⟩, st1, m1, hrecv, hr⟩ := (bind_ran _ _ _ _ _ _).1 hr
  have hn1 := receiver sc st m (P, b') st1 m1 hn hrecv
  rw [ctx_bind_run] at hr
  split at hr
  · exact (miss P b' st1 m1 hrecv _ _ (by assumption)).elim
  · exact hk PUnit.unit sc st1 m1 out st' m' hn1 hr

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
