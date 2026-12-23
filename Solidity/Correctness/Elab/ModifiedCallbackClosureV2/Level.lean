import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Functional
import Solidity.Correctness.Elab.ModifiedCallbackFunctionalV2
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2.Stratified

/-!
# The recursive functional steps along its levels

A query's level is its scope's `callRank`, then its tier.  A call that enters a
declared callee (tier 0) reads only bodies at lower ranks; every other query
(tier 1) refines with the knot at its rank and reads the inlined self-calls
exactly.  Those are tier 0 unless the callee bears the name `callValueName`,
which the elaborator reserves for a call through a value: `guarded` refuses at a
scope that declares it, and is the functional itself at every other.
-/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree ElabV2 Stratified

/-- A query's level: the scope's rank, then the tier. -/
abbrev Level := (Nat × Nat × Nat) × Nat

/-- The `ctor` flag of a query. -/
def ctorOf : Call → Bool
  | .callRet _ _ _ _ _ c _ _ => c
  | _ => false

/-- A call that enters a declared callee, not a dispatch. -/
def directOf (sc : ElabScope) : Call → Bool
  | .callRet f _ _ _ _ c _ _ => c || (f != callValueName && sc.funs.any (·.1 == f))
  | _ => false

/-- The level of a query. -/
def level (C : Contract) (i : Call) (sc : ElabScope) : Level :=
  (sc.callRank C (ctorOf i), if directOf sc i then 0 else 1)

/-- No function in scope bears the name reserved for a call through a value. -/
def Unreserved (sc : ElabScope) : Bool := sc.funs.all (·.1 != callValueName)

theorem Near.unreserved {sc sc' : ElabScope} (h : Near sc sc') : Unreserved sc' = Unreserved sc := by
  have e (l : List (Name × FunDecl)) :
      l.all (·.1 != callValueName) = (l.map (·.1)).all (· != callValueName) := by
    rw [List.all_map]; rfl
  unfold Unreserved; rw [e, e, h.funs]

theorem rank_near (C : Contract) {sc sc' : ElabScope} (h : Near sc sc') {c : Bool}
    (hc : c = true → sc'.top = true) :
    sc'.callRank C c = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C c) (sc.callRank C) := by
  have hu : sc'.unframedCount C = sc.unframedCount C := by
    unfold ElabScope.unframedCount; rw [h.recs]
  unfold ElabScope.callRank
  have hl : sc'.funs.length = sc.funs.length := by simpa using congrArg List.length h.funs
  rw [hu, hl]
  cases ht' : sc'.top
  · have : c = false := by cases c with
      | false => rfl
      | true => rw [hc rfl] at ht'; cases ht'
    subst this
    cases ht : sc.top
    · exact .inl rfl
    · exact .inr (Prod.Lex.left _ _ (by decide))
  · rw [h.top ht']; exact .inl (by simp)

variable [FreshNames] (C : Contract)

/-- The knots compared at one query: exact below its level, refining at it. -/
structure Local (K K' : Knot Call (Call.Res C)) (i : Call) (sc : ElabScope) : Prop where
  below : ∀ j sc', WellFoundedRelation.rel (level C j sc') (level C i sc) → K j sc' = K' j sc'
  at_level : ∀ j sc', level C j sc' = level C i sc → ∀ st m, Below (K j sc' st m) (K' j sc' st m)

variable {C} {K K' : Knot Call (Call.Res C)} {i : Call} {sc : ElabScope}

omit [FreshNames] in
/-- A callee's body lies below every call that enters it. -/
theorem Local.body {f : String} {as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {t c n sf : Bool} (h : Local C K K' (.callRet f as res w t c n sf) sc) :
    BodyAgree sc f c K K' :=
  ⟨fun s sc' ht hb _ _ => by
    rw [h.below (.stmt s) sc' (Prod.Lex.left _ _ (callRank_body C sc sc' f c ht hb))]⟩

omit [FreshNames] in
/-- At the upper tier the knots refine near the scope, and agree at self-calls. -/
theorem Local.knotUp (h : Local C K K' i sc) (hu : Unreserved sc = true)
    (hc : ctorOf i = false) (hd : directOf sc i = false) : KnotUp C diverged sc K K' := by
  have hi : level C i sc = (sc.callRank C, 1) := by unfold level; rw [hc, hd]; rfl
  have key (j : Call) (sc' : ElabScope) (hn : Near sc sc')
      (hj : ctorOf j = true → sc'.top = true) : Up diverged sc' (K j) (K' j) := by
    have lower (hl : WellFoundedRelation.rel (level C j sc') (level C i sc)) :
        Up diverged sc' (K j) (K' j) := fun st m => .inr (by rw [h.below j sc' hl])
    rcases rank_near C hn hj with hr | hr
    · cases hdj : directOf sc' j with
      | true => exact lower (by
          rw [hi]; unfold level; rw [hr, hdj]; exact Prod.Lex.right _ (by decide))
      | false => exact h.at_level j sc' (by rw [hi]; unfold level; rw [hr, hdj]; rfl)
    · exact lower (by rw [hi]; exact Prod.Lex.left _ _ hr)
  exact {
    hoist := fun e sc' hn => key (.hoist e) sc' hn nofun
    stmt := fun s sc' hn => key (.stmt s) sc' hn nofun
    call := fun f as res w t c n sf sc' hn hj => key (.callRet f as res w t c n sf) sc' hn hj
    self := fun g as t sc' hn hg st m => by
      rw [h.below (.callRet g as none 256 t false false true) sc' ?_]
      have hv : g ≠ callValueName := by
        rintro rfl
        have hu' := hn.unreserved.trans hu
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hg
        have := List.all_eq_true.1 hu' p (List.mem_of_find?_eq_some hp)
        have hq := List.find?_some hp
        simp_all
      have hd : directOf sc' (.callRet g as none 256 t false false true) = true := by
        simpa [directOf, hv] using hg
      rw [hi]; unfold level; rw [hd]
      rcases rank_near C hn (c := false) nofun with hr | hr
      · dsimp only [ctorOf]; rw [hr]; exact Prod.Lex.right _ (by decide)
      · exact Prod.Lex.left _ _ hr }

/-- **The unmodified functional steps** at an unreserved scope. -/
theorem knotF_steps (h : Local C K K' i sc) (hu : Unreserved sc = true) :
    ∀ st m, Below (knotF C K i sc st m) (knotF C K' i sc st m) := by
  cases hd : directOf sc i with
  | true =>
    cases i with
    | hoist => cases hd
    | stmt => cases hd
    | callRet f as res w t c n sf =>
      refine knotF_call_up h.body fun hdyn => ?_
      exfalso
      simp only [directOf, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
        beq_iff_eq] at hd
      simp only [Dynamic, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
        bne_iff_ne] at hdyn
      rcases hd with hc | ⟨hf, p, hp, hpf⟩
      · rcases hdyn with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [hc] at h0 <;> cases h0
      · rcases hdyn with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hf h1
        · exact h1 p hp hpf
  | false =>
    cases i with
    | hoist e => exact knotF_hoist_up (h.knotUp hu rfl hd) e
    | stmt s => exact knotF_stmt_up (h.knotUp hu rfl hd) s
    | callRet f as res w t c n sf =>
      have hc : c = false := by cases c with
        | false => rfl
        | true => cases hd
      exact knotF_call_up h.body fun _ => h.knotUp hu hc hd

/-- **The modified functional steps** with the original one: its own arm is
callback-free. -/
theorem modifiedKnotF_steps (h : Local C K K' i sc) (hu : Unreserved sc = true) :
    ∀ st m, Below (ModifiedCallbackClosureV2.modifiedKnotF C K i sc st m)
      (ModifiedCallbackClosureV2.modifiedKnotF C K' i sc st m) := by
  have hs := knotF_steps h hu
  cases i with
  | hoist e => exact hs
  | callRet f as res w t c n sf => exact hs
  | stmt s =>
    rintro ⟨Γ, k⟩ m
    replace hs := hs (Γ, k) m
    simp only [ModifiedCallbackClosureV2.modifiedKnotF]
    split
    · next d a =>
      generalize lookupBy a Γ = ta
      generalize lookupBy d Γ = td
      rcases ta with _ | ⟨p, _, _⟩ | _ <;> rcases td with _ | ⟨q, _, _⟩ | _ <;>
        first
        | exact hs
        | (cases p <;> exact hs)
        | (cases p <;> cases q <;>
            first
            | exact hs
            | (dsimp only
               split
               · exact .inr rfl
               · exact hs))
    · exact hs

/-- The refusal at a scope that declares the reserved name. -/
def reservedName : String := "internal: a function bears the name reserved for a call through a value"

/-- The modified functional, refusing at a scope that declares the reserved name. -/
def guarded (C : Contract) (K : Knot Call (Call.Res C)) : Knot Call (Call.Res C) := fun i sc =>
  if Unreserved sc then ModifiedCallbackClosureV2.modifiedKnotF C K i sc
  else fun _ _ => .error reservedName

theorem guarded_steps (C : Contract) : Steps (level C) (guarded C) := by
  intro K K' i sc hlow hat st m
  unfold guarded
  split
  · exact modifiedKnotF_steps ⟨hlow, hat⟩ ‹_› st m
  · exact .inr rfl

/-- **The closed knot** of `guarded C`: the modified functional, refusing at a scope
that declares the reserved name. -/
noncomputable def closedKnot (C : Contract) : Knot Call (Call.Res C) := close (guarded_steps C)

/-- The closure equation at every unreserved scope, for every contract. -/
theorem closedKnot_eq (C : Contract) (i : Call) {sc : ElabScope} (h : Unreserved sc = true) :
    closedKnot C i sc = ModifiedCallbackClosureV2.modifiedKnotF C (closedKnot C) i sc := by
  have e : closedKnot C i sc = guarded C (closedKnot C) i sc :=
    congrFun (congrFun (close_eq (guarded_steps C)) i) sc
  rw [e]; unfold guarded; rw [if_pos h]

end Solidity.ElabRefine
