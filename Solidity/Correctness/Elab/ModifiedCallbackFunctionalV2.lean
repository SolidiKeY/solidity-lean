import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.UncheckedPublicEntryV2

namespace Solidity.ModifiedCallbackClosureV2

variable [FreshNames]

/-- The selected guarded arm is a leaf: its entire action uses no recursive
callback. This is a local arm fact, not a closed public callback triple. -/
def negationLeaf (C : Contract) (width : Nat) (dst arg : String) : ElabM (SProg C) :=
  UncheckedNegationProducerV2.produceRaw C default width dst arg

/-- Index the actual public callback triple without changing any action. -/
def toKnot (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist e => k.hoistCall e
  | .stmt s => k.statement s
  | .callRet f args res w t c rn sf => k.callRet f args res w t c rn sf

/-- The modified functional expressed using the original three-entry body.
Only the existing guarded negation case is replaced by a callback-free leaf. -/
def modifiedKnotF (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt s => fun sc (Γ,n) memo =>
    (match s with
    | .assign (.name d) (.unop .neg (.name a)) =>
      match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
      | some (.val .int w _), some (.val .int _ _) =>
        if sc.unchecked then negationLeaf C w d a else knotF C k (.stmt s)
      | _, _ => knotF C k (.stmt s)
    | _ => knotF C k (.stmt s)) sc (Γ,n) memo
  | i => knotF C k i

/-- Exact, unconditional correspondence of all three complete actions. This
identifies the functional; it does not assert that a recursive knot exists. -/
theorem step_correspondence (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    toKnot C (UncheckedPublicEntryV2.step C k) = modifiedKnotF C (toKnot C k) := by
  have base (s : RawStmt) : knotF C (toKnot C k) (.stmt s) =
      elabStmtPClosedWith C (UncheckedPublicEntryV2.callbacks C k) s := by
    dsimp only [knotF, toKnot, UncheckedPublicEntryV2.callbacks]
  funext i
  cases i with
  | hoist e =>
    dsimp only [toKnot, modifiedKnotF, UncheckedPublicEntryV2.step,
      UncheckedPublicEntryV2.callbacks, knotF]
  | callRet f args res w t c rn sf =>
    dsimp only [toKnot, modifiedKnotF, UncheckedPublicEntryV2.step,
      UncheckedPublicEntryV2.callbacks, knotF]
  | stmt s =>
    funext sc st memo
    rcases st with ⟨Γ,n⟩
    change UncheckedPublicEntryV2.statementWith C k s sc (Γ,n) memo = _
    rw [UncheckedPublicEntryV2.statementWith_dispatch]
    simp only [modifiedKnotF, base]
    split <;> (try simp_all only) <;> (try rfl)
    rename_i d a
    split <;> (try simp_all only) <;> (try rfl)
    rename_i unc
    cases ha : Semantics.lookupBy a Γ with
    | none => rfl
    | some ty =>
      cases ty <;> try (rfl)
      rename_i p w am
      cases p <;> try (rfl)
      cases hd : Semantics.lookupBy d Γ with
      | none => rfl
      | some ty =>
        cases ty <;> try (rfl)
        rename_i p dw dm
        cases p <;> try (rfl)
        dsimp only
        rw [UncheckedNegationProducerV2.withRawHook_run C _ Γ d a dw w n dm am sc memo unc hd ha]
        exact congrFun (congrFun (congrFun
          (UncheckedPublicEntryV2.producer_callback_independent C _ default w d a) sc)
            (Γ,n)) memo

/-- Reconstruct all public callbacks from their indexed complete actions. -/
def fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    UncheckedPublicEntryV2.Callbacks C where
  hoistCall := fun e => k (.hoist e)
  statement := fun s => k (.stmt s)
  callRet := fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)

omit [FreshNames] in
/-- Indexing and reconstructing the public triple loses no callback. -/
theorem fromKnot_toKnot (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    fromKnot C (toKnot C k) = k := by cases k; rfl

omit [FreshNames] in
/-- Reconstructing and indexing loses no complete indexed action. -/
theorem toKnot_fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    toKnot C (fromKnot C k) = k := by funext i; cases i <;> rfl

/-- The correspondence also reconstructs the exact public functional.
This transports one application, without supplying a recursive fixed point. -/
theorem step_fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    UncheckedPublicEntryV2.step C (fromKnot C k) = fromKnot C (modifiedKnotF C k) := by
  have h := congrArg (fromKnot C) (step_correspondence C (fromKnot C k))
  simpa only [fromKnot_toKnot, toKnot_fromKnot] using h

section Closure

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Stability of the original three-entry functional at any callback family
transfers to the modified functional: the only replaced arm is callback-free,
and every other complete action is the original one. -/
theorem modified_stable_of_stable (C : Contract) (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (h : ElabV2.Stable μ (knotF C) K) : ElabV2.Stable μ (modifiedKnotF C) K := by
  intro i sc
  cases i with
  | hoist e => exact h (.hoist e) sc
  | callRet f args res w t c rn sf => exact h (.callRet f args res w t c rn sf) sc
  | stmt s =>
    funext st memo
    rcases st with ⟨Γ,n⟩
    have hs := congrFun (congrFun (h (.stmt s) sc) (Γ,n)) memo
    show modifiedKnotF C _ (.stmt s) sc (Γ,n) memo = modifiedKnotF C K (.stmt s) sc (Γ,n) memo
    simp only [ReaderT.run] at hs
    simp only [modifiedKnotF]
    split
    · rename_i d a
      split
      all_goals
        cases Semantics.lookupBy a Γ with
        | none => exact hs
        | some ty =>
          cases ty <;> try exact hs
          rename_i p _ _
          cases p <;> try exact hs
          cases Semantics.lookupBy d Γ with
          | none => exact hs
          | some ty =>
            cases ty <;> try exact hs
            rename_i p _ _
            cases p <;> first | exact hs | rfl
    · exact hs

/-- The public triple read off the modified knot under the computable cut of
`μ`. Closure is conditional on stability (`measuredPublic_closed`). -/
def measuredPublic (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    UncheckedPublicEntryV2.Callbacks C :=
  fromKnot C (ElabV2.fix μ (modifiedKnotF C))

/-- Conditional closure: stability of the modified functional at its own
measured knot makes the measured triple a fixed point of the public `step`,
for all three complete actions. This does not discharge stability. -/
theorem measuredPublic_closed (μ : ElabV2.Call → ElabScope → α) (C : Contract)
    (h : ElabV2.Stable μ (modifiedKnotF C) (ElabV2.fix μ (modifiedKnotF C))) :
    measuredPublic μ C = UncheckedPublicEntryV2.step C (measuredPublic μ C) := by
  unfold measuredPublic
  rw [step_fromKnot, ← ElabV2.fix_fixed h]

/-- Any closed public triple at which the modified functional is stable is
the measured one; closure plus stability determines every complete action. -/
theorem measuredPublic_unique (μ : ElabV2.Call → ElabScope → α) (C : Contract)
    (k : UncheckedPublicEntryV2.Callbacks C) (hk : k = UncheckedPublicEntryV2.step C k)
    (h : ElabV2.Stable μ (modifiedKnotF C) (toKnot C k)) : k = measuredPublic μ C := by
  have hK : toKnot C k = modifiedKnotF C (toKnot C k) := by
    rw [← step_correspondence, ← hk]
  rw [← fromKnot_toKnot C k, ElabV2.fix_unique hK h]
  rfl

/-- The state in which the modified functional selects its callback-free leaf. -/
def Guarded (s : RawStmt) (sc : ElabScope) (Γ : ECtx) : Prop :=
  ∃ d a w dw am dm, s = .assign (.name d) (.unop .neg (.name a)) ∧ sc.unchecked = true ∧
    Semantics.lookupBy a Γ = some (.val .int w am) ∧
    Semantics.lookupBy d Γ = some (.val .int dw dm)

/-- Arm decomposition at any callback family `K`: only the differing arm is
discharged here. Hoist and call arms are the original ones; the statement arm is
required of the original functional only outside the guarded leaf, at the exact
context, counter and memo. -/
theorem modified_stable_of_arms (C : Contract) (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (hoistArm : ∀ e sc, (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc)
    (stmtArm : ∀ s sc Γ n memo, ¬ Guarded s sc Γ →
      knotF C (ElabV2.cut μ (μ (.stmt s) sc) K) (.stmt s) sc (Γ,n) memo =
        knotF C K (.stmt s) sc (Γ,n) memo)
    (callArm : ∀ f args res w t c rn sf sc,
      (knotF C (ElabV2.cut μ (μ (.callRet f args res w t c rn sf) sc) K)
          (.callRet f args res w t c rn sf)).run sc =
        (knotF C K (.callRet f args res w t c rn sf)).run sc) :
    ElabV2.Stable μ (modifiedKnotF C) K := by
  intro i sc
  cases i with
  | hoist e => exact hoistArm e sc
  | callRet f args res w t c rn sf => exact callArm f args res w t c rn sf sc
  | stmt s =>
    funext st memo
    rcases st with ⟨Γ,n⟩
    show modifiedKnotF C _ (.stmt s) sc (Γ,n) memo = modifiedKnotF C K (.stmt s) sc (Γ,n) memo
    by_cases g : Guarded s sc Γ
    · obtain ⟨d, a, w, dw, am, dm, rfl, unc, ha, hd⟩ := g
      simp only [modifiedKnotF, ha, hd, unc, if_true]
    · have hs := stmtArm s sc Γ n memo g
      simp only [modifiedKnotF]
      split
      · rename_i d a
        split
        all_goals
          cases Semantics.lookupBy a Γ with
          | none => exact hs
          | some ty =>
            cases ty <;> try exact hs
            rename_i p _ _
            cases p <;> try exact hs
            cases Semantics.lookupBy d Γ with
            | none => exact hs
            | some ty =>
              cases ty <;> try exact hs
              rename_i p _ _
              cases p <;> first | exact hs | rfl
      · exact hs

end Closure

end Solidity.ModifiedCallbackClosureV2
