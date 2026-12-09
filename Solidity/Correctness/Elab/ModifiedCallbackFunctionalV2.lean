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

end Solidity.ModifiedCallbackClosureV2
