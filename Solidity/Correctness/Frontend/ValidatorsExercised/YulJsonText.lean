import Solidity.Interfaces.FrontendValidation

/-! Clauses 2-8 of `YulChecks`: every raw-text Yul checker that succeeds
parsed its input text to exactly the node it returns. -/
namespace Solidity.Frontend.ValidatorsExercised
open Lean Solidity.Frontend Solidity.Interfaces.FrontendValidation

/-- The shared shape: parse with `Json.parse`, run a node check, return the node. -/
private theorem parseFirst {ε : Type} {P : Json → Type} (f : String → ε)
    (k : (j : Json) → Except ε (P j)) (raw : String) (r : (j : Json) × P j)
    (h : (do let j ← (Json.parse raw).mapError f; let c ← k j; pure ⟨j, c⟩ :
      Except ε ((j : Json) × P j)) = .ok r) : Json.parse raw = .ok r.1 := by
  cases hp : Json.parse raw with
  | error e => simp [hp, Except.mapError, bind, Except.bind] at h
  | ok j =>
    simp only [hp, Except.mapError, bind, Except.bind] at h
    cases hk : k j with
    | error e => simp [hk] at h
    | ok c => simp [hk, pure, Except.pure] at h; subst h; rfl

theorem yulCheckExpressionText {F X n} (E : Solidity.Yul.ExprEnv F X n) :
    JsonText (@YulJson.checkExpressionText F X n E) :=
  fun raw r h => parseFirst _ _ raw r h

theorem yulParseBlockText : JsonText YulJson.parseBlockText :=
  fun raw r h => parseFirst _ _ raw r h

theorem yulCheckBlockShapeText : JsonText YulJson.checkBlockShapeText :=
  fun raw r h => parseFirst _ _ raw r h

theorem yulScopedJsonCheckText {X table names}
    (input : @YulJson.MetadataWords.Input X table names) (outside locals : List String) :
    JsonText (@YulJson.ScopedJson.checkText X table names input outside locals) :=
  fun raw r h => parseFirst _ _ raw r h

theorem yulForwardJsonCheckText {X table names}
    (input : @YulJson.MetadataWords.Input X table names) (outside locals : List String) :
    JsonText (@YulJson.ForwardJson.checkText X table names input outside locals) :=
  fun raw r h => parseFirst _ _ raw r h

theorem yulBuiltinGuardCheckJsonText {X table names}
    (input : @YulJson.MetadataWords.Input X table names) (outside locals : List String) :
    JsonText (@YulJson.BuiltinGuard.checkJsonText X table names input outside locals) := by
  intro raw r h
  unfold YulJson.BuiltinGuard.checkJsonText at h
  cases hf : YulJson.ForwardJson.checkText input outside locals raw with
  | error e => simp [hf, Except.mapError, bind, Except.bind] at h
  | ok o =>
    have hp := yulForwardJsonCheckText input outside locals raw o hf
    simp only [hf, Except.mapError, bind, Except.bind] at h
    split at h
    · simp at h
    · simp [pure, Except.pure] at h; subst h; exact hp

theorem yulWordsCheckText (outside : List String) : JsonText (YulJson.Words.checkText outside) :=
  fun raw r h => parseFirst _ _ raw r h

/-- Clauses 2-8 of `YulChecks`, stated as written there. -/
theorem yulJsonText :
    (∀ F X n E, JsonText (@YulJson.checkExpressionText F X n E)) ∧
    JsonText YulJson.parseBlockText ∧ JsonText YulJson.checkBlockShapeText ∧
    (∀ X table names input outside locals, JsonText (@YulJson.ScopedJson.checkText X table names input outside locals)) ∧
    (∀ X table names input outside locals, JsonText (@YulJson.ForwardJson.checkText X table names input outside locals)) ∧
    (∀ X table names input outside locals, JsonText (@YulJson.BuiltinGuard.checkJsonText X table names input outside locals)) ∧
    (∀ outside, JsonText (YulJson.Words.checkText outside)) :=
  ⟨fun _ _ _ => yulCheckExpressionText, yulParseBlockText, yulCheckBlockShapeText,
    fun _ _ _ => yulScopedJsonCheckText, fun _ _ _ => yulForwardJsonCheckText,
    fun _ _ _ => yulBuiltinGuardCheckJsonText, yulWordsCheckText⟩

end Solidity.Frontend.ValidatorsExercised
