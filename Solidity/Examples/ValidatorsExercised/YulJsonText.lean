import Solidity.Correctness.Frontend.ValidatorsExercised.YulJsonText

/-! Controls for the `JsonText` clauses of `YulChecks`: each raw-text Yul
checker accepts well-formed text and refuses malformed JSON. -/
namespace Solidity.Examples.ValidatorsExercised.YulJsonText
open Lean Solidity.Frontend.YulJson

private def env : Solidity.Yul.ExprEnv [] [] 0 := ⟨[], [], []⟩
private def table : DeclarationTable [] := ⟨[], by decide⟩
private def input : MetadataWords.Input table [] :=
  ⟨⟨by intro name present; cases present⟩⟩
private def rawBlock : String := r#"{"nodeType":"YulBlock","statements":[]}"#
private def rawNumber : String :=
  r#"{"nodeType":"YulLiteral","type":"","kind":"number","value":"1"}"#
private def rawSafe : String :=
  r#"{"nodeType":"InlineAssembly","evmVersion":"osaka","externalReferences":[],"flags":["memory-safe"],"src":"0:0:0","AST":{"nodeType":"YulBlock","statements":[]}}"#
/-- Malformed JSON: an unterminated object. -/
private def bad : String := "{"

-- accepted text
#guard (checkExpressionText env rawNumber).isOk
#guard (parseBlockText rawBlock).isOk
#guard (checkBlockShapeText rawBlock).isOk
#guard (ScopedJson.checkText input [] [] rawSafe).isOk
#guard (ForwardJson.checkText input [] [] rawSafe).isOk
#guard (BuiltinGuard.checkJsonText input [] [] rawSafe).isOk
#guard (Words.checkText [] rawSafe).isOk
-- malformed JSON is refused
#guard (Json.parse bad).toOption.isNone
#guard (checkExpressionText env bad).toOption.isNone
#guard (parseBlockText bad).toOption.isNone
#guard (checkBlockShapeText bad).toOption.isNone
#guard (ScopedJson.checkText input [] [] bad).toOption.isNone
#guard (ForwardJson.checkText input [] [] bad).toOption.isNone
#guard (BuiltinGuard.checkJsonText input [] [] bad).toOption.isNone
#guard (Words.checkText [] bad).toOption.isNone

/-- A use: an accepted block's node is what `Json.parse` gives for its text. -/
example (raw : String) r (h : parseBlockText raw = .ok r) : Json.parse raw = .ok r.1 :=
  Solidity.Frontend.ValidatorsExercised.yulParseBlockText raw r h

end Solidity.Examples.ValidatorsExercised.YulJsonText
