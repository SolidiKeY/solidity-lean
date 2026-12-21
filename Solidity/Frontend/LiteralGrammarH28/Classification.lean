import Solidity.Frontend.LiteralGrammarH28.Scanner

/-! # Literal classification and exact refusal boundaries

The independent value relations retain the existing raw unicode line/bidi
guards. They add neither a UTF8 validity check nor a scalar-value premise.
Numeric/EIP55 implementations remain unchanged.
-/
namespace Solidity.Frontend.LiteralGrammarH28
open Solidity.Source Solidity.Frontend.Checked

def hexPrefix : Bytes := [104, 101, 120]

def HexLiteral (raw out : Bytes) : Prop :=
  ∃ q body, IsQuote q ∧ raw = hexPrefix ++ quoteBytes q body ∧ HexBody body out

























end Solidity.Frontend.LiteralGrammarH28

