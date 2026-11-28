import Solidity.Frontend.Import

/-!
# Constant substitution changes quoted loop-invariant bytes

Claim: with `uint constant A = 1`, the loop clause `invariant b == "A"`
for a `bytes32 b` is rewritten to `invariant b == "uint(1)"`.
Culprit: `resolveSpecTokens` (Solidity/Frontend/SolcJson/Body.lean:630),
called before loop parsing by `loopSpec` (same file:2672). The tokenizer
has no quoted-string state. Suggested fix: resolve identifiers in parsed
specification syntax, preserving literal bytes, or tokenize quoted literals
atomically. Do not substitute within them.

These are executable checks of the translation functions on the fixture's
clause text, plus typed loop admission controls. They do not refute a headline or endpoint theorem.
-/

namespace Solidity.Examples.RedTeam.Frontend.QuotedInvariant

open Solidity.Frontend
open Lean (Json)

solc_import "QuotedInvariant.ast.json" hash 0x64b1c0861b84b61d
  as Imported.QuotedInvariant

#guard Imported.QuotedInvariant.report.any fun row =>
  row.sourceName == "f" && row.status == .elaborated

private def original := "invariant b == \"A\""
private def changed := "invariant b == \"uint(1)\""

#guard resolveSpecConstants [("A", 1)] [] original == changed

private def loopNode : Json := Json.mkObj
  [("loopSpec", .arr #[.str original])]

#guard ((loopSpec loopNode).run { specConstants := [("A", 1)] }).toOption.map
  Prod.fst == some ("/// @custom:key " ++ changed ++ "\n")

/-- Solidity loops with the original and rewritten fixed-byte invariants. -/
def Clauses : Contract := contract!{
  function original(bytes32 b) public pure {
    /// @custom:key invariant b == "A"
    while (false) {}
  }
  function changed(bytes32 b) public pure {
    /// @custom:key invariant b == "uint(1)"
    while (false) {}
  }
}

/-- Solidity pads fixed bytes on the right: the source and substituted values differ. -/
theorem literal_values_differ :
    bytesAlign 32 [65] ≠ bytesAlign 32 [117, 105, 110, 116, 40, 49, 41] := by
  intro h
  have different : (bytesAlign 32 [65]).toOption ≠
      (bytesAlign 32 [117, 105, 110, 116, 40, 49, 41]).toOption := by decide
  exact different (congrArg Except.toOption h)

end Solidity.Examples.RedTeam.Frontend.QuotedInvariant
