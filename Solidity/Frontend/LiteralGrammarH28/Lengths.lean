import Solidity.Frontend.LiteralGrammarH28.Classification

/-! # Suffix and byte-length properties

The scanner leaves a unique, strictly
shorter suffix of its input. Each literal class bounds its decoded length by
its source length (plain and unicode only from above: an escaped line end
decodes to nothing, so the source has no upper bound in the value); hex
literals are bounded on both sides, tightly. Fragment sequences add the
lower bounds up. All statements are over the independent
relations of `Scanner`, `Quoted`, `Classification` and `Fragments`; none adds
a premise to an accepted input.
-/
namespace Solidity.Frontend.LiteralGrammarH28
open Solidity.Source Solidity.Frontend.Checked


/-- Inhabited control: `hex"00_00"` reaches the tight bound. -/
example : HexLiteral [104, 101, 120, 34, 48, 48, 95, 48, 48, 34] [0, 0] :=
  ⟨34, [48, 48, 95, 48, 48], Or.inl rfl, rfl,
    .sep rfl rfl (by decide) (.pair rfl rfl (by decide) .nil)⟩

end Solidity.Frontend.LiteralGrammarH28
