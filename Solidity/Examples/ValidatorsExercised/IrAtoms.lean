import Solidity.Correctness.Frontend.ValidatorsExercised.IrAtoms

/-!
# Controls for the `IrAtoms` conjunct

Accepted and refused inputs of the IR atoms whose specifications
`Solidity.Frontend.ValidatorsExercised.irAtoms` proves, and uses of that theorem.
-/
namespace Solidity.Examples.ValidatorsExercised.IrAtoms
open Solidity.SolcValidation.IrSyntax Solidity.Interfaces.FrontendValidation
open Solidity.Frontend.ValidatorsExercised

private def bytes? (s : String) : Option (List Nat) := (decodeString s.toList).map (List.map Fin.val)

/-! Escapes: simple, `\x`, and `\u` at one, two and three UTF-8 bytes. -/
#guard bytes? "a\\n\\t\\\\\\\"\\'b" == some [97, 10, 9, 92, 34, 39, 98]
#guard bytes? "\\r\\b\\f\\v" == some [13, 8, 12, 11]
#guard bytes? "\\x41\\xfF" == some [65, 255]
#guard bytes? "\\u0041" == some [0x41]
#guard bytes? "\\u00e9" == some [0xC3, 0xA9]
#guard bytes? "\\u20AC" == some [0xE2, 0x82, 0xAC]

/-! Malformed escapes and refused characters. -/
#guard bytes? "\\q" == none
#guard bytes? "\\x4z" == none
#guard bytes? "\\x4" == none
#guard bytes? "\\u12" == none
#guard bytes? "\\u12g4" == none
#guard bytes? "ab\\" == none
#guard bytes? "a\"b" == none
#guard bytes? "é" == none
#guard bytes? "a\nb" == none

/-! String words: 32 bytes fit, 33 do not. -/
#guard (stringWord (List.replicate 32 (65 : Fin 256))).isSome
#guard (stringWord (List.replicate 33 (65 : Fin 256))).isNone
#guard (LitTok.str (String.mk (List.replicate 32 'a'))).decode.isSome
#guard (LitTok.str (String.mk (List.replicate 33 'a'))).decode.isNone
#guard (LitTok.hex (List.replicate 33 0)).decode.isNone
#guard ((LitTok.str "a").decode.map Fin.val) == some (97 * 256 ^ 31)
#guard (LitTok.num (2 ^ 256)).decode.isNone

/-! Duplicate, shadowing and reserved names. -/
#guard (freshNames [] ["a", "b"]) matches .ok ()
#guard (freshNames [] ["a", "a"]) matches .error _
#guard (freshNames ["a"] ["a"]) matches .error _
#guard (freshNames [] ["let"]) matches .error _
#guard (freshNames [] ["add"]) matches .error _
#guard namesNodup [⟨"f", [], []⟩, ⟨"g", [], []⟩]
#guard !namesNodup [⟨"f", [], []⟩, ⟨"f", ["x"], []⟩]
#guard (findVar ["a", "b", "a"] "a").map Mem.index == some 0
#guard (findVar ["a", "b"] "c").isNone

/-! Uses of the theorem. -/
example : DecodedBytes "\\u20AC".toList [0xE2, 0x82, 0xAC] :=
  irAtoms.2.2.2.2.2.2.2.2.1 _ [0xE2, 0x82, 0xAC] (by rfl)

example : DecodedBytes [Char.ofNat 92, 'n'] [10] := irAtoms.2.2.2.2.2.2.2.1 'n' 10 rfl

example (bs : List (Fin 256)) (w : Word) (h : stringWord bs = some w) : bs.length ≤ 32 :=
  (irAtoms.2.2.1 bs w h).1

example (xs : List String) (h : freshNames [] xs = .ok ()) : xs.Nodup :=
  (irAtoms.2.2.2.2.2.1 [] xs h).1

end Solidity.Examples.ValidatorsExercised.IrAtoms
