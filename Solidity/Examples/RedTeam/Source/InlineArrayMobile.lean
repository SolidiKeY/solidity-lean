import Solidity.Examples.RedTeam.Source.Run

/-!
# Inline arrays take the common type of the elements' mobile types

Claim (solc 0.8.30, `docs/types/reference-types.rst` lines 290-292): the
base type of an inline array is the type of its first element such that all
other elements can be implicitly converted to it; for literals that is the
mobile type.  So `[1,-1]` (mobile types `uint8` and `int8`) is a type error,
`[int8(1),-1]` has base type `int8`, and `[1,2]` has base type `uint8`.

Historical bug `bde48551` let `STy.common` convert a raw first rational to the
next mobile type and admitted `[1,-1]`; `bcecaa13` repaired it with a
mobile-to-mobile check (`Solidity/Source/ExpressionTyping.lean`, `STy.common`).
These pins guard that repair, both at the level of `STy.commonOf` and for the
whole text through the checked parser, resolution and elaboration.
-/

namespace Solidity.Examples.RedTeam.Source.InlineArrayMobile
open Solidity.Source

/-- Parse, resolve and elaborate `src` (legacy pipeline); `true` when accepted. -/
def accepts (src : String) : Bool :=
  match Solidity.Frontend.Checked.parse src.toUTF8.toList with
  | .error _ => false
  | .ok u => (elaborate (resolveUnit { pipeline := .legacy } u)).isSome

/-- `int8`. -/
def i8 : IntTy := ⟨true, 8, by decide⟩
/-- `uint8`. -/
def u8 : IntTy := ⟨false, 8, by decide⟩

/-- The element type of `[1,-1]`: no common type of `uint8` and `int8`. -/
theorem common_one_minusOne :
    STy.commonOf (fun _ _ => false) (fun _ => true) (.rational (Q.ofInt 1)) [.rational (Q.ofInt (-1))]
      = none := by decide

/-- The element type of `[int8(1),-1]` is `int8`. -/
theorem common_int8_minusOne :
    STy.commonOf (fun _ _ => false) (fun _ => true) (.int i8) [.rational (Q.ofInt (-1))]
      = some (.int i8) := by decide

/-- The element type of `[1,2]` is `uint8`. -/
theorem common_one_two :
    STy.commonOf (fun _ _ => false) (fun _ => true) (.rational (Q.ofInt 1)) [.rational (Q.ofInt 2)]
      = some (.int u8) := by decide

/-- `contract Inline { function f() external pure returns (int8) { return [1,-1][0]; } }`: rejected. -/
def srcBad : String :=
  "contract Inline { function f() external pure returns (int8) { return [1,-1][0]; } }"

/-- `contract Inline { function f() external pure returns (int8) { return [int8(1),-1][0]; } }`: accepted. -/
def srcInt8 : String :=
  "contract Inline { function f() external pure returns (int8) { return [int8(1),-1][0]; } }"

/-- `contract Inline { function f() external pure returns (uint8) { return [1,2][0]; } }`: accepted. -/
def srcSame : String :=
  "contract Inline { function f() external pure returns (uint8) { return [1,2][0]; } }"

#guard accepts srcBad == false
#guard accepts srcInt8
#guard accepts srcSame

end Solidity.Examples.RedTeam.Source.InlineArrayMobile
