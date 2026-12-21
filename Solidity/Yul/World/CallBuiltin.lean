import Solidity.Yul.Builtins
import Solidity.Yul.World.AdapterRules
/-! Intrinsic CALL-family operand binding to the existing world port.
The producer owes reachable code/account/context/static/world adequacy; arbitrary
FrameAnswer operations are NOT certified here. CompletedCall is retained even
when copiedMemory is none. callContinuation is only an optional normal view;
copy refusal still needs the enclosing physical/source-fault rollback adapter.
This is not a Yul runner, G01/G51/compiler or gas/resource certificate. -/
namespace Solidity.Yul.World
open Solidity.Source
open Solidity.Roadmap (Address Word)
variable {D : Layout} {L T : Address → Solidity.Source.SPath → STy} {Memory : Type}
/-- CALL-family operands address the low 160 bits, not a cleaned source local. -/
def calleeAddress (word : Word) : Address :=
  ⟨word.val % 2^160, Nat.mod_lt _ (by decide)⟩
def callContinuation (result : CompletedCall Memory D L T) :
    Option (Vector Word 1 × AdapterRules.Configuration Memory D L T) :=
  result.copiedMemory.map (fun memory => (#v[callFlag result.outcome],⟨result.observed,memory⟩))



end Solidity.Yul.World
