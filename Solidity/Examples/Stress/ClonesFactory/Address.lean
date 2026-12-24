import Solidity.Yul.World.CreationAddressing
import Solidity.Examples.Stress.ClonesFactory.Source
import Solidity.Tools.Run

/-!
# Stress test, ClonesFactory: the predicted address is the deployed one

`predicted` transcribes the return expression of `predictDeterministicAddress`, and
`initCode` that of `_initCode`. `deployed_at_predicted` says that the repository's CREATE2
step, run by the factory on that creation code, enters the constructor at `predicted`.
What ties the transcription to the imported source is evaluation, not a proof: the
interpreter runs the unchanged function on two inputs below. The general statement
about the source function is open (`Blockers.lean`).
-/

namespace Solidity.Examples.Stress.ClonesFactory
open Solidity.Yul.World Solidity.Tools
open Solidity.Source (beBytes wordBytes CallFrame)
open Solidity.Roadmap (Address Word Bytes Fixed)

/-- `_initCode(implementation)`: EIP-1167 creation code, 10 bytes of loader and the 45-byte proxy. -/
def initCode (implementation : Address) : Bytes :=
  [0x3d, 0x60, 0x2d, 0x80, 0x60, 0x0a, 0x3d, 0x39, 0x81, 0xf3,
   0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73] ++
  beBytes 20 implementation.val ++
  [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]

/-- `predictDeterministicAddress(implementation, salt)` of the factory at `self`. -/
def predicted (F : Fixed) (self implementation : Address) (salt : Word) : Address :=
  ⟨(F.hash ([0xff] ++ (beBytes 20 self.val ++
      (wordBytes salt ++ wordBytes (F.hash (initCode implementation)))))).val % 2 ^ 160,
    Nat.mod_lt _ (by decide)⟩

/-- The prediction is EIP-1014's address of the factory's creation code. -/
theorem predicted_eq_create2 (F : Fixed) (self implementation : Address) (salt : Word) :
    predicted F self implementation salt = create2Address F self salt (initCode implementation) := by
  simp only [predicted, create2Address, create2Input, List.append_assoc]

/-- **The predicted address is the deployed one**: when `create2` loads the factory's creation
code, the constructor runs at `predicted`, and the step ends as that run does. -/
theorem deployed_at_predicted {D : Source.Layout} {L T : Address → Source.SPath → Source.STy} {Memory : Type}
    (F : Fixed) (implementation : Address) (salt : Word) (port : BytePort Memory)
    (invoke : InitcodePort D L T) (entry : ObservedEffects D L T) (mem : Memory)
    (parent : CallFrame) (gas value offset size : Word)
    (prepared : ObservedEffects D L T) (answer : FrameAnswer D L T)
    (hs : parent.static = false)
    (hn : (entry.effects.execution.world.accounts parent.this).nonce < 2 ^ 64 - 1)
    (hl : port.load mem offset size = some (initCode implementation))
    (hp : prepareCreation entry parent.this = some prepared)
    (hi : invoke prepared gas (constructorFrame prepared.effects.execution parent
      (predicted F parent.this implementation salt) value) (initCode implementation) = some answer) :
    addressedCreation F (some salt) port invoke entry mem parent gas value offset size =
      some ⟨answer.outcome, finishCreation prepared (constructorFrame prepared.effects.execution parent
        (predicted F parent.this implementation salt) value) answer, rfl⟩ := by
  simp only [predicted_eq_create2] at hi ⊢
  exact addressedCreation_exact F (some salt) port invoke entry mem parent gas value offset size
    (initCode implementation) prepared answer hs hn hl hp hi

/-- Real Keccak-256 in the abstract fixed functions; the other fields are not read here. -/
def keccakFixed : Fixed := ⟨Solidity.Roadmap.Evm.withKeccak, fun bal _ a => bal a, 1, 0⟩

-- EIP-1014's first example: sender `0`, salt `0`, creation code `0x00`.
#guard (create2Address keccakFixed 0 0 [0]).val == 0x4D1A2e2bB4F88F0250f26Ffff098B0b30B26BF38

/-- Whether the interpreter, run on the imported function for the factory at `self`, returns `predicted`. -/
def runsToPredicted (self implementation : Address) (salt : Word) : Bool :=
  let tx := { selfAddress := PrimTy.ofIntD .uint self.val }
  match runReport ClonesFactory (freshState ClonesFactory tx) "predictDeterministicAddress"
      [.num implementation.val, .num salt.val] with
  | .ok lines => lines[1]? == some s!"returns {(predicted keccakFixed self implementation salt).val}"
  | .error _ => false

#guard runsToPredicted 0xd8da6bf26964af9d7eed9e03e53415d37aa96045 0xbebebebebebebebebebebebebebebebebebebebe 7
#guard runsToPredicted 0x00000000000000000000000000000000deadbeef 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 (2 ^ 256 - 1)

/-- info: 'Solidity.Examples.Stress.ClonesFactory.deployed_at_predicted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deployed_at_predicted

end Solidity.Examples.Stress.ClonesFactory
