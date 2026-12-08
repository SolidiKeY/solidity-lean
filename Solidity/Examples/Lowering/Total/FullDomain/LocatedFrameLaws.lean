import Solidity.Correctness.Lowering.Total.Decode.FullDomain.LocatedFrameLaws

namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocatedFrames.Controls
open FunctionTypeDecode

private def frame (L : ECtx)
    (locations : List ReferenceLocation.Packet.Entry) : Input :=
  ⟨unresolved WithMetadata.Occurrence
    (⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
      { funs := [] }, ⟨(L, 0), {}⟩⟩, none⟩ : Request), locations⟩

private def duplicates : ECtx :=
  [("same", .mem (.array .bool) []), ("same", .mem (.array .bool) [])]

private def located : Input :=
  frame duplicates [⟨.caller, 0, .memory⟩, ⟨.caller, 1, .calldata⟩]

example (refs : Refs) (E : Source.Env) (scope : Option String) :
    locals refs E scope (frame [] []) .caller = some [] := rfl

/-- Equal names retain distinct positional location packets. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    locals refs E scope located .caller =
      some [("same", .array .memory .bool none),
            ("same", .array .calldata .bool none)] := rfl

example (refs : Refs) (E : Source.Env) (scope : Option String) :
    slot refs E scope located .caller 1 = some (.array .calldata .bool none) := rfl

private def missingSecond : Input :=
  frame duplicates [⟨.caller, 0, .memory⟩]

/-- This packet refusal is reached because the frozen route also refuses. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    StorageReading.slot refs E scope missingSecond.base .caller 1 = none ∧
    ReferenceLocation.Packet.read missingSecond .caller 1 = none ∧
    slot refs E scope missingSecond .caller 1 = none ∧
    locals refs E scope missingSecond .caller = none := ⟨rfl, rfl, rfl, rfl⟩

private def wrongOwner : Input :=
  frame duplicates [⟨.caller, 0, .memory⟩, ⟨.callee, 1, .calldata⟩]

example (refs : Refs) (E : Source.Env) (scope : Option String) :
    ReferenceLocation.Packet.read wrongOwner .caller 1 = none ∧
    locals refs E scope wrongOwner .caller = none := ⟨rfl, rfl⟩

/-- A missing packet cannot displace an existing storage success. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    slot refs E scope (frame [("xs", .alias (.array .bool) [])] []) .caller 0 =
      some (.array .storage .bool none) := by
  apply slot_frozen
  rfl

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocatedFrames.Controls
