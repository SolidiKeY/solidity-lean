import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Lowering.V07.AddressConversions
import Solidity.Frontend.Checked.Check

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

private def decoded : List (String × Source.STy) :=
  [("same", .array .memory .bool none), ("same", .array .calldata .bool none)]

/-- The executed duplicate frame supplies every original indexed observation. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    ∃ L, localTable located.base.request .caller = some L ∧ decoded.length = L.length ∧
      ∀ j name ty, decoded[j]? = some (name, ty) →
        (L[j]?).map Prod.fst = some name ∧ slot refs E scope located .caller j = some ty :=
  locals_index refs E scope located .caller decoded rfl

/-- Complete computed indexed conditions reconstruct the actual frame. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    locals refs E scope located .caller = some decoded := by
  apply (locals_iff_indexed refs E scope located .caller decoded).mpr
  refine ⟨duplicates, rfl, rfl, ?_, ?_⟩
  · intro j
    cases j with
    | zero => rfl
    | succ j => cases j <;> rfl
  · intro j name ty h
    cases j with
    | zero =>
      have he : ("same", Source.STy.array .memory .bool none) = (name, ty) := Option.some.inj h
      cases he
      rfl
    | succ j =>
      cases j with
      | zero =>
        have he : ("same", Source.STy.array .calldata .bool none) = (name, ty) := Option.some.inj h
        cases he
        rfl
      | succ j => cases h

/-- An executed frozen primitive frame retains its original indexed output. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    ∃ ty, [("b", Source.STy.bool)][0]? = some ("b", ty) ∧
      slot refs E scope (frame [("b", .val .bool 256 [])] []) .caller 0 = some ty :=
  frozen_original_index refs E scope _ .caller [("b", .bool)] rfl
    [("b", .val .bool 256 [])] rfl 0 "b" _ rfl

/-- The executed entry has the exact caller context exposed by the laws. -/
example (refs : Refs) :
    ∃ e, entry Decode.tablesT [] refs located = some e ∧
      e.1.locals = [] ∧ e.1.scope = some contractName ∧
      e.1.rets = [] ∧ e.1.msgValue = true ∧ e.2.1 = .body := by
  have run : ∃ e, entry Decode.tablesT [] refs located = some e := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := run
  obtain ⟨u, L, s, original, hu, ho, hlen, hn, ht, hs, heq⟩ :=
    (entry_iff_indexed Decode.tablesT [] refs located e).mp he
  have hs' : s = (⟨[], true⟩ : Decode.Metadata.Slots) := (Option.some.inj hs).symm
  subst s
  refine ⟨e, he, ?_⟩
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocatedFrames.Controls
