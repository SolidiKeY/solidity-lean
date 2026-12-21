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

/-! Kernel controls for finite positional projections, not decoder completeness
or an association between the independent Source frame and runtime locals. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.SourceLocationLaws

open Solidity Solidity.Correctness.Lowering Solidity.Correctness.Lowering.Total
open Decode.FullDomain Decode.FullDomain.V2 Decode.FullDomain.Overflow
open ReferenceLocation

private def frame (E : Source.Env) (types : List Source.STy) :
    LoopExhaustionReference.Program :=
  .ofSource ⟨E, [], false, .body, types, types, .nil⟩

private def types (loc : Source.DataLoc) : List Source.STy :=
  [.bool, .array loc .bool none, .bool, .array loc .bool none]

private def locals : ECtx :=
  [("primitive", .val .bool), ("same", .mem (.array .bool)),
   ("primitive", .val .bool), ("same", .mem (.array .bool))]

private def base : V2.Input WithMetadata.Occurrence :=
  let r := ReferenceLocation.request .memory
  unresolved WithMetadata.Occurrence
    { r with input := { r.input with before := ⟨(locals, 0), {}⟩ } }

private def packet (E : Source.Env) (loc : Source.DataLoc) : Packet.Input :=
  SourceLocationProjection.input base (frame E (types loc))

/-- `bool, bool[] memory, bool, bool[] memory` retains indices 1 and 3. -/
theorem primitive_gaps (E : Source.Env) :
    (packet E .memory).locations = [⟨.caller, 1, .memory⟩, ⟨.caller, 3, .memory⟩] := rfl

/-- Repeated equal array types remain separately selectable at both positions. -/
theorem repeated_positions (E : Source.Env) :
    Packet.selected (packet E .memory) .caller 1 = [⟨.caller, 1, .memory⟩] ∧
    Packet.selected (packet E .memory) .caller 3 = [⟨.caller, 3, .memory⟩] ∧
    Packet.read (packet E .memory) .caller 1 = some .memory ∧
    Packet.read (packet E .memory) .caller 3 = some .memory := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (SourceLocationProjection.selected_eq_singleton base _ _ _ _).mpr
      ⟨rfl, rfl, rfl, .array .memory .bool none, rfl, rfl⟩
  · exact (SourceLocationProjection.selected_eq_singleton base _ _ _ _).mpr
      ⟨rfl, rfl, rfl, .array .memory .bool none, rfl, rfl⟩
  · exact (SourceLocationProjection.read_eq_some base _ _ _ _).mpr
      ⟨rfl, locals, "same", .mem (.array .bool), .array .memory .bool none,
        rfl, rfl, rfl, rfl, rfl⟩
  · exact (SourceLocationProjection.read_eq_some base _ _ _ _).mpr
      ⟨rfl, locals, "same", .mem (.array .bool), .array .memory .bool none,
        rfl, rfl, rfl, rfl, rfl⟩

/-- The identical actual request accepts independently supplied calldata locations. -/
theorem calldata_positions (E : Source.Env) :
    Packet.project (packet E .memory) = Packet.project (packet E .calldata) ∧
    Packet.read (packet E .calldata) .caller 1 = some .calldata ∧
    Packet.read (packet E .calldata) .caller 3 = some .calldata := ⟨rfl, rfl, rfl⟩

/-- Original indices 0 and 2 have primitive types, hence no location annotations. -/
theorem primitive_refusal (E : Source.Env) :
    Packet.selected (packet E .memory) .caller 0 = [] ∧
    Packet.read (packet E .memory) .caller 0 = none ∧
    Packet.read (packet E .memory) .caller 2 = none := by
  refine ⟨?_, ?_, ?_⟩
  · apply (SourceLocationProjection.selected_eq_nil base _ _ _).mpr
    rintro ⟨_, ty, loc, hi, hl⟩
    have he : Source.STy.bool = ty := Option.some.inj hi
    subst ty
    cases hl
  · exact SourceLocationProjection.read_without_location base _ _ _ .bool rfl rfl
  · exact SourceLocationProjection.read_without_location base _ _ _ .bool rfl rfl

/-- Absent indices are refused; no position is synthesized by filtering. -/
theorem absent_both (E : Source.Env) :
    Packet.selected (packet E .memory) .caller 4 = [] ∧
    Packet.read (packet E .memory) .caller 4 = none := ⟨rfl, rfl⟩

/-- A Source slot at 3 cannot fill an actual request whose table ends at 0. -/
theorem absent_original (E : Source.Env) :
    let i := SourceLocationProjection.input (ReferenceLocation.input .memory)
      (frame E (types .memory))
    Packet.selected i .caller 3 = [⟨.caller, 3, .memory⟩] ∧
    Packet.read i .caller 3 = none := by
  refine ⟨rfl, ?_⟩
  exact SourceLocationProjection.read_absent_local _ _ _ _ _ rfl rfl

/-- An actual local at 3 cannot fill a Source frame that ends at 0. -/
theorem absent_source (E : Source.Env) :
    Packet.read (SourceLocationProjection.input base (frame E [.bool])) .caller 3 = none :=
  SourceLocationProjection.read_absent_source _ _ _ _ rfl

/-- Memory locals reject storage locations even when Source selection succeeds. -/
theorem incompatible_storage (E : Source.Env) :
    Packet.selected (packet E .storage) .caller 1 = [⟨.caller, 1, .storage⟩] ∧
    Packet.read (packet E .storage) .caller 1 = none := by
  refine ⟨rfl, ?_⟩
  exact SourceLocationProjection.read_incompatible base _ _ _ locals "same"
    (.mem (.array .bool)) (.array .storage .bool none) .storage rfl rfl rfl rfl rfl

/-- A primitive original local rejects a located Source type at the same index. -/
theorem incompatible_primitive (E : Source.Env) :
    Packet.read (SourceLocationProjection.input base
      (frame E [.array .memory .bool none])) .caller 0 = none := rfl

private def calleeBase : V2.Input WithMetadata.Occurrence :=
  { base with request := { base.request with
      callee := some ⟨{ params := [], body := [] }, [], false, false, locals, [], 0⟩ } }

/-- Both original tables exist: refusal here tests owner selection, not table absence. -/
theorem wrong_owner_with_tables (E : Source.Env) :
    let i := SourceLocationProjection.input calleeBase (frame E (types .memory))
    localTable calleeBase.request .caller = some locals ∧
    localTable calleeBase.request .callee = some locals ∧
    Packet.selected i .caller 1 = [] ∧
    Packet.read i .caller 1 = none ∧
    Packet.read i .callee 1 = some .memory := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  exact SourceLocationProjection.read_wrong_owner _ _ _ _ (by decide)

/-- Missing callee tables are refused as well. -/
theorem absent_table (E : Source.Env) :
    Packet.read (packet E .memory) .callee 1 = none :=
  SourceLocationProjection.read_no_table _ _ _ _ rfl

end Solidity.Examples.Lowering.Total.FullDomain.SourceLocationLaws
