import Solidity.Correctness.Lowering.Total.Versions.CalleeBinding.Functions

namespace Solidity.Examples.Lowering.Total.MetadataRepresentation

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Decode.MetadataRepresentation

private def emptyRequest : Request :=
  ⟨{ vars := [] },
    ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [], { funs := [] }, ⟨([], 0), {}⟩⟩, none⟩

/-- Positive control: exact fixed-decoder success, not just preservation of
refusals. The generated resolution has the declared pipeline. -/
example : (publish emptyRequest).sourceOutcome.isSome = true ∧
    (publish emptyRequest).unitOutcome.isSome = true ∧
    ((publish emptyRequest).resolution.map (·.pipeline)) = some .legacy := ⟨rfl, rfl, rfl⟩

/-- A successful body does not validate the enum table. The empty entry is
retained verbatim and both the unit and source refusals remain visible. -/
private def emptyEnum (input : ProductionInput) : Request :=
  ⟨{ vars := [], enums := [("E", [])] }, { input with raw := [] }, none⟩

example (input : ProductionInput) :
    (emptyEnum input).success ⟨[], input.before⟩ ∧
    (publish (emptyEnum input)).retained.contract.enums = [("E", [])] ∧
    (publish (emptyEnum input)).unitOutcome = none ∧
    (publish (emptyEnum input)).sourceOutcome = none := by
  refine ⟨Decode.SuccessfulContext.empty_run input, rfl, rfl, ?_⟩
  change Decode.decode (emptyEnum input) = none
  unfold Decode.decode
  split <;> rfl

/-- Mix a reference state cell, transient cell, structs, constructor, function
metadata and an arbitrary caller context. Production ignores these
for an empty body; the metadata publication must retain them all. -/
private def mixedContract : Contract :=
  { vars := [("t", .prim .uint), ("xs", .ref (.array (.prim .uint)))]
    transientRoots := ["t"]
    funs := [("alias", {
      sourceDecl := some {
        declaration := some 7
        name := "original"
        signature := some "original(uint256[])"
        callable := .local .internalFn }
      params := [("p", .ref (.array (.prim .uint)))]
      paramLocs := [("p", .memory)]
      rets := [("ret", .ref (.array (.prim .uint)))]
      retMem := true
      body := [] })]
    enums := [("Empty", []), ("Mode", ["Off", "On"])]
    widths := [("t", 8), ("xs[]", 16)]
    ctor := some { params := [], body := [] }
    inits := [("t", .num 1)]
    structs := [("S", "S")]
    errors := [("Failure", { params := [], body := [] })]
    evalOrder := ⟨true, false, true⟩ }

private def mixed (input : ProductionInput) : Request :=
  ⟨mixedContract, { input with raw := [], returnSlots := some ["ret"] }, none⟩

example (input : ProductionInput) :
    (mixed input).success ⟨[], input.before⟩ ∧
    (publish (mixed input)).retained = mixed input ∧
    (publish (mixed input)).sourceOutcome = none ∧
    (publish (mixed input)).unitOutcome = none ∧
    (publish (mixed input)).settings.pipeline = .viaIR ∧
    scheduleAligned (mixed input) = false :=
  ⟨Decode.SuccessfulContext.empty_run { input with returnSlots := some ["ret"] },
    rfl, rfl, rfl, rfl, rfl⟩

/-- A retained function-type marker and caller memo are not erased when the
fixed stage-1 local decoder refuses that context. -/
private def functionLocal : Request :=
  { emptyRequest with input := { emptyRequest.input with before :=
      ⟨([("f", .val .uint 256 [("#function(uint)returns(uint)", 0)])], 4),
        { starts := [("callee", 2)] }⟩ } }

example : functionLocal.success ⟨[], functionLocal.input.before⟩ ∧
    (publish functionLocal).sourceOutcome = none ∧
    (publish functionLocal).retained.input.before = functionLocal.input.before :=
  ⟨Decode.SuccessfulContext.empty_run functionLocal.input, rfl, rfl⟩

/-- Arbitrary callee metadata and caller context survive publication, including
constructor/reference/return metadata; the caller-only decoder still refuses. -/
example (r : Request) (c : CalleeRequest) :
    let q := { r with callee := some c }
    (publish q).retained.callee = some c ∧
    (publish q).retained.input = r.input ∧
    (publish q).sourceOutcome = none := ⟨rfl, rfl, rfl⟩

example (input : ProductionInput) :
    ∃ r : Request, ∃ o : ProductionOutput, r.success o ∧ CoverageGap r :=
  successful_refusal input

end Solidity.Examples.Lowering.Total.MetadataRepresentation
