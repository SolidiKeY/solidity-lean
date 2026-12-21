import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand

namespace Solidity.Examples.Lowering.Total.FullDomain.LocalSites
open Solidity.Correctness.Lowering.Total
open Decode.FullDomain.V2

private def text := "function(noncanonical spelling)"

private def locals : ECtx :=
  [("same", .val .uint 256 [("k#" ++ text, 0), ("noise", 0), ("k#" ++ text, 9)]),
   ("same", .val .uint 256 [("k#" ++ text, 0)]),
   ("empty", .store)]

private def request : Request :=
  { Decode.FullDomain.FunctionMutability.request .pure with
    input := { (Decode.FullDomain.FunctionMutability.request .pure).input with
      before := ⟨(locals, 0), {}⟩ }
    callee := some ⟨{ params := [], body := [] }, [], false, false, locals, [], 0⟩ }

private theorem markerPrefix : ("k#" ++ text).startsWith "k#function(" = true := by
  change "k#function(noncanonical spelling)".startsWith "k#function(" = true
  rw [FunctionTypeParserLaws.Str.startsWith_mk]
  decide +kernel

private theorem markerDrop : ("k#" ++ text).drop ("k".length + 1) = text := by
  change "k#function(noncanonical spelling)".drop 2 = "function(noncanonical spelling)"
  rw [FunctionTypeParserLaws.Str.drop_mk]
  rfl

private theorem noisePrefix : "noise".startsWith "k#function(" = false := by
  rw [FunctionTypeParserLaws.Str.startsWith_mk]
  decide +kernel

private theorem missingPrefix : ("k#" ++ text).startsWith "missing#function(" = false := by
  change "k#function(noncanonical spelling)".startsWith "missing#function(" = false
  rw [FunctionTypeParserLaws.Str.startsWith_mk]
  decide +kernel

private theorem missingNoise : "noise".startsWith "missing#function(" = false := by
  rw [FunctionTypeParserLaws.Str.startsWith_mk]
  decide +kernel

/-- Repeated names and texts preserve both owners, both slots and both rows.
The noncanonical marker text is returned verbatim. -/
example : localSites request "k" =
    [(⟨.caller, 0, 0, "k"⟩, text), (⟨.caller, 0, 2, "k"⟩, text),
     (⟨.caller, 1, 0, "k"⟩, text), (⟨.callee, 0, 0, "k"⟩, text),
     (⟨.callee, 0, 2, "k"⟩, text), (⟨.callee, 1, 0, "k"⟩, text)] := by
  simp [localSites, localCandidates, tableSites, localTable, localMarker, request,
    locals, LocalTy.shape, List.zipIdx, List.filterMap, fnRow?, Function.comp_def,
    markerPrefix, markerDrop, noisePrefix]

/-- An unrelated key does not read the marker. -/
example : localSites request "missing" = [] := by
  simp [localSites, localCandidates, tableSites, localTable, localMarker, request,
    locals, LocalTy.shape, List.zipIdx, List.filterMap, fnRow?, Function.comp_def,
    missingPrefix, missingNoise]

/-- An absent callee contributes nothing, although the caller still has sites. -/
example : localSites { request with callee := none } "k" =
    [(⟨.caller, 0, 0, "k"⟩, text), (⟨.caller, 0, 2, "k"⟩, text),
     (⟨.caller, 1, 0, "k"⟩, text)] := by
  simp [localSites, localCandidates, tableSites, localTable, localMarker, request,
    locals, LocalTy.shape, List.zipIdx, List.filterMap, fnRow?, Function.comp_def,
    markerPrefix, markerDrop, noisePrefix]

/-- Empty caller and callee tables enumerate no positions. -/
example : localSites
    { request with
      input := { request.input with before := ⟨([], 0), {}⟩ }
      callee := some ⟨{ params := [], body := [] }, [], false, false, [], [], 0⟩ } "k" =
    [] := by decide +kernel

/-- Slot overflow, row overflow and an existing empty shape all refuse. -/
example :
    localMarker request ⟨.caller, 3, 0, "k"⟩ = none ∧
    localMarker request ⟨.callee, 0, 3, "k"⟩ = none ∧
    localMarker request ⟨.caller, 2, 0, "k"⟩ = none := by decide +kernel

/-- A supplied key list may omit all successful keys. -/
example : localSitesForKeys request ["missing"] = [] := by
  simp [localSitesForKeys, localSites, localCandidates, tableSites, localTable,
    localMarker, request, locals, LocalTy.shape, List.zipIdx, List.filterMap,
    fnRow?, Function.comp_def, missingPrefix, missingNoise]

/-- Duplicate supplied keys preserve the list's repetitions. -/
example : localSitesForKeys request ["k", "k"] =
    localSites request "k" ++ localSites request "k" := by
  simp only [localSitesForKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- An arbitrary successful callee site is covered without any caller activity
or complete-key-set premise. -/
example (r : Request) (slot row : Nat) (key text : String)
    (h : localMarker r ⟨.callee, slot, row, key⟩ = some text) :
    (⟨.callee, slot, row, key⟩, text) ∈ localSitesForKeys r [key] :=
  (mem_localSitesForKeys r [key] _ text).mpr ⟨by simp, h⟩

end Solidity.Examples.Lowering.Total.FullDomain.LocalSites
