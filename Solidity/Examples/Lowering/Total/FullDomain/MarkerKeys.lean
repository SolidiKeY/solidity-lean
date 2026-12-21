import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand

namespace Solidity.Examples.Lowering.Total.FullDomain.MarkerKeys
open Solidity.Correctness.Lowering.Total
open Decode.FullDomain
open V2

private theorem malformed : fnTy? "function(" = true := by
  rw [FunctionTypeParserLaws.fnTy?_mk]
  decide +kernel

/-- Even an unterminated marker is covered; empty keys are not discarded. -/
example : ("", "function(") ∈ MarkerKeys.pairs [("#function(", 0)] := by
  apply (MarkerKeys.mem_pairs _ _ _).mpr
  exact FunctionTypeRoundTrip.fnRow?_marker "" malformed 0 []

/-- Unicode and delimiter-containing keys use character lengths, not byte offsets. -/
example : ("λ#雪", "function(") ∈
    MarkerKeys.pairs [("λ#雪#function(", 7)] := by
  apply (MarkerKeys.mem_pairs _ _ _).mpr
  exact FunctionTypeRoundTrip.fnRow?_marker "λ#雪" malformed 7 []

private def repeated : List (String × Nat) :=
  [("k#function(", 0), ("k#function(later)", 1), ("k#function(", 2)]

/-- Repeated matching rows retain the first text and reject the later text. -/
example : ("k", "function(") ∈ MarkerKeys.pairs repeated ∧
    ("k", "function(later)") ∉ MarkerKeys.pairs repeated := by
  have h : fnRow? repeated "k" = some "function(" :=
    FunctionTypeRoundTrip.fnRow?_marker "k" malformed 0 _
  simp only [MarkerKeys.mem_pairs, h, Option.some.injEq]
  decide +kernel

/-- Embedded marker delimiters produce multiple accepted keys for one row. -/
example : ("", "function(#function(") ∈
      MarkerKeys.pairs [("#function(#function(", 0)] ∧
    ("#function(", "function(") ∈
      MarkerKeys.pairs [("#function(#function(", 0)] := by
  constructor
  · apply (MarkerKeys.mem_pairs _ _ _).mpr
    apply FunctionTypeRoundTrip.fnRow?_marker "" (w := 0) (rows := [])
    rw [FunctionTypeParserLaws.fnTy?_mk]
    decide +kernel
  · apply (MarkerKeys.mem_pairs _ _ _).mpr
    exact FunctionTypeRoundTrip.fnRow?_marker "#function(" malformed 0 []

/-- Empty row lists have no successful pairs. -/
example : MarkerKeys.pairs [] = [] := rfl

private def locals : ECtx :=
  [("same", .val .uint 256 [("λ#雪#function(", 0), ("λ#雪#function(later)", 1)]),
   ("same", .store)]

private def request : Request :=
  { FunctionMutability.request .pure with
    input := { (FunctionMutability.request .pure).input with
      before := ⟨(locals, 0), {}⟩ }
    callee := some ⟨{ params := [], body := [] }, [], false, false, locals, [], 0⟩ }

private theorem caller_read : localMarker request ⟨.caller, 0, 0, "λ#雪"⟩ =
    some "function(" := by
  change fnRow? [("λ#雪#function(", 0)] "λ#雪" = _
  exact FunctionTypeRoundTrip.fnRow?_marker "λ#雪" malformed 0 []

/-- Coverage finds a successful key outside a hand-selected example list. -/
example : "λ#雪" ∉ (["", "k", "missing"] : List String) ∧
    "λ#雪" ∈ markerKeys request := by
  constructor
  · decide +kernel
  · exact localMarker_key_mem request _ _ caller_read

/-- Callee lookup keeps a later row's text, independently of whole-table shadowing. -/
example : localMarker request ⟨.callee, 0, 1, "λ#雪"⟩ = some "function(later)" ∧
    "λ#雪" ∈ markerKeys request := by
  have h : localMarker request ⟨.callee, 0, 1, "λ#雪"⟩ = some "function(later)" := by
    change fnRow? [("λ#雪#function(later)", 1)] "λ#雪" = _
    apply FunctionTypeRoundTrip.fnRow?_marker "λ#雪" (w := 1) (rows := [])
    rw [FunctionTypeParserLaws.fnTy?_mk]
    decide +kernel
  exact ⟨h, localMarker_key_mem request _ _ h⟩

/-- A callee-only key is covered even when the caller table is empty. -/
example : "λ#雪" ∈ markerKeys { request with
    input := { request.input with before := ⟨([], 0), {}⟩ } } := by
  apply localMarker_key_mem _ ⟨.callee, 0, 0, "λ#雪"⟩ "function("
  change fnRow? [("λ#雪#function(", 0)] "λ#雪" = _
  exact FunctionTypeRoundTrip.fnRow?_marker "λ#雪" malformed 0 []

/-- An absent callee cannot yield a marker. -/
example (slot row : Nat) (key : String) :
    localMarker { request with callee := none } ⟨.callee, slot, row, key⟩ = none := rfl

/-- Empty local tables and an absent callee yield no keys. -/
example : markerKeys { request with
    input := { request.input with before := ⟨([], 0), {}⟩ }, callee := none } = [] := rfl

end Solidity.Examples.Lowering.Total.FullDomain.MarkerKeys
