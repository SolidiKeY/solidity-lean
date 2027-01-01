import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-!
The opened-slice comparison fails at the computed reason of an undeclared error.
The witness uses the original `OwnEdge.requireErrHoist` premises, including the
successful argument preparation and all three remaining statement passes.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDepthErrorEdges

open Semantics ElabV2 ElabAgree
open EntryTailDispatch (comp weigh)
open LoopCodings (most peak)
open StatementAnyRank (OwnEdge)
open StatementRequireErrorGeneralOrder (Lowered Prepared)

private abbrev emptyContract : Contract := { vars := [] }
private abbrev reader : ElabScope := { funs := [] }
private abbrev arg : RawExpr := .call "#sliceRaw" [.call "string.concat" [], .num 0, .num 0]
private abbrev reason : RawExpr := .call "#sliceCopy" [arg]
private abbrev source : RawStmt := .requireErr (.bool true) "#sliceCopy" [arg]
private abbrev lowered : RawStmt := .requireReason (.bool true) reason

private theorem lowered_run : Lowered emptyContract reader ([], 0) (.bool true) "#sliceCopy" [arg] lowered := by
  refine ⟨.bool true, [arg], [arg], {}, {}, ?_, rfl, .inl ⟨rfl, rfl⟩⟩
  rfl

private theorem prepared_run : Prepared emptyContract reader [] lowered lowered := by
  refine ⟨lowered, lowered, ?_, ?_, ?_⟩
  · simp [lowered, reason, arg, RawStmt.mapExprsM, fnPure, encodeBuiltin, callValueName] <;> rfl
  · have starts := Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit
    have pref : "#sliceCopy".startsWith "#bytesPrefix" = false ∧
        "#sliceRaw".startsWith "#bytesPrefix" = false ∧
        "string.concat".startsWith "#bytesPrefix" = false :=
      ⟨(starts _ _).trans (by decide), (starts _ _).trans (by decide), (starts _ _).trans (by decide)⟩
    have noWidth (s : String) (h : s.startsWith "bytes" = false) : bytesTy? s = none := by
      simp only [bytesTy?, h, Bool.false_eq_true, if_false]
    have width : bytesTy? "#sliceCopy" = none ∧ bytesTy? "#sliceRaw" = none ∧
        bytesTy? "string.concat" = none :=
      ⟨noWidth _ ((starts _ _).trans (by decide)), noWidth _ ((starts _ _).trans (by decide)),
        noWidth _ ((starts _ _).trans (by decide))⟩
    simp [lowered, reason, arg, bytesStmt, RawStmt.mapExprsM, bytesPure,
      pref.1, pref.2.1, pref.2.2, width.1, width.2.1, width.2.2,
      dynBytesTy, encodeBuiltin, lookupBy] <;> rfl
  · simp [lowered, reason, arg, RawStmt.mapExprsM, narrowPure] <;> rfl

private theorem source_cost (g : RawExpr → Nat) (c : RawExpr) (f : String) (args : List RawExpr) :
    weigh g (.requireErr c f args) = max (g c) (most g args) := by
  rw [weigh, RawStmt.flatMapDeep_eq]
  simp [peak, most, RawStmt.exprs, RawStmt.blocks, DispatchReserve.roots]

/-- At a direct hoist of a prepared reason, the comparison asks whether the
reason's cost fits the original condition and arguments, with floor one. -/
theorem reason_comparison (g : RawExpr → Nat) (c m : RawExpr) (f : String) (args : List RawExpr)
    (sc : ElabScope) :
    comp (fun _ => g) 1 (.hoist m) sc ≤ comp (fun _ => g) 1 (.stmt (.requireErr c f args)) sc ↔
      g m ≤ max 1 (max (g c) (most g args)) := by
  change g m - 1 ≤ weigh g (.requireErr c f args) - 1 ↔ _
  rw [source_cost]
  omega

/-- The kept dispatch toll gives these values at the three calls. The request
then has component 1 and its parent has component 0, in the same reader. -/
theorem requireErrHoist_rises (g : RawExpr → Nat) (T : String → Nat → Nat)
    (call : ∀ f args, g (.call f args) = T f (most g args))
    (num : g (.num 0) = 0) (bool : g (.bool true) = 0)
    (concat : T "string.concat" 0 = 0) (raw : T "#sliceRaw" 0 = 1)
    (copy : T "#sliceCopy" 1 = 2) (R : RawExpr → RawExpr → Prop) :
    OwnEdge emptyContract R .requireErrHoist (.hoist reason) reader source reader ∧
      comp (fun _ => g) 1 (.hoist reason) reader = 1 ∧
      comp (fun _ => g) 1 (.stmt source) reader = 0 := by
  have cost_arg : g arg = 1 := by simp only [arg, call, most, num, concat, Nat.max_self, raw]
  have cost_reason : g reason = 2 := by simp only [reason, call "#sliceCopy", most, cost_arg, Nat.max_zero, copy]
  refine ⟨.requireErrHoist lowered_run prepared_run (.tail _ (.head _)) (.call _ _), ?_, ?_⟩
  · change g reason - 1 = 1
    rw [cost_reason]
  · change weigh g source - 1 = 0
    rw [source_cost, bool]
    simp only [most, cost_arg, Nat.max_zero, Nat.zero_max]

/-- An executable check that production requests this exact prepared reason. -/
private def reaches_reason : Bool :=
  let observe : Knot Call (Call.Res emptyContract)
    | .hoist (.call "#sliceCopy" [.call "#sliceRaw" [.call "string.concat" [], .num 0, .num 0]]) =>
        throw "prepared reason"
    | .hoist e => pure ([], e)
    | _ => throw "other request"
  match knotF emptyContract observe (.stmt source) reader ([], 0) {} with
  | .error "prepared reason" => true
  | _ => false

#guard reaches_reason

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthErrorEdges.reason_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reason_comparison
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthErrorEdges.requireErrHoist_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requireErrHoist_rises

end Solidity.ElabKnotLaws.RankClosed.EntryDepthErrorEdges
