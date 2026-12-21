import Solidity.Lowering.V07.ConditionalAssignments
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Sim.UncheckedConditional
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.UncheckedConditional
open Solidity.Lowering.V07
open ConditionalAssignments Source.SemanticsExamples

private abbrev S : Source.RCtx := [.bool, .bool, .bool, .bool, .bool]
private abbrev T : Ctx := [.val .bool, .val .bool, .val .bool, .val .bool, .val .bool]
private def C : Contract := { vars := [] }
private def src (choice : Bool) : Source.EMState E0 S :=
  (.cons (.bool false) (.cons (.bool choice) (.cons (.bool true)
    (.cons (.bool true) (.cons (.bool false) .nil)))), Source.St.init E0)
private def tgt (choice : Bool) : State C T :=
  (((((State.init C).push (t := .val .bool) false).push (t := .val .bool) true).push
    (t := .val .bool) true).push (t := .val .bool) choice).push (t := .val .bool) false
private def m : ContextMap S T :=
  ((((ContextMap.empty.cons .bool (.val .bool)).cons .bool (.val .bool)).cons
    .bool (.val .bool)).cons .bool (.val .bool)).cons .bool (.val .bool)
private def frame : Source.Fr := { F0 with this := addr 0, sender := addr 0 }
private def sci : Source.Idx S .bool := .here
private def sca : Source.Idx S .bool := .there .here
private def si : Source.Idx S .bool := .there (.there .here)
private def sj : Source.Idx S .bool := .there (.there (.there .here))
private def sb : Source.Idx S .bool := .there (.there (.there (.there .here)))
private def tci : Idx T (.val .bool) := .here
private def tca : Idx T (.val .bool) := .there .here
private def ti : Idx T (.val .bool) := .there (.there .here)
private def tj : Idx T (.val .bool) := .there (.there (.there .here))
private def tb : Idx T (.val .bool) := .there (.there (.there (.there .here)))

private theorem aligned (c : Bool) :
    m.Related (fun σ u => diagramV3.valRel σ u) (src c).1 (tgt c).env := by
  intro σ x
  cases x with
  | here => rfl
  | there x => cases x with
    | here => rfl
    | there x => cases x with
      | here => rfl
      | there x => cases x with
        | here => rfl
        | there x => cases x with
          | here => rfl
          | there x => cases x

private theorem globals (c : Bool) : diagramV3.globRel (src c).2 (tgt c) :=
  ⟨addr 0, rfl, True.intro, fun _ => rfl⟩

/-- Inhabited full simulation, including all three diagram run obligations. -/
example (c : Bool) := simulates (R := []) (M := false) (k := .body)
  (G0 .viaIR) frame 0 none (src c) (tgt c) m (aligned c) (globals c)
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ sci sca si sci sj sb tci tca ti tci tj tb
  rfl rfl rfl rfl rfl rfl

private def sourceObservation (c alias : Bool) (n : Nat) : List Bool :=
  let i := if alias then sci else si
  let a := if alias then sb else sci
  match (Source.execS (G0 .viaIR) frame n 0 none
    (statement (R := []) (M := false) (k := .body) sci sca i a sj sb)
    (src c).1).run (.nil, (src c).2) with
  | (.ok (.normal ls), _) => [ls.get sci, ls.get sca, ls.get si, ls.get sj, ls.get sb].map
      (fun v => match v with | .bool b => b | _ => false)
  | _ => []

private def targetObservation (c alias : Bool) (n : Nat) : List Bool :=
  let i := if alias then tci else ti
  let a := if alias then tb else tci
  match (code tci tca i a tj tb).runF n (tgt c) with
  | .ok o => [TEnv.get .here o.st.env, TEnv.get (.there .here) o.st.env,
      TEnv.get (.there (.there tci)) o.st.env, TEnv.get (.there (.there tca)) o.st.env,
      TEnv.get (.there (.there ti)) o.st.env, TEnv.get (.there (.there tj)) o.st.env,
      TEnv.get (.there (.there tb)) o.st.env]
  | _ => []

/-- True choice reads the newly written condition; the false branch does not write j. -/
example : sourceObservation true false 4 = [true, true, true, true, false] ∧
    targetObservation true false 0 = [true, true, true, true, true, true, false] := by
  decide +kernel

/-- False choice leaves i true: eagerly executing the unselected true branch would clear it. -/
example : sourceObservation false false 4 = [false, false, true, false, false] ∧
    targetObservation false false 0 = [false, false, false, false, true, false, false] := by
  decide +kernel

/-- The selected branch overwrites ci, but the captured choice remains true. -/
example : sourceObservation true true 4 = [false, true, true, true, false] ∧
    targetObservation true true 0 = [false, true, false, true, true, true, false] := by
  decide +kernel

/-- Executed small horizons and stability beyond completion. -/
example : (List.range 4).map (sourceObservation true false) = [[], [], [], []] ∧
    sourceObservation true false 5 = sourceObservation true false 4 := by
  decide +kernel

end Solidity.Examples.Lowering.Sim.UncheckedConditional
