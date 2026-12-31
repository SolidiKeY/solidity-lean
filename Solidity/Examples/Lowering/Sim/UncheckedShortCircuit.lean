import Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Sim.UncheckedShortCircuit
open Solidity.Lowering.V07
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit
open Source.SemanticsExamples
local notation "srcGlob" => G0

private abbrev C : Contract := { vars := [] }
private abbrev S : Source.RCtx := [.bool,.bool]
private abbrev T : Ctx := [.val .bool,.val .bool]
private def src : Source.EMState E0 S := (.cons (.bool false) (.cons (.bool true) .nil),s0)
private def tgt : State C T := ((State.init C).push (t := .val .bool) true).push (t := .val .bool) false
private def mapping : ContextMap S T := (ContextMap.empty.cons .bool (.val .bool)).cons .bool (.val .bool)
private def sourceRun (conj : Bool) (i a j b : Source.Idx S .bool) (n : Nat := 4) :=
  (Source.execS (srcGlob .legacy) {F0 with checked := false} n 0 none
    (statement (R := []) (M := false) (k := .body) conj i a j b) src.1).run (.nil,src.2)
private def sourceBoth (v : Bool) : Source.Locals E0.layout S := .cons (.bool v) (.cons (.bool v) .nil)
private def targetBoth (v : Bool) : State C T := (tgt.setLocal .here v).setLocal (.there .here) v

-- Evaluated right paths read the left write, including the alias i = b.
example : sourceRun true .here (.there .here) (.there .here) .here =
    (.ok (.normal (sourceBoth true)),(.nil,src.2)) := rfl
example : (shortAssignPrefix true .here (.there .here) (.there .here) .here).runF 0 tgt =
    .ok (⟨(targetBoth true).push (t := .val .bool) true,List.prefix_refl _⟩) := rfl
example : sourceRun false (.there .here) .here .here (.there .here) =
    (.ok (.normal (sourceBoth false)),(.nil,src.2)) := rfl
example : (shortAssignPrefix false (.there .here) .here .here (.there .here)).runF 0 tgt =
    .ok (⟨(targetBoth false).push (t := .val .bool) false,List.prefix_refl _⟩) := rfl

-- Skipped right writes would change a live local if evaluated eagerly.
example : sourceRun true .here .here (.there .here) .here =
    (.ok (.normal src.1),(.nil,src.2)) := rfl
example : (shortAssignPrefix true .here .here (.there .here) .here).runF 0 tgt =
    .ok (⟨tgt.push (t := .val .bool) false,List.prefix_refl _⟩) := rfl
example : sourceRun false (.there .here) (.there .here) .here (.there .here) =
    (.ok (.normal src.1),(.nil,src.2)) := rfl
example : (shortAssignPrefix false (.there .here) (.there .here) .here (.there .here)).runF 0 tgt =
    .ok (⟨tgt.push (t := .val .bool) true,List.prefix_refl _⟩) := rfl
example : TEnv.get (.there .here) (tgt.setLocal (.there .here) false).env ≠
    TEnv.get (.there .here) tgt.env := by decide
example : TEnv.get .here (tgt.setLocal .here true).env ≠ TEnv.get .here tgt.env := by decide

-- All four operands can name one location, for both Boolean operators.
example (conj : Bool) : sourceRun conj .here .here .here .here =
    (.ok (.normal src.1),(.nil,src.2)) := by cases conj <;> rfl
example (conj : Bool) : (shortAssignPrefix conj .here .here .here .here).runF 0 tgt =
    .ok (⟨tgt.push (t := .val .bool) false,List.prefix_refl _⟩) := by cases conj <;> rfl

-- Source small horizons are checked independently of the already completed target.
example (conj : Bool) : sourceRun conj .here .here .here .here 3 =
    (.error .timeout,(.nil,src.2)) := by cases conj <;> rfl

private theorem initial : mapping.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env := by
  intro τ idx
  cases idx with
  | here => rfl
  | there idx => cases idx with
    | here => rfl
    | there idx => nomatch idx

private theorem globals : diagramV3.globRel src.2 tgt := by
  refine ⟨addr 0,rfl,?_,fun _ => rfl⟩
  trivial

-- Instantiate the actual diagram theorem; no successful-run oracle is supplied.
example (conj : Bool) :
    (∀ n, (sourceRun conj .here (.there .here) (.there .here) .here n).1 ≠ .error .timeout →
      diagramV3.Final mapping (.drop .refl)
        (sourceRun conj .here (.there .here) (.there .here) .here n)
        ((shortAssignPrefix conj .here (.there .here) (.there .here) .here).runF (diagramV3.fuel n) tgt)) :=
  (simulates (R := []) (M := false) (k := .body) (srcGlob .legacy) {F0 with checked := false}
    0 none src tgt mapping initial globals conj .here (.there .here) (.there .here) .here
    .here (.there .here) (.there .here) .here rfl rfl rfl rfl).1

-- A target-only caller binder is distinct from the emitted result binder.
private def extra : State C (.val .bool :: T) := tgt.push (t := .val .bool) true
private theorem extra_initial :
    (mapping.wk (.drop .refl)).Related (fun τ u => diagramV3.valRel τ u) src.1 extra.env := by
  intro τ idx
  cases idx with
  | here => rfl
  | there idx => cases idx with
    | here => rfl
    | there idx => nomatch idx
example : (shortAssignPrefix true (.there .here) (.there (.there .here))
    (.there (.there .here)) (.there .here)).runF 0 extra =
    .ok (⟨((targetBoth true).push (t := .val .bool) true).push
      (t := .val .bool) true,List.prefix_refl _⟩) := rfl
example : diagramV3.Final (mapping.wk (.drop .refl)) (.drop .refl)
    (sourceRun true .here (.there .here) (.there .here) .here)
    ((shortAssignPrefix true (.there .here) (.there (.there .here))
      (.there (.there .here)) (.there .here)).runF (diagramV3.fuel 4) extra) := by
  have h := simulates (R := []) (M := false) (k := .body) (srcGlob .legacy)
    {F0 with checked := false} 0 none src extra (mapping.wk (.drop .refl))
    extra_initial globals true .here (.there .here) (.there .here) .here
    (.there .here) (.there (.there .here)) (.there (.there .here)) (.there .here)
    rfl rfl rfl rfl
  exact h.1 4 (by intro h; cases h)

#print axioms transport
#print axioms source_small
#print axioms simulates
end Solidity.Examples.Lowering.Sim.UncheckedShortCircuit
