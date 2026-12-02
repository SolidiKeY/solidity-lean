import Solidity.Source.AssumptionV2.Traversal

/-! Local successors of the actual closed-family modifier invocation. Aggregate
root-to-site provenance remains the responsibility of the Source traversal. -/
namespace Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap

/-- Only executed recursive children are edges. In particular lookup failures
and parameter mismatches have no selected-body edge. The prefix receipts retain
argument evaluation, caller locals, frame installation and decorated continuation. -/
inductive ModifierEdge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | body (n F known) (b : RBody E) (decorated : Body b) locals bodyPath modsPath calls before :
      ModifierEdge G program plan
        (Config.of (n+1) (.modifiers F known b decorated [] locals bodyPath modsPath calls) before)
        (Config.of n (.items F known bodyPath calls b.ps.length none decorated.items locals) before)
  | arguments (n F known) (b : RBody E) (decorated : Body b)
      (m : RModInv E b.locals) rest locals bodyPath modsPath calls (before : State E []) :
      ModifierEdge G program plan
        (Config.of (n+1) (.modifiers F known b decorated (m :: rest) locals bodyPath modsPath calls) before)
        (Config.of n (.converted F known (modsPath ++ [0, 0]) calls m.args) (locals, before.2))
  | selected (n F known) (b : RBody E) (decorated : Body b)
      (m : RModInv E b.locals) rest locals bodyPath modsPath calls
      (before afterArgs afterRead entered : State E []) (vs : Vals E.layout m.ps)
      (l1 : Locals E.layout b.locals) (mb : RBody E)
      (found : G.prog.body (G.dispatchMod F.contract m.modifier) = some mb)
      (parameters : m.ps.reverseAux [] = mb.locals)
      (saved : St E)
      (arguments : (AM.sub locals ((family G program plan n).converted F known
        (modsPath ++ [0, 0]) calls m.args)).run before = (.ok (vs, l1), afterArgs))
      (readFrame : (AM.lift Solidity.Source.EM.st : AM E [] (St E)).run afterArgs =
        (.ok saved, afterRead))
      (install : (AM.lift (Solidity.Source.EM.modSt fun s => { s with fnLocals := ⟨_, l1⟩ }) :
        AM E [] Unit).run afterRead = (.ok (), entered)) :
      ModifierEdge G program plan
        (Config.of (n+1) (.modifiers F known b decorated (m :: rest) locals bodyPath modsPath calls) before)
        (Config.of n (.items F known (modsPath ++ [0, 1])
          (calls ++ [G.dispatchMod F.contract m.modifier]) mb.ps.length
          (some ⟨b, decorated, rest, l1, bodyPath, modsPath ++ [1],
            calls ++ [G.dispatchMod F.contract m.modifier]⟩)
          (program.body _ mb found).items (parameters ▸ vs.onto (L0 E))) entered)

/-- Every local edge consumes exactly the actual predecessor-call fuel. -/
theorem ModifierEdge.fuel {E} {G : Glob E} {program : Program G.prog} {plan}
    {parent child : Config E} (edge : ModifierEdge G program plan parent child) :
    parent.fuel = child.fuel + 1 := by
  cases edge <;> rfl

/-- A refusal at the actual successor invocation originates at one selected
predecessor call, with the identical receipt and its pre-cleanup starting state. -/
theorem modifiers_origin {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known) (b : RBody E) (decorated : Body b)
    mods locals bodyPath modsPath calls before receipt
    (refused : (Config.of (n+1) (.modifiers F known b decorated mods locals bodyPath modsPath calls)
      before).Refused G program plan receipt) :
    ∃ child, ModifierEdge G program plan
      (Config.of (n+1) (.modifiers F known b decorated mods locals bodyPath modsPath calls) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  change ((ModifierStep.run G F program ((family G program plan n).modifierCalls F known calls)
    b decorated mods locals bodyPath modsPath calls).run before).1 = _ at refused
  cases mods with
  | nil =>
    simp only [ModifierStep.run, Family.modifierCalls] at refused
    rcases bind_origin _ _ before receipt refused with child | ⟨result, final, _, impossible⟩
    · exact ⟨_, .body n F known b decorated locals bodyPath modsPath calls before, rfl, child⟩
    · apply False.elim
      apply (show RefusalInvariant (fun _ => False) _ from ?_) final receipt impossible
      cases result <;> first
        | exact RefusalInvariant.lift _
        | exact RefusalInvariant.pure _
        | exact RefusalInvariant.halt _
  | cons m rest =>
    simp only [ModifierStep.run, Family.modifierCalls] at refused
    rcases bind_origin _ _ before receipt refused with child | ⟨result, afterArgs, arguments, tail⟩
    · exact ⟨_, .arguments n F known b decorated m rest locals bodyPath modsPath calls before,
        rfl, sub_origin _ _ before receipt child⟩
    · rcases result with ⟨vs, l1⟩
      split at tail
      · cases tail
      · rename_i mb found
        split at tail
        · rename_i parameters
          obtain ⟨saved, afterRead, readFrame, tail⟩ := lift_bind_origin _ _ afterArgs receipt tail
          obtain ⟨unit, entered, install, tail⟩ := lift_bind_origin _ _ afterRead receipt tail
          cases unit
          rcases bind_origin _ _ entered receipt tail with child | ⟨result, final, _, impossible⟩
          · exact ⟨_, .selected n F known b decorated m rest locals bodyPath modsPath calls
              before afterArgs afterRead entered vs l1 mb found parameters saved arguments readFrame install,
              rfl, attempt_origin _ _ receipt child⟩
          · apply False.elim
            apply (show RefusalInvariant (fun _ => False) _ from ?_) final receipt impossible
            repeat' first
              | (with_reducible exact RefusalInvariant.pure _)
              | (with_reducible exact RefusalInvariant.lift _)
              | (with_reducible exact RefusalInvariant.halt _)
              | (with_reducible refine RefusalInvariant.bind ?_ (fun _ => ?_))
              | split
        · cases tail

end Solidity.Source.AssumptionV2.Traversal
