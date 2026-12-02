import Solidity.Source.AssumptionV2.ModifierTraversal

/-! Checked consumer of local Source modifier refusal extraction. -/
namespace Solidity.Examples.Source.ModifierTraversal
open Solidity.Roadmap Solidity.Source Solidity.Source.AssumptionV2
open Solidity.Source.AssumptionV2.Traversal

open FamilyExamples

def caller (E : Env) : RBody E := ⟨[], [], false, [.bool], [.bool], .nil, []⟩
def invocation (E : Env) : RModInv E (caller E).locals := ⟨calleeDecl, [], .nil⟩

/-- The selected child uses the looked-up guard, rather than the undecorated
caller body, and runs after installing true caller locals over a false saved
frame. Refusal leaves that installed frame intact instead of cleaning it up. -/
theorem selected_body_state {E} (G : Glob E) (F : Fr) (state : St E) :
    let b := caller E
    let decorated := Body.legacy b
    let m := invocation E
    let locals : Locals E.layout b.locals := .cons (.bool true) .nil
    let before : State E [] := (.nil, { state with fnLocals := ⟨[.bool], .cons (.bool false) .nil⟩ })
    let entered : State E [] := (.nil, { state with fnLocals := ⟨[.bool], locals⟩ })
    let active := [G.dispatchMod F.contract calleeDecl]
    let cont : Continuation E := ⟨b, decorated, [], locals, [9], [1], active⟩
    let next : Items E [] false .body [] [] := .nil
    let child := Config.of 5 (.items F true [0, 1] active 0 (some cont)
      (.assume (calleeGuard E) next) .nil) entered
    let point : Point E [] := ⟨.items (calleeGuard E) next, [0, 1], active,
      calleeGlob G, F, 0, some cont.erase, none, true⟩
    let receipt : Refusal E := ⟨[], point, entered, entered⟩
    let parent := Config.of 6 (.modifiers F true b decorated [m] locals [9] [] []) before
    ModifierEdge (calleeGlob G) (calleeProgram G) none parent child ∧
      child.Refused (calleeGlob G) (calleeProgram G) none receipt ∧
      parent.run (calleeGlob G) (calleeProgram G) none = (.error (.refused receipt), entered) ∧
      entered ≠ before ∧
      ∃ extracted, ModifierEdge (calleeGlob G) (calleeProgram G) none parent extracted ∧
        extracted.fuel = 5 ∧ extracted.Refused (calleeGlob G) (calleeProgram G) none receipt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact .selected 5 F true (caller E) (Body.legacy (caller E)) (invocation E) []
      (.cons (.bool true) .nil) [9] [] [] _ _ _ _ .nil (.cons (.bool true) .nil)
      (calleeBody E) rfl rfl _ rfl rfl rfl
  · rfl
  · rfl
  · intro equality
    have frames := congrArg (fun s : State E [] => s.2.fnLocals) equality
    cases frames
  · exact modifiers_origin (calleeGlob G) (calleeProgram G) none 5 F true
      (caller E) (Body.legacy (caller E)) [invocation E] (.cons (.bool true) .nil)
      [9] [] [] _ _ (by rfl)

end Solidity.Examples.Source.ModifierTraversal
