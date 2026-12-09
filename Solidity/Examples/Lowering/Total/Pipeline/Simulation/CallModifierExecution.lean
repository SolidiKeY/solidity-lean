import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallModifierExecution

/-! Kernel-checked (`rfl`) controls on concrete runs of the recursive family's
modifier chains (`ModifierStep` with the family's `ModifierCalls`): one
modifier with code before and after `_`, two nested modifiers, a placeholder
run twice (legacy and viaIR), a modifier reverting before `_`, early returns in
the body and in the modifier, the stuck cases and timeout. Events are emitted
with no arguments so their log entries stay symbolic in the selector. Last, a
standard-axiom audit of the exported equations. -/

namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallModifierExecution

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallModifierExecution
open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env}

/-- Every declaration has the modifier body `mb`; legacy pipeline by default. -/
def glob (G : Glob E) (mb : RBody E) (pipeline : Roadmap.Pipeline := .legacy) : Glob E :=
  { G with pipeline := pipeline, prog := { G.prog with body := fun _ => some mb } }

/-- A function with return slot `r` (frame `[r]`), items and modifiers. -/
def fn (items : RItems E [.bool] false .body [.bool] [.bool]) (mods : List (RModInv E [.bool])) :
    RBody E := ⟨[], [.bool], false, [.bool], [.bool], items, mods⟩

/-- A modifier with one Boolean parameter `p` and items. -/
def modifier (items : RItems E [] true .body [.bool] [.bool]) : RBody E :=
  ⟨[.bool], [], true, [.bool], [.bool], items, []⟩

/-- `r = true;` -/
def setRet : RItems E [.bool] false .body [.bool] [.bool] :=
  .stmt (.expr (.assign (.local .here) (.bool true))) .nil

/-- The event `ev` with no arguments, as logged by frame `F` in `G`. -/
def logged (G : Glob E) (F : Fr) (ev : Decl) : Roadmap.Address × Roadmap.Bytes :=
  (F.this, G.selector (sigOf E.layout ev.name []) ++ [])

/-- The invocation `m(arg)`. -/
def inv (m : Decl) (arg : Bool) : RModInv E [.bool] := ⟨m, [.bool], .cons (.bool arg) rfl .nil⟩

/-- The family at `fuel` runs `b`'s modifier chain from `r = false` in a
non-static frame. -/
def runMods (G : Glob E) (F : Fr) (fuel : Nat) (b : RBody E) (h : b.locals = [.bool])
    (state : St E) : Result E [] (Locals E.layout b.locals) :=
  ((family G (Program.legacy G.prog) none fuel).modifiers { F with static := false } true b
    (Body.legacy b) b.mods (h ▸ .cons (.bool false) .nil) [] [] []).run (.nil, state)

/-- `emit B(); _; emit A();` -/
def around (evB evA : Decl) (hB : evB.paramTys E = some []) (hA : evA.paramTys E = some []) :
    RItems E [] true .body [.bool] [.bool] :=
  .stmt (.emit evB hB .nil) (.stmt (.placeholder rfl) (.stmt (.emit evA hA .nil) .nil))

/-- One modifier with code before and after `_` around `r = true;`; the slot is restored. -/
example (G : Glob E) (F : Fr) (m evB evA : Decl) (hB : evB.paramTys E = some [])
    (hA : evA.paramTys E = some []) (state : St E) :
    let G' := glob G (modifier (around evB evA hB hA))
    runMods G' F 30 (fn setRet [inv m true]) rfl state = (.ok (.cons (.bool true) .nil),
      (.nil, { state with logs := logged G' F evA :: logged G' F evB :: state.logs })) := by
  rfl

/-- `if (p) emit T(); else emit F(); _; emit A();` -/
def branching (evT evF evA : Decl) (hT : evT.paramTys E = some []) (hF : evF.paramTys E = some [])
    (hA : evA.paramTys E = some []) : RItems E [] true .body [.bool] [.bool] :=
  .stmt (.ifElse (.local .here) (.emit evT hT .nil) (.emit evF hF .nil))
    (.stmt (.placeholder rfl) (.stmt (.emit evA hA .nil) .nil))

/-- Two nested modifiers `m(true) m(false)` around `r = true;`: the body's `r`. -/
example (G : Glob E) (F : Fr) (m evT evF evA : Decl) (hT : evT.paramTys E = some [])
    (hF : evF.paramTys E = some []) (hA : evA.paramTys E = some []) (state : St E) :
    (runMods (glob G (modifier (branching evT evF evA hT hF hA))) F 16
      (fn setRet [inv m true, inv m false]) rfl state).1 = .ok (.cons (.bool true) .nil) := by
  rfl

/-- Their events: each modifier entered on its own argument (outer `T`, inner
`F`) before the body, both codes after `_` after it (one event `A` each, so
their relative order is not observed). The final `fnLocals` projection exceeds
the default elaboration budget; only the one-modifier controls check the restore. -/
example (G : Glob E) (F : Fr) (m evT evF evA : Decl) (hT : evT.paramTys E = some [])
    (hF : evF.paramTys E = some []) (hA : evA.paramTys E = some []) (state : St E) :
    let G' := glob G (modifier (branching evT evF evA hT hF hA))
    (runMods G' F 16 (fn setRet [inv m true, inv m false]) rfl state).2.2.logs =
      logged G' F evA :: logged G' F evA :: logged G' F evF :: logged G' F evT :: state.logs := by
  rfl

/-- `_; _;` -/
def twice : RItems E [] true .body [.bool] [.bool] :=
  .stmt (.placeholder rfl) (.stmt (.placeholder rfl) .nil)

/-- `r = !r; emit B();` -/
def toggle (ev : Decl) (h : ev.paramTys E = some []) : RItems E [.bool] false .body [.bool] [.bool] :=
  .stmt (.expr (.assign (.local .here) (.unary .not (.local .here)))) (.stmt (.emit ev h .nil) .nil)

/-- A placeholder run twice, legacy: the second run resumes on the first's
function locals, so `r` toggles back to `false`; viaIR: each run resumes on the
retained entry locals (`r = false`, so zeroing is not observed), so `r` ends `true`. -/
example (G : Glob E) (F : Fr) (m ev : Decl) (h : ev.paramTys E = some []) (state : St E) :
    (runMods (glob G (modifier twice)) F 16 (fn (toggle ev h) [inv m true]) rfl state).1 =
      .ok (.cons (.bool false) .nil) := by
  rfl

example (G : Glob E) (F : Fr) (m ev : Decl) (h : ev.paramTys E = some []) (state : St E) :
    (runMods (glob G (modifier twice) .viaIR) F 16 (fn (toggle ev h) [inv m true]) rfl state).1 =
      .ok (.cons (.bool true) .nil) := by
  rfl

/-- Both pipelines run the body twice: two events. -/
example (G : Glob E) (F : Fr) (m ev : Decl) (h : ev.paramTys E = some []) (state : St E) :
    (runMods (glob G (modifier twice)) F 16 (fn (toggle ev h) [inv m true]) rfl state).2.2.logs =
      logged (glob G (modifier twice)) F ev :: logged (glob G (modifier twice)) F ev ::
        state.logs := by
  rfl

example (G : Glob E) (F : Fr) (m ev : Decl) (h : ev.paramTys E = some []) (state : St E) :
    let G' := glob G (modifier twice) .viaIR
    (runMods G' F 16 (fn (toggle ev h) [inv m true]) rfl state).2.2.logs =
      logged G' F ev :: logged G' F ev :: state.logs := by
  rfl

/-- `emit B(); revert(); _;` -/
def revertFirst (ev : Decl) (h : ev.paramTys E = some []) : RItems E [] true .body [.bool] [.bool] :=
  .stmt (.emit ev h .nil) (.stmt (.expr (.builtin .revert .nil rfl)) (.stmt (.placeholder rfl) .nil))

/-- A modifier reverting before `_`: the body never runs, the slot is
restored, the event already logged stays (rollback is the call boundary's). -/
example (G : Glob E) (F : Fr) (m ev : Decl) (h : ev.paramTys E = some []) (state : St E) :
    let G' := glob G (modifier (revertFirst ev h))
    runMods G' F 30 (fn setRet [inv m true]) rfl state =
      (.error (.source (.revert [])), (.nil, { state with logs := logged G' F ev :: state.logs })) := by
  rfl

/-- `return true; r = false;` -/
def earlyReturn : RItems E [.bool] false .body [.bool] [.bool] :=
  .stmt (.retVal rfl (.bool true) rfl) (.stmt (.expr (.assign (.local .here) (.bool false))) .nil)

/-- `_; return; emit A();` -/
def returnAfter (ev : Decl) (h : ev.paramTys E = some []) : RItems E [] true .body [.bool] [.bool] :=
  .stmt (.placeholder rfl) (.stmt (.ret rfl) (.stmt (.emit ev h .nil) .nil))

/-- Early return inside the body under a modifier: the rest of the body is
skipped, the modifier's code after `_` still runs. Early return in the
modifier: its own rest is skipped, the function locals stand. -/
example (G : Glob E) (F : Fr) (m evB evA : Decl) (hB : evB.paramTys E = some [])
    (hA : evA.paramTys E = some []) (state : St E) :
    let G' := glob G (modifier (around evB evA hB hA))
    runMods G' F 30 (fn earlyReturn [inv m true]) rfl state = (.ok (.cons (.bool true) .nil),
      (.nil, { state with logs := logged G' F evA :: logged G' F evB :: state.logs })) ∧
    runMods (glob G (modifier (returnAfter evA hA))) F 30 (fn setRet [inv m true]) rfl state =
      (.ok (.cons (.bool true) .nil), (.nil, state)) :=
  ⟨by rfl, by rfl⟩

/-- Stuck: a placeholder outside a modifier, a modifier without a body (after
its arguments), and (by `placeholder_frame` through the family's placeholder
step) a placeholder whose slot holds another frame. -/
example (G : Glob E) (F : Fr) (m : Decl) (state : St E) (k : Continuation E)
    (other : (Γ : RCtx) × Locals E.layout Γ) (frame : other.1 ≠ k.body.locals) :
    let G' := glob G (modifier twice)
    ((family G' (Program.legacy G'.prog) none 30).statement F true [] [] 0 none
      (.legacy (.placeholder rfl) : AssumptionV2.Stmt E [] true .body [] []) .nil).run (.nil, state) =
      (.error (.source (.stuck "placeholder outside a modifier")), (.nil, state)) ∧
    runMods { G with prog := { G.prog with body := fun _ => none } } F 30 (fn setRet [inv m true])
      rfl state = (.error (.source (.stuck "modifier without a body")), (.nil, state)) ∧
    ((family G' (Program.legacy G'.prog) none 30).statement F true [] [] 0 (some k)
      (.legacy (.placeholder rfl) : AssumptionV2.Stmt E [] true .body [] []) .nil).run
        (.nil, { state with fnLocals := other }) =
      (.error (.source (.stuck "placeholder frame")), (.nil, { state with fnLocals := other })) :=
  ⟨by rfl, by rfl, SourceModifier.placeholder_frame .legacy 29 _ k .nil _ frame⟩

/-- Timeout: with too little fuel for the body the call times out after the
code before `_`, with the slot restored; at fuel 0 at once. -/
example (G : Glob E) (F : Fr) (m evB evA : Decl) (hB : evB.paramTys E = some [])
    (hA : evA.paramTys E = some []) (state : St E) :
    let G' := glob G (modifier (around evB evA hB hA))
    runMods G' F 6 (fn setRet [inv m true]) rfl state =
      (.error (.source .timeout), (.nil, { state with logs := logged G' F evB :: state.logs })) ∧
    runMods G' F 0 (fn setRet [inv m true]) rfl state = (.error (.source .timeout), (.nil, state)) :=
  ⟨by rfl, by rfl⟩

/-- The exported equations use the standard axioms only (`internal_cons`
includes `body_cons` and `modifiers_cons`). -/
theorem audit : True :=
  (fun _ _ _ _ _ _ _ => trivial) @SourceModifier.internal_cons @SourceModifier.leave_ok
    @SourceModifier.modifiers_stuck @SourceModifier.placeholder_frame
    @SourceModifier.placeholder_legacy @SourceModifier.placeholder_viaIR @SourceModifier.resume_nil

/-- info: 'Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallModifierExecution.audit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms audit

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallModifierExecution
