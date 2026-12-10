import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

/-! Exact Source result equations for a body wrapped in a nonempty modifier
list (w3l-call-modifier-execution), in the recursive AssumptionV2 family; the
modifier-free case is `CallFrameExecution.SourceCall.modifiers_nil`.
`modifiers_cons`: arguments over the function's locals (`entry`), then the
modifier body on its parameters with the function locals in `fnLocals` and the
continuation `cont`, then `leave`: the slot read back and restored. The
modifier's own outcome (completion or early `return`) is discarded; a Source
halt before or after `_` is the call's; a refusal keeps the slot. `_` resumes
the continuation and writes back (`placed`): `placeholder_*`, `resume_nil`
(`bodyExit`), `resume_eq`. `body_cons`/`internal_cons` replace the opaque
`BodyCall` under `internal_run`. No decoder, relation or `wrapMods` claim;
nothing proves `Solidity.Goals.lowerLoopsCorrect`. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallModifierExecution

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

namespace SourceModifier

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γ Δ : RCtx} {α : Type}

/-- The state with the function-locals slot replaced. -/
def withFn (st : AssumptionV2.State E []) (fn : Σ Γ : RCtx, Locals E.layout Γ) :
    AssumptionV2.State E [] :=
  (st.1, { st.2 with fnLocals := fn })

/-- Modifier arguments over the function's locals `locals`, then `next` on
their values, the function's locals after them and the state they left. -/
def entry {τs : List STy} (arguments : AM E Δ (Vals E.layout τs)) (locals : Locals E.layout Δ)
    (next : Vals E.layout τs → Locals E.layout Δ → AssumptionV2.State E [] → Result E [] α)
    (st : AssumptionV2.State E []) : Result E [] α :=
  match arguments.run (locals, st.2) with
  | (.ok vs, (l1, after)) => next vs l1 (st.1, after)
  | (.error why, (_, after)) => (.error why, (st.1, after))

/-- Modifier exit: the function locals in the slot (which placeholders
update), the saved slot back; a Source halt is the call's after the restore
(`rfl`), a refusal keeps the slot as it stands (`rfl`). -/
def leave (b : RBody E) (saved : Σ Γ : RCtx, Locals E.layout Γ) (r : Result E [] α) :
    Result E [] (Locals E.layout b.locals) :=
  match r with
  | (.error (.refused why), after) => (.error (.refused why), after)
  | (.error (.source why), after) => (.error (.source why), withFn after saved)
  | (.ok _, after) =>
    match after.2.fnLocals with
    | ⟨Γf, lf⟩ =>
      if e : Γf = b.locals then (.ok (e ▸ lf), withFn after saved)
      else (.error (.source (.stuck "modifier frame")), withFn after saved)

/-- The continuation a modifier's placeholder resumes. -/
def cont (G : Glob E) (F : Fr) (b : RBody E) (decorated : Body b) (m : RModInv E b.locals)
    (rest : List (RModInv E b.locals)) (l1 : Locals E.layout b.locals)
    (bodyPath modsPath : List Nat) (calls : List Decl) : Continuation E :=
  ⟨b, decorated, rest, l1, bodyPath, modsPath ++ [1], calls ++ [G.dispatchMod F.contract m.modifier]⟩

/-- A placeholder's write-back: the resumed function locals in the slot, the
modifier's own locals unchanged. -/
def placed (locals : Locals E.layout Γ) (r : Result E [] (Locals E.layout Δ)) :
    Result E [] (Source.Out E.layout Γ Γ) :=
  match r with
  | (.ok lout, after) => (.ok (.normal locals), withFn after ⟨_, lout⟩)
  | (.error why, after) => (.error why, after)

theorem read_run (st : AssumptionV2.State E []) :
    (AM.lift Solidity.Source.EM.st : AM E [] (St E)).run st = (.ok st.2, st) := rfl

theorem install_run (st : AssumptionV2.State E []) (fn : Σ Γ : RCtx, Locals E.layout Γ) :
    (AM.lift (Solidity.Source.EM.modSt fun s => { s with fnLocals := fn }) : AM E [] Unit).run st =
      (.ok (), withFn st fn) := rfl

theorem attempt_run (action : AM E Γ α) (st : AssumptionV2.State E Γ) :
    (AM.attempt action).run st = match action.run st with
      | (.ok value, after) => (.ok (.ok value), after)
      | (.error (.source why), after) => (.ok (.error why), after)
      | (.error (.refused receipt), after) => (.error (.refused receipt), after) := rfl

/-- Normal completion and early `return` of the modifier body alike: the
function locals the slot holds. -/
theorem leave_ok (b : RBody E) (saved : Σ Γ : RCtx, Locals E.layout Γ) (out : α)
    (after : AssumptionV2.State E []) (lf : Locals E.layout b.locals)
    (slot : after.2.fnLocals = ⟨b.locals, lf⟩) :
    leave b saved (.ok out, after) = (.ok lf, withFn after saved) := by
  obtain ⟨l, ⟨ex, heap, events, logs, fn, res⟩⟩ := after
  dsimp only at slot
  subst slot
  simp [leave]

/-- A nonempty modifier list: arguments, lookup, entry with the continuation,
and exit. -/
theorem modifiers_cons (G : Glob E) (F : Fr) (program : Program G.prog) (ops : ModifierCalls E)
    (b : RBody E) (decorated : Body b) (m : RModInv E b.locals) (rest : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl)
    {mb : RBody E} (found : G.prog.body (G.dispatchMod F.contract m.modifier) = some mb)
    (frame : m.ps.reverseAux [] = mb.locals) (st : AssumptionV2.State E []) :
    (ModifierStep.run G F program ops b decorated (m :: rest) locals bodyPath modsPath calls).run st =
      entry (ops.arguments (modsPath ++ [0, 0]) m.args) locals (fun vs l1 s =>
        leave b s.2.fnLocals ((ops.items (modsPath ++ [0, 1])
          (calls ++ [G.dispatchMod F.contract m.modifier]) mb.ps.length
          (some (cont G F b decorated m rest l1 bodyPath modsPath calls))
          (program.body _ mb found).items (frame ▸ vs.onto (L0 E))).run (withFn s ⟨_, l1⟩))) st := by
  unfold ModifierStep.run
  change (AM.sub locals (ops.arguments (modsPath ++ [0, 0]) m.args) >>= _).run st = _
  rw [AM.run_bind, SourceCall.sub_run, entry]
  rcases (ops.arguments (modsPath ++ [0, 0]) m.args).run (locals, st.2) with ⟨_ | vs, l1, after⟩
  · rfl
  · dsimp only
    split
    · next missing => rw [found] at missing; cases missing
    · next mb' found' =>
      obtain rfl : mb = mb' := Option.some.inj (found.symm.trans found')
      rw [dif_pos frame]
      unfold cont
      generalize (frame ▸ vs.onto (L0 E) : Locals E.layout mb.locals) = x
      generalize ops.items (modsPath ++ [0, 1]) (calls ++ [G.dispatchMod F.contract m.modifier])
        mb.ps.length (some ⟨b, decorated, rest, l1, bodyPath, modsPath ++ [1],
          calls ++ [G.dispatchMod F.contract m.modifier]⟩) (program.body _ mb found).items x = action
      rw [AM.run_bind, read_run]
      dsimp only
      rw [AM.run_bind, install_run]
      dsimp only
      rw [AM.run_bind, attempt_run]
      rcases action.run (withFn (st.1, after) ⟨_, l1⟩) with
        ⟨(why | why) | out, l, ex, heap, events, logs, ⟨Γf, lf⟩, res⟩
      · rfl
      · rfl
      · dsimp only
        rw [AM.run_bind, read_run]
        dsimp only
        rw [AM.run_bind, install_run]
        dsimp only
        by_cases e : Γf = b.locals
        · subst e; simp [leave]; rfl
        · simp [leave, e]; rfl

/-- A modifier without a body, or whose parameters are not its body's frame:
stuck after its arguments. -/
theorem modifiers_stuck (G : Glob E) (F : Fr) (program : Program G.prog) (ops : ModifierCalls E)
    (b : RBody E) (decorated : Body b) (m : RModInv E b.locals) (rest : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl)
    (why : String) (stuck : match G.prog.body (G.dispatchMod F.contract m.modifier) with
      | none => why = "modifier without a body"
      | some mb => m.ps.reverseAux [] ≠ mb.locals ∧ why = "modifier parameters")
    (st : AssumptionV2.State E []) :
    (ModifierStep.run G F program ops b decorated (m :: rest) locals bodyPath modsPath calls).run st =
      entry (ops.arguments (modsPath ++ [0, 0]) m.args) locals
        (fun _ _ s => (.error (.source (.stuck why)), s)) st := by
  unfold ModifierStep.run
  change (AM.sub locals (ops.arguments (modsPath ++ [0, 0]) m.args) >>= _).run st = _
  rw [AM.run_bind, SourceCall.sub_run, entry]
  rcases (ops.arguments (modsPath ++ [0, 0]) m.args).run (locals, st.2) with ⟨_ | vs, l1, after⟩
  · rfl
  · dsimp only
    split
    · next missing => simp only [missing] at stuck; subst stuck; rfl
    · next mb found =>
      simp only [found] at stuck
      rw [dif_neg stuck.1, stuck.2]; rfl

theorem placeholder_outside (pipeline : Roadmap.Pipeline) (n : Nat) (resume : Resume E)
    (locals : Locals E.layout Γ) (st : AssumptionV2.State E []) :
    (PlaceholderStep.run pipeline n resume none locals).run st =
      (.error (.source (.stuck "placeholder outside a modifier")), st) := rfl

/-- The slot does not hold the continuation's function frame. -/
theorem placeholder_frame (pipeline : Roadmap.Pipeline) (n : Nat) (resume : Resume E)
    (k : Continuation E) (locals : Locals E.layout Γ) (st : AssumptionV2.State E [])
    (frame : st.2.fnLocals.1 ≠ k.body.locals) :
    (PlaceholderStep.run pipeline n resume (some k) locals).run st =
      (.error (.source (.stuck "placeholder frame")), st) := by
  obtain ⟨l, ex, heap, events, logs, ⟨Γf, lf⟩, res⟩ := st
  unfold PlaceholderStep.run
  rw [AM.run_bind, read_run]
  dsimp only at frame ⊢
  rw [dif_neg frame]; rfl

/-- Legacy: the rest of the chain resumes on the current function locals. -/
theorem placeholder_legacy (n : Nat) (resume : Resume E) (k : Continuation E)
    (locals : Locals E.layout Γ) (cur : Locals E.layout k.body.locals) (st : AssumptionV2.State E [])
    (current : st.2.fnLocals = ⟨k.body.locals, cur⟩) :
    (PlaceholderStep.run .legacy n resume (some k) locals).run st =
      placed locals ((resume k cur).run st) := by
  obtain ⟨l, ex, heap, events, logs, fn, res⟩ := st
  dsimp only at current
  subst current
  unfold PlaceholderStep.run
  rw [AM.run_bind, read_run]
  dsimp only
  rw [dif_pos rfl]
  change (resume k cur >>= _).run _ = _
  rw [AM.run_bind, placed.eq_def]
  rcases (resume k cur).run _ with ⟨_ | lout, after⟩ <;> rfl

/-- viaIR: the rest of the chain resumes on the retained function locals with
the return prefix zeroed (which may halt). -/
theorem placeholder_viaIR (n : Nat) (resume : Resume E) (k : Continuation E)
    (locals : Locals E.layout Γ) (st : AssumptionV2.State E [])
    (frame : st.2.fnLocals.1 = k.body.locals) :
    (PlaceholderStep.run .viaIR n resume (some k) locals).run st =
      match (zeroInner n k.body.rs.length k.orig : Solidity.Source.EM E [] _).run st with
      | (.ok lin, after) => placed locals ((resume k lin).run after)
      | (.error why, after) => (.error (.source why), after) := by
  obtain ⟨l, ex, heap, events, logs, ⟨Γf, lf⟩, res⟩ := st
  dsimp only at frame
  subst frame
  unfold PlaceholderStep.run
  rw [AM.run_bind, read_run]
  dsimp only
  rw [dif_pos rfl, AM.run_bind, AM.lift_run]
  rcases (zeroInner n k.body.rs.length k.orig : Solidity.Source.EM E [] _).run _ with
    ⟨_ | lin, after⟩
  · rfl
  · change (resume k lin >>= _).run after = _
    dsimp only
    rw [AM.run_bind, placed.eq_def]
    rcases (resume k lin).run after with ⟨_ | lout, final⟩ <;> rfl

/-! The recursive family. -/

variable (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)

/-- Exhaustion: without fuel a modifier chain times out in the state it got. -/
theorem family_modifiers_zero (F : Fr) (known : Bool) (b : RBody E) (decorated : Body b)
    (mods : List (RModInv E b.locals)) (locals : Locals E.layout b.locals)
    (bodyPath modsPath : List Nat) (calls : List Decl) (st : AssumptionV2.State E []) :
    ((family G program plan 0).modifiers F known b decorated mods locals bodyPath modsPath
      calls).run st = (.error (.source .timeout), st) := rfl

/-- A placeholder statement of the family runs `PlaceholderStep`, resuming
through the family one level down. -/
theorem family_placeholder (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    (nps : Nat) (ph : Option (Continuation E)) {R : List STy} {M : Bool} {k : SCtx}
    (h : M = true) (locals : Locals E.layout Γ) :
    (family G program plan (n + 1)).statement F known path calls nps ph
        (.legacy (.placeholder h) : AssumptionV2.Stmt E R M k Γ Γ) locals =
      PlaceholderStep.run G.pipeline n ((family G program plan n).resume F known) ph locals := rfl

/-- The resumed rest of the chain. -/
theorem resume_eq (n : Nat) (F : Fr) (known : Bool) (k : Continuation E)
    (lin : Locals E.layout k.body.locals) :
    (family G program plan (n + 1)).resume F known k lin =
      ModifierStep.run G F program ((family G program plan n).modifierCalls F known k.calls) k.body
        k.decorated k.rest lin k.bodyPath k.modsPath k.calls := rfl

/-- At the last modifier the placeholder runs the function body (`bodyExit`). -/
theorem resume_nil (n : Nat) (F : Fr) (known : Bool) (k : Continuation E) (last : k.rest = [])
    (lin : Locals E.layout k.body.locals) (st : AssumptionV2.State E []) :
    ((family G program plan (n + 1)).resume F known k lin).run st =
      SourceCall.bodyExit (((family G program plan n).items F known k.bodyPath k.calls
        k.body.ps.length none k.decorated.items lin).run st) := by
  rw [resume_eq, last]
  exact SourceCall.modifiers_nil G F program _ k.body k.decorated lin _ _ _ st

/-- The family's `BodyCall` on a callee with a nonempty modifier list. -/
theorem body_cons (n : Nat) (cs : List Decl) (path : List Nat) (F : Fr) (known : Bool) (d : Decl)
    (b : RBody E) (found : G.prog.body d = some b) (m : RModInv E b.locals)
    (rest : List (RModInv E b.locals)) (mods : b.mods = m :: rest) {mb : RBody E}
    (modifier : G.prog.body (G.dispatchMod F.contract m.modifier) = some mb)
    (frame : m.ps.reverseAux [] = mb.locals) (locals : Locals E.layout b.locals)
    (st : AssumptionV2.State E []) :
    (((family G program plan (n + 1)).bodyCall G program cs) path F known d b found locals).run st =
      entry ((family G program plan n).converted F known (path ++ [1] ++ [0, 0]) (cs ++ [d]) m.args)
        locals (fun vs l1 s => leave b s.2.fnLocals (((family G program plan n).items F known
          (path ++ [1] ++ [0, 1]) (cs ++ [d] ++ [G.dispatchMod F.contract m.modifier]) mb.ps.length
          (some (cont G F b (program.body d b found) m rest l1 (path ++ [0]) (path ++ [1]) (cs ++ [d])))
          (program.body _ mb modifier).items (frame ▸ vs.onto (L0 E))).run (withFn s ⟨_, l1⟩))) st := by
  change (ModifierStep.run G F program _ b _ b.mods locals _ _ _).run st = _
  rw [mods]
  exact modifiers_cons G F program _ b _ m rest locals _ _ _ modifier frame st

/-- An internal call into a callee with a nonempty modifier list: frame entry,
the modifier chain on the callee's initial frame, delivery. -/
theorem internal_cons (n k : Nat) (calls : List Decl) (path : List Nat) (F : Fr) (d : Decl)
    {ps : List STy} (vs : Vals E.layout ps) (rs : List STy) {b : RBody E}
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (callFrame : rs.reverseAux (ps.reverseAux []) = b.locals) (m : RModInv E b.locals)
    (rest : List (RModInv E b.locals)) (mods : b.mods = m :: rest) {mb : RBody E}
    (modifier : G.prog.body (G.dispatchMod F.contract m.modifier) = some mb)
    (frame : m.ps.reverseAux [] = mb.locals) (st : AssumptionV2.State E []) :
    (InternalStep.run G F n true ((family G program plan (k + 1)).bodyCall G program calls)
      path d vs rs).run st =
      SourceCall.enter n rs (fun rv after =>
        entry ((family G program plan k).converted { F with checked := true } true
            (path ++ [0] ++ [1] ++ [0, 0]) (calls ++ [G.dispatchFn F.contract d]) m.args)
          (callFrame ▸ rv.onto (vs.onto (L0 E))) (fun ws l1 s => leave b s.2.fnLocals
            (((family G program plan k).items { F with checked := true } true
              (path ++ [0] ++ [1] ++ [0, 1])
              (calls ++ [G.dispatchFn F.contract d] ++ [G.dispatchMod F.contract m.modifier])
              mb.ps.length (some (cont G { F with checked := true } b
                (program.body (G.dispatchFn F.contract d) b found) m rest l1 (path ++ [0] ++ [0])
                (path ++ [0] ++ [1]) (calls ++ [G.dispatchFn F.contract d])))
              (program.body _ mb modifier).items (frame ▸ ws.onto (L0 E))).run
                (withFn s ⟨_, l1⟩))) after) st := by
  rw [SourceCall.internal_run G F n true _ path d vs rs found callFrame]
  congr 1
  funext rv after
  exact body_cons G program plan k calls (path ++ [0]) { F with checked := true } true _ b found m
    rest mods modifier frame _ after

end SourceModifier

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallModifierExecution
