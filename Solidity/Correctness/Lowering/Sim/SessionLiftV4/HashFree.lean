import Solidity.Correctness.Lowering.Sim.SessionLiftV4.AddressRefusal

/-! # A hash-free compilation is ready, hence refused

A code with no constructor program and no entry program runs no frame
(`run_frames_nil`), so its session hashes nothing and is `Ready` at every bound
without resource failure (`ready_of_hashed_nil`). The compilation of a raw
contract selecting no deployment and no entry (`silent`, which meets
`Compilation.Names` and `Compilation.Accepted` whenever its contract does) shows
a reverted deployment at every bound, so `Lift` refuses it for every diagram
once the Source deployment succeeds at some horizon (`lift_refused_silent`):
`SessionLift` needs more than a compilation that names the functions. -/
namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4

open Solidity.Roadmap (Event Outcome SessionEnv Fixed Address Action)
open Solidity.Roadmap.G49Final (Behaviour)
open Solidity.Semantics.IntrinsicSession (spec runOf Bound deploy run go step)
open Solidity.ContractWorld (Entry Role World)
open Solidity.Goals.Shrink.Lowering

section Frames

variable {contracts : List Contract} {main : Nat} {roles : Fin contracts.length → Role}
  {ctor : (k : Fin contracts.length) → Roadmap.Bytes → Option (Prog contracts[k] [] [])}
  {entry : (k : Fin contracts.length) → Roadmap.Bytes → Option (Entry contracts[k] Roadmap.Bytes)}
  {F : Fixed} {wire : Solidity.Semantics.IntrinsicSession.Wire} {r : Bound} {e : SessionEnv}

theorem step_frames_nil (noEntry : ∀ k b, entry k b = none) (h : List Event) (n : Nat)
    (w : World (Solidity.Semantics.IntrinsicSession.catalog contracts)) (a : Action) :
    (step entry F wire r e h n w a).frames = [] := by
  cases a with
  | credit => rfl
  | request q =>
    simp only [step, Solidity.Semantics.IntrinsicSession.request]
    split
    · rfl
    · split
      · rfl
      · rw [noEntry]

theorem go_frames_nil (noEntry : ∀ k b, entry k b = none) :
    ∀ (k : Nat) (h : List Event) (n : Nat)
      (w : World (Solidity.Semantics.IntrinsicSession.catalog contracts)),
      (go entry F wire r e h n w k).frames = []
  | 0, _, _, _ => rfl
  | k + 1, h, n, w => by
    simp only [go]
    split
    · rfl
    · split
      · exact step_frames_nil noEntry _ _ _ _
      · simp only [Solidity.Semantics.IntrinsicSession.Run.after, step_frames_nil noEntry,
          go_frames_nil noEntry k, List.append_nil]

theorem deploy_frames_nil (noCtor : ∀ k b, ctor k b = none) :
    (deploy main roles ctor F wire r e).frames = [] := by
  unfold deploy
  dsimp only
  split
  · rw [noCtor]
  · rfl

/-- **No constructor and no entry program: no frame runs.** -/
theorem run_frames_nil (noCtor : ∀ k b, ctor k b = none) (noEntry : ∀ k b, entry k b = none) :
    (run main roles ctor entry F wire .fresh e r).frames = [] := by
  simp only [run]
  split
  · exact deploy_frames_nil noCtor
  · simp only [Solidity.Semantics.IntrinsicSession.Run.after, deploy_frames_nil noCtor,
      go_frames_nil noEntry, List.append_nil]

end Frames

/-- The compilation of `C` that selects no deployment and no entry. -/
def silent (C : Contract) : Compilation := ⟨C, fun _ => none, fun _ => none⟩

theorem silent_names {E : Source.Env} {P : Source.SrcProg E} {c : Compilation} (h : c.Names P) :
    (silent c.C).Names P := h

theorem silent_accepted (C : Contract) : (silent C).Accepted :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- The silent compilation hashes nothing. -/
theorem silent_hashed_nil (F : Fixed) (C : Contract) (e : SessionEnv) (r : Bound) :
    Solidity.Semantics.IntrinsicSession.hashed F (loweredWorld (silent C)) e r = [] := by
  have frames : (runOf F (loweredWorld (silent C)) e r).frames = [] :=
    run_frames_nil (fun k _ => match k with | ⟨0, _⟩ => rfl)
      (fun k _ => match k with | ⟨0, _⟩ => rfl)
  simp only [Solidity.Semantics.IntrinsicSession.hashed, frames, List.flatMap_nil]
  rfl

/-- The silent compilation is ready at every bound without resource failure. -/
theorem silent_ready (F : Fixed) (C : Contract) (e : SessionEnv) (r : Bound) (noFail : r.NoFail) :
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld (silent C)))).Ready e r :=
  ready_of_hashed_nil F _ e r noFail (silent_hashed_nil F C e r)

/-- The transported bound has no resource failure. -/
theorem transport_noFail (D : Diagram) (n : Nat) : (transport D n).NoFail :=
  ⟨rfl, fun _ => rfl⟩

/-- The silent compilation's deployment reverts with no address. -/
theorem silent_events_head (F : Fixed) (C : Contract) (e : SessionEnv) (r : Bound) :
    ∃ rest, ((spec F).lang.sem (loweredWorld (silent C)) e r).events =
      deployEvent e (.revert []) none :: rest := by
  let x := loweredWorld (silent C)
  have stops : (deploy x.code.main x.code.roles x.code.ctor F
      Solidity.Semantics.IntrinsicSession.wire r e).stops = false := rfl
  have events : (deploy x.code.main x.code.roles x.code.ctor F
      Solidity.Semantics.IntrinsicSession.wire r e).events = [deployEvent e (.revert []) none] := rfl
  obtain ⟨rest, ext⟩ := Solidity.Semantics.IntrinsicSession.go_extends (entry := x.code.entry) (F := F)
    (wire := Solidity.Semantics.IntrinsicSession.wire) (r := r) (e := e) r.horizon
    (deploy x.code.main x.code.roles x.code.ctor F Solidity.Semantics.IntrinsicSession.wire r e).events 0
    (deploy x.code.main x.code.roles x.code.ctor F Solidity.Semantics.IntrinsicSession.wire r e).world
  refine ⟨rest, ?_⟩
  show (run x.code.main x.code.roles x.code.ctor x.code.entry F
    Solidity.Semantics.IntrinsicSession.wire .fresh e r).pfx.events = _
  simp only [run, stops, Bool.false_eq_true, if_false, Solidity.Semantics.IntrinsicSession.Run.after]
  rw [← ext, events]
  rfl

/-- **The silent compilation is refused** by every diagram, at every horizon
where the Source deployment succeeds (whatever its address). -/
theorem lift_refused_silent (D : Diagram) (F : Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (C : Contract) (e : SessionEnv) (n : Nat) (allowed : e.Allowed)
    {o : Roadmap.Bytes} {a : Address} {rest : List Event}
    (deploys : ((Source.sourceLangEvents E).sem P e n).events =
      deployEvent e (.success o) (some a) :: rest) :
    ¬ Lift D F P (silent C) := by
  refine lift_refused_head D F P (silent C) e n allowed
    (silent_ready F C e _ (transport_noFail D n)) deploys fun rest' same => ?_
  obtain ⟨rest'', head⟩ := silent_events_head F C e (transport D n)
  rw [head] at same
  have hd := (List.cons.inj same).1
  simp only [deployEvent, Event.deploy.injEq] at hd
  obtain ⟨-, -, -, -, h⟩ := hd
  cases h

end Solidity.Correctness.Lowering.Sim.SessionLiftV4
