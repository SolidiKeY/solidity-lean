import Solidity.Goals.LoweringSim
import Solidity.Goals.LoweringSessionV2
import Solidity.Correctness.Lowering.Sim.SessionLiftV4.HashFree
import Solidity.Examples.RedTeam.Statements.InFragmentNames

/-! # `loweringBySimulationV2` is false

**Claim.** `loweringBySimulationV2` asks for a diagram `D` with `SessionLift D`: every Source
program matched by name has a compilation whose lowered session refines its Source session.

**Culprit.** `SessionLift` (`Solidity/Goals/LoweringSession.lean`) quantifies over every allowed
environment, and the two sessions answer a request to an address without an instance
differently: `Source.runTx` shows `revert []`, `IntrinsicSession.request` shows `success []`.

**Witness.** `unfunded`: the deployment pays 1 wei from a zero balance, then one request of
value 0 is sent. For every compilation the creation reverts at the funding check, before any
constructor statement (`deploy_unfunded`), so the lowered session hashes nothing and is ready at
every horizon (`unfunded_ready`), and it shows `success []` for the request
(`lowered_events`). The Source session of any program whose constructor is not payable reverts
the same deployment and shows `revert []` (`source_events`). So `Lift` fails for every diagram,
every target parameters and every compilation (`lift_refused`), also at `F := P.fixed`: this is
not the address mismatch of `SessionLiftV4/AddressRefusal.lean`. `emptyProg`, the program with
no declaration, is matched by name by the empty contract (`emptyProg_inFragment`), hence
`not_sessionLift` and `loweringBySimulationV2_false`.

**Reach.** The refutation reads only the `SessionLift` conjunct. `loweringBySimulation` and
`loweringBySimulationV3` have the same conjunct and are false too. It does not apply to
`loweringBySimulationV4`, `V5` and `V6`: their environments satisfy `SessionEnv.ToDeployed`,
which `unfunded` does not (`unfunded_not_toDeployed`). Nothing is shown here about those goals, nor
about the other conjuncts of V2 (`SimulatesV2`, `FrameTotal`, `Total`).

**Status.** The goals and their pins are unchanged. -/

namespace Solidity.Examples.RedTeam.Statements.LoweringV2

open Solidity.Roadmap (Event Outcome SessionEnv Fixed Address Word Request)
open Solidity.Semantics.IntrinsicSession (spec)
open Solidity.Goals.Shrink.Lowering
open Solidity.Correctness.Lowering.Sim.SessionLiftV4 (deployEvent ready_of_hashed_nil
  transport_noFail silent)
open Solidity.Examples.RedTeam.Statements.InFragmentNames (inFragment_iff_names)

/-! ## The environment -/

/-- The one request: no value, to an address where nothing is deployed. -/
def req : Request := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, []⟩

/-- A deployment paying 1 wei from a zero balance, then `req`. -/
def unfunded : SessionEnv where
  deployer := ⟨1, by decide⟩
  deployNonce := ⟨0, by decide⟩
  deployValue := ⟨1, by decide⟩
  deployArgs := []
  balance := fun _ => ⟨0, by decide⟩
  hasCode := fun _ _ => false
  requests := fun _ i => if i = 0 then some (.request req) else none
  callee := fun _ => .answer (.success [])

theorem unfunded_allowed : unfunded.Allowed :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- `unfunded` is outside the environments of `SessionLiftV2` to `SessionLiftV4`. -/
theorem unfunded_not_toDeployed (F : Fixed) : ¬ SessionEnv.ToDeployed F unfunded := fun h =>
  let ⟨_, _, mem⟩ := h [] 0 req rfl
  nomatch mem

/-- The reverted deployment both sessions show. -/
def failed : Event := deployEvent unfunded (.revert []) none

/-- The event of `req` with an outcome. -/
def answered (o : Outcome) : Event := .tx req.sender req.target req.value req.timestamp req.input o

/-! ## The lowered session -/

section Target

open Solidity.ContractWorld (World Entry Role)
open Solidity.Semantics.IntrinsicSession
open Solidity.Semantics.IntrinsicStorage (Audit)

variable {contracts : List Contract} {main : Nat} {roles : Fin contracts.length → Role}
  {ctor : (k : Fin contracts.length) → Roadmap.Bytes → Option (Prog contracts[k] [] [])}
  {entry : (k : Fin contracts.length) → Roadmap.Bytes → Option (Entry contracts[k] Roadmap.Bytes)}
  {F : Fixed} {wire : Wire} {r : Bound}

/-- The creation reverts before its constructor runs, and its observer sees no hash. -/
theorem create_unfunded (n : Nat) (k : Fin contracts.length) (self : ContractWorld.Address)
    (body : Prog contracts[k] [] []) :
    Semantics.IntrinsicStorage.Frame.create n (initial roles unfunded).resetTransient k self body
      (deployContext wire unfunded) = Audit.lift (.error .revert) := by
  unfold Semantics.IntrinsicStorage.Frame.create
  split
  · rfl
  · show ite _ _ _ = _
    split
    · rfl
    · have poor (st) (payable) : (initial roles unfunded).resetTransient.enter (k := k) self
          (deployContext wire unfunded) st payable = .error .revert := by
        unfold World.enter
        exact if_pos (show (0 : Int) < 1 by decide)
      rw [poor]
      rfl

/-- **For every code the deployment reverts**, leaves no instance and hashes nothing. -/
theorem deploy_unfunded (noFail : r.NoFail) :
    let s := deploy main roles ctor F wire r unfunded
    s.events = [failed] ∧ s.stops = false ∧ (∀ a, s.world.accounts a = none) ∧
      ∀ f ∈ s.frames, f.inputs = {} := by
  unfold deploy
  dsimp only
  split
  · split
    · exact ⟨rfl, rfl, fun _ => rfl, List.forall_mem_nil _⟩
    · rename_i body _
      have refused := fun self => (Semantics.IntrinsicStorage.Frame.create_approx 0
        (initial roles unfunded).resetTransient ⟨main, ‹_›⟩ self body
        (deployContext wire unfunded)).eq (by rw [create_unfunded]; nofun)
      simp only [create_unfunded, Audit.result_lift] at refused
      rw [World.transact_failure _ _ _ (refused _).symm]
      simp only [noFail.1, Bool.false_eq_true, if_false]
      refine ⟨rfl, rfl, fun _ => rfl, fun f mem => ?_⟩
      cases List.mem_singleton.1 mem
      unfold Frame.inputs
      split
      · simp only [Frame.inputsAt, create_unfunded]; rfl
      · rfl
  · exact ⟨rfl, rfl, fun _ => rfl, List.forall_mem_nil _⟩

/-- The session's events and hashes at every bound without resource failure. -/
theorem run_unfunded (noFail : r.NoFail) :
    let ρ := run main roles ctor entry F wire .fresh unfunded r
    (ρ.pfx.events = [failed] ∨ ρ.pfx.events = [failed, answered (.success [])]) ∧
      ∀ f ∈ ρ.frames, f.inputs = {} := by
  obtain ⟨events, stops, bare, inputs⟩ := deploy_unfunded (main := main) (roles := roles)
    (ctor := ctor) (F := F) (wire := wire) noFail
  have step_req (h) (w : World (catalog contracts)) (none_ : ∀ a, w.accounts a = none) :
      step entry F wire r unfunded h 0 w (.request req) =
        { events := [answered (.success [])], world := w, frames := [] } := by
    simp only [step, request, none_]
    exact if_neg fun h => h (Nat.zero_le _)
  simp only [run, stops, Bool.false_eq_true, if_false, Run.after, events]
  cases r.horizon with
  | zero => exact ⟨.inl rfl, by simpa only [go, List.append_nil] using inputs⟩
  | succ k =>
    rw [go_step (a := .request req) rfl (by rw [step_req _ _ bare]), step_req _ _ bare]
    cases k with
    | zero => exact ⟨.inr rfl, by simpa only [go, Run.after, List.append_nil] using inputs⟩
    | succ k =>
      dsimp only
      rw [go_idle rfl]
      exact ⟨.inr rfl, by simpa only [Run.after, List.append_nil] using inputs⟩

end Target

section Ready

variable [FreshNames]

open Solidity.Semantics.IntrinsicSession in
/-- Every compilation's lowered session is ready at every horizon. -/
theorem unfunded_ready (F : Fixed) (c : Compilation) (D : Diagram) (n : Nat) :
    (Roadmap.G49Final.Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld c))).Ready
      unfunded (transport D n) := by
  refine ready_of_hashed_nil F _ _ _ (transport_noFail D n) ?_
  show [] ++ (runOf F (loweredWorld c) unfunded (transport D n)).frames.flatMap _ = []
  refine List.flatMap_eq_nil_iff.2 fun f mem => ?_
  rw [(run_unfunded (transport_noFail D n)).2 f mem]
  rfl

/-- **The lowered session**, for every compilation: the request, if reached, succeeds. -/
theorem lowered_events (F : Fixed) (c : Compilation) (D : Diagram) (n : Nat) :
    ((spec F).lang.sem (loweredWorld c) unfunded (transport D n)).events = [failed] ∨
      ((spec F).lang.sem (loweredWorld c) unfunded (transport D n)).events =
        [failed, answered (.success [])] :=
  (run_unfunded (transport_noFail D n)).1

end Ready

/-! ## The Source session -/

section Source

open Solidity.Source Solidity.Source.EM

/-- The Source deployment reverts and leaves no code. -/
theorem source_deploy {E : Env} (P : SrcProg E)
    (nonpayable : E.ctorPayable P.main = false) (addr : Address) (n : Nat) :
    let r := runAt (deployRun P unfunded addr) (St.init E) n
    r.1 = .ok (.revert []) ∧ r.2.events = [failed] ∧
      ∀ a, (r.2.ex.world.accounts a).code = none := by
  simp only [runAt, deployRun, deploy, nonpayable]
  refine ⟨rfl, rfl, fun a => ?_⟩
  refine (congrArg (fun x : ExecState E.layout E.lay E.lay => (x.world.accounts a).code)
    (Eq.trans ?_ (ExecState.undo_apply (St.init E).ex (.account addr fun _ =>
      { balance := 0 + 1, nonce := 1, code := none, storage := Storage.empty })))).trans rfl
  rfl

/-- A Source transaction to an address without code reverts. -/
theorem source_request {E : Env} (P : SrcProg E) (s : St E) (n : Nat)
    (h : ∀ a, (s.ex.world.accounts a).code = none) :
    let r := runAt (fun f => runTx (P.glob unfunded) f req) s n
    r.1 = .ok (.revert []) ∧ r.2.events = s.events ++ [answered (.revert [])] := by
  have run : (runTx (P.glob unfunded) n req).run (L0 E, s) =
      (.ok (.revert []), (L0 E, { s with
        ex := s.ex.endTx, events := s.events ++ [answered (.revert [])] })) := by
    have lookup : (instanceAt (Γ := []) { P.glob unfunded with timestamp := req.timestamp }
        req.target).run (L0 E, s) = (.ok none, (L0 E, s)) := by
      simp only [instanceAt, EM.st, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift,
        ExceptT.lift, StateT.get, Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, h]
    simp only [runTx, mark, EM.st, EM.modSt, emitEvent, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, StateT.get, Functor.map, StateT.map, pure, ExceptT.pure,
      StateT.pure] at lookup ⊢
    rw [lookup]
    rfl
  simp only [runAt, run, true_and]

/-- A run that completes at once is the first completed one. -/
theorem firstDone_at_zero {α σ : Type} {f : Nat → Except Halt α × σ} {o : α}
    (ok : (f 0).1 = .ok o) (n : Nat) : firstDone f n = some (0, (.ok o, (f 0).2)) := by
  refine firstDone_mono f (Nat.zero_le n) ?_
  simp only [firstDone, List.range_succ, List.range_zero, List.nil_append,
    List.findSome?_cons, Done, ok, if_true]
  rw [← ok]

/-- **The Source session**, for every program whose constructor is not payable. -/
theorem source_events {E : Env} (P : SrcProg E)
    (nonpayable : E.ctorPayable P.main = false) :
    ((sourceLangEvents E).sem P unfunded (1 : Nat)).events =
      [failed, answered (.revert [])] := by
  obtain ⟨ok, events, bare⟩ := source_deploy P nonpayable
    (P.fixed.createAddress unfunded.deployer unfunded.deployNonce) 0
  obtain ⟨ok', events'⟩ := source_request P _ 0 bare
  have funded (h) : requestFunded P.fixed unfunded.balance h req = true :=
    decide_eq_true (Nat.zero_le _)
  show (sessionFromEvents P unfunded _ 1).events = _
  unfold sessionFromEvents
  rw [firstDone_at_zero ok 1]
  have next (h) : unfunded.requests h 0 = some (.request req) := rfl
  simp only [sessionGoEvents, next, funded, if_true]
  rw [firstDone_at_zero ok' 1]
  simp only [events', events]
  rfl

end Source

/-! ## The refutation -/

section Refutation

variable [FreshNames]

/-- **No compilation refines the Source session**: `Lift` fails for every diagram, every target
parameters, every Source program whose constructor is not payable and every compilation. -/
theorem lift_refused (D : Diagram) (F : Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (nonpayable : E.ctorPayable P.main = false) (c : Compilation) : ¬ Lift D F P c := by
  rintro ⟨⟨pc, abs, need⟩, -⟩
  have ready : (sourceBehaviour D F P (loweredWorld c)).Ready (pc.envAbs unfunded) (1 : Nat) := by
    rw [abs]
    exact ⟨trivial, unfunded_ready F c D 1, trivial⟩
  have le := (pc.need_ok unfunded (1 : Nat) unfunded_allowed ready).2.1
  rw [abs, need] at le
  change ((Source.sourceLangEvents E).sem P unfunded (1 : Nat)).events <+:
    ((spec F).lang.sem (loweredWorld c) unfunded (transport D 1)).events at le
  rw [source_events P nonpayable] at le
  rcases lowered_events F c D 1 with h | h <;> rw [h] at le
  · exact absurd le.length_le (by decide)
  · have same := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 le).2).1
    simp only [answered, Event.tx.injEq, reduceCtorEq, and_false] at same

/-- Parameters with a constant hash; `lift_refused` holds at every parameters. -/
def params : Fixed where
  evm := { keccak := fun _ => 0, keccak_lt := fun _ => by decide,
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun balance _ a => balance a
  regionLen := 1
  rootSlots := 1

/-- The Source program with no declaration. -/
def emptyProg : Source.SrcProg ⟨[]⟩ where
  prog := { body := fun _ => none, consts := fun _ => none, inits := fun _ => [],
            ctor := fun _ => none, ctorLocals := fun _ => [], baseArgs := fun _ => [],
            contracts := ["C"] }
  pipeline := .legacy
  fixed := params
  main := "C"

omit [FreshNames] in
/-- No declaration of `emptyProg` is a function with a body. -/
theorem emptyProg_no_fun (d : Source.Decl) (rb : Source.RBody ⟨[]⟩) : ¬ SrcFun emptyProg d rb :=
  fun ⟨body, _⟩ => by simp only [emptyProg, reduceCtorEq] at body

/-- The contract with no declaration. -/
def emptyContract : Contract := { vars := [] }

/-- The empty contract matches `emptyProg` by name, so it is in the fragment. -/
theorem emptyProg_inFragment : InFragment emptyProg := by
  refine (inFragment_iff_names _).2 ⟨silent emptyContract,
    fun d rb h => absurd h (emptyProg_no_fun d rb), fun f fd h => ?_⟩
  have none_ : (silent emptyContract).C.funs = [] := rfl
  rw [none_] at h
  cases h

/-- **`SessionLift` is false for every diagram.** -/
theorem not_sessionLift (D : Diagram) : ¬ SessionLift D := fun lift =>
  let ⟨c, _, _, _, h⟩ := lift params _ emptyProg emptyProg_inFragment
  lift_refused D params emptyProg rfl c h

end Refutation

/-- **`loweringBySimulationV2` is false.** -/
theorem loweringBySimulationV2_false : ¬ Solidity.Goals.loweringBySimulationV2 :=
  fun ⟨_, D, _, _, _, lift⟩ =>
    letI : FreshNames := productionNames
    not_sessionLift D lift

/-- `loweringBySimulation` has the same conjunct and is false. -/
theorem loweringBySimulation_false : ¬ Solidity.Goals.loweringBySimulation :=
  fun ⟨_, D, _, _, lift⟩ =>
    letI : FreshNames := productionNames
    not_sessionLift D lift

/-- `loweringBySimulationV3` has the same conjunct and is false. -/
theorem loweringBySimulationV3_false : ¬ Solidity.Goals.loweringBySimulationV3 :=
  fun ⟨_, D, _, _, _, lift⟩ =>
    letI : FreshNames := productionNames
    not_sessionLift D lift

open Lean Elab Command in
run_elab do
  let targets := [``unfunded_not_toDeployed, ``lift_refused, ``emptyProg_inFragment,
    ``not_sessionLift, ``loweringBySimulationV2_false, ``loweringBySimulation_false,
    ``loweringBySimulationV3_false]
  let (_, state) := ((targets.forM CollectAxioms.collect).run (← getEnv)).run {}
  unless state.axioms.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {state.axioms}"

end Solidity.Examples.RedTeam.Statements.LoweringV2
