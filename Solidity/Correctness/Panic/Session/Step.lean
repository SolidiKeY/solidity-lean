import Solidity.Correctness.Panic.SessionLaw
import Solidity.Correctness.IntrinsicSession.Laws.Frames.Steps

/-!
# The panic-carrying step of a session

`deploy` and `step` are the current ones (`Semantics.IntrinsicSession.deploy`, `step`) but where
a body runs: there the deployment is `SessionLaw.transact` of `SessionLaw.create`, and a request
`SessionLaw.transact` of `SessionLaw.call`. A dropped request, a credit, an address without an
instance, unresolved input and a frame the bound fails run no body and are the current step.
As in the current session every frame runs with the empty response table.

**A result without bytes** is one that exhausted or diverged, or a request's uncovered one (a
return decoder that halts with the codeless `THalt.panic`). `outcomeOf` gives it none, no event
is made up for it, and the session stops there, its frame recorded and its world unchanged.
-/

namespace Solidity.Correctness.Panic.Session

open Solidity.Roadmap
open Solidity.Semantics.IntrinsicSession (Bound StepOut Frame catalog initial deployContext wire
  Funded)
open Solidity.Goals.IntrinsicSession (Code)
open Solidity.ContractWorld (World Handle Entry)
open Solidity.Correctness.Panic.SessionLaw
open Solidity.Lowering.V08.EnvironmentProjection
  (liftWord liftAddress lowerAddress requestContext)

/-- The outcome of a frame, when it has one: its data, or its failure's exact bytes. -/
def outcomeOf : FrameResult Bytes → Option Outcome
  | .ok data => some (.success data)
  | .error halt => halt.bytes.map .revert

theorem outcomeOf_eq {res : FrameResult Bytes} {out : Outcome} :
    outcomeOf res = some out ↔ Matches res out := by
  cases res <;>
    simp only [outcomeOf, Matches, Option.map_eq_some_iff, Option.some.injEq, @eq_comm _ out]

/-- A frame has no outcome exactly when it is not completed or not covered. -/
theorem outcomeOf_none {res : FrameResult Bytes} :
    outcomeOf res = none ↔ ¬ (completed res = true ∧ covered res = true) := by
  rw [← exists_matches, Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, outcomeOf_eq, not_exists]

variable (F : Fixed) (code : Code) (r : Bound) (e : SessionEnv)

/-- The transaction of the request `q` at the boundary world `w`, resolved to `entry` of `k`. -/
def callOf (w : World code.catalog) (q : Request) (k : Fin code.contracts.length)
    (entry : Entry (code.catalog k) Bytes) : World code.catalog × FrameResult Bytes :=
  transact (w.atTime (liftWord q.timestamp)) fun v =>
    call v (⟨liftAddress q.target⟩ : Handle k) entry (requestContext q [])

/-- The deployment of the constructor `body` of `k` from the initial world. -/
def createOf (k : Fin code.contracts.length) (body : Prog (code.catalog k) [] []) :
    World code.catalog × FrameResult (Handle k) :=
  transact (initial code.roles e) fun v =>
    create v k (liftAddress (F.createAddress e.deployer e.deployNonce)) body
      (deployContext wire e)

/-- **The step of a session**: an affordable request that resolves runs `callOf`, at a bound that
does not fail it. Everything else is the current step. -/
noncomputable def step (h : List Event) (n : Nat) (w : World (catalog code.contracts))
    (a : Action) : StepOut (catalog code.contracts) :=
  let current := Semantics.IntrinsicSession.step code.entry F wire r e h n w a
  match a with
  | .credit .. => current
  | .request q =>
    if ¬ Funded F e h q ∨ r.fails n = true then current else
    match w.accounts (liftAddress q.target) with
    | none => current
    | some ⟨k, _⟩ =>
      match code.entry k q.input with
      | none => current
      | some entry =>
        let res := callOf code w q k entry
        let frames := [⟨(w.atTime (liftWord q.timestamp)).resetTransient,
          .call ⟨liftAddress q.target⟩ entry, requestContext q []⟩]
        match outcomeOf res.2 with
        | some out =>
          { events := [.tx q.sender q.target q.value q.timestamp q.input out], world := res.1,
            frames }
        | none => { events := [], world := w, frames, stops := true }

/-- **The deployment of a session**: a constructor that resolves runs `createOf`, at a bound that
does not fail it. Everything else is the current deployment. -/
noncomputable def deploy : StepOut (catalog code.contracts) :=
  let current := Semantics.IntrinsicSession.deploy code.main code.roles code.ctor F wire r e
  if r.deployFails then current else
  if hk : code.main < code.contracts.length then
    match code.ctor ⟨code.main, hk⟩ e.deployArgs with
    | none => current
    | some body =>
      let res := createOf F code e ⟨code.main, hk⟩ body
      let this := F.createAddress e.deployer e.deployNonce
      let frames := [⟨(initial code.roles e).resetTransient,
        .create ⟨code.main, hk⟩ (liftAddress this) body, deployContext wire e⟩]
      let done out address := Event.deploy e.deployer e.deployValue e.deployArgs out address
      match res.2 with
      | .ok _ => { events := [done (.success []) (some this)], world := res.1, frames }
      | .error halt =>
        match halt.bytes with
        | some data => { events := [done (.revert data) none], world := res.1, frames }
        | none => { events := [], world := initial code.roles e, frames, stops := true }
  else current

/-! ## What a step does -/

variable {F code r e} {h : List Event} {n : Nat} {w : World (catalog code.contracts)}
  {q : Request} {k : Fin code.contracts.length} {st : Storage (code.catalog k)}
  {entry : Entry (code.catalog k) Bytes}

/-- A step reads the bound's failures only. -/
theorem step_bound {r' : Bound} (same : r.fails = r'.fails) :
    step F code r e = step F code r' e := by
  funext h n w a
  simp only [step, same, Semantics.IntrinsicSession.step_bound same]

theorem deploy_bound {r' : Bound} (same : r.deployFails = r'.deployFails) :
    deploy F code r e = deploy F code r' e := by
  simp only [deploy, same, Semantics.IntrinsicSession.deploy_bound same]

/-- An unaffordable request is dropped. -/
theorem step_dropped (unfunded : ¬ Funded F e h q) :
    step F code r e h n w (.request q) = { events := [], world := w, frames := [] } := by
  simp only [step, unfunded, not_false_eq_true, true_or, if_true,
    Semantics.IntrinsicSession.step, Semantics.IntrinsicSession.request]

/-- An affordable request shows one transaction, its own, or stops. -/
theorem step_request (funded : Funded F e h q) :
    (step F code r e h n w (.request q)).stops = true ∧
        (step F code r e h n w (.request q)).events = [] ∨
      (step F code r e h n w (.request q)).stops = false ∧
        ∃ out, (step F code r e h n w (.request q)).events =
          [.tx q.sender q.target q.value q.timestamp q.input out] := by
  simp only [step, Semantics.IntrinsicSession.step, Semantics.IntrinsicSession.request, funded,
    not_true_eq_false, false_or, if_false]
  repeat' split
  all_goals simp_all

/-- A step that shows nothing and goes on is a dropped request, the same at every bound. -/
theorem step_silent {a : Action} {r' : Bound} (go : (step F code r e h n w a).stops = false)
    (silent : (step F code r e h n w a).events = []) :
    step F code r' e h n w a = step F code r e h n w a := by
  cases a with
  | credit => exact nomatch silent
  | request q =>
    by_cases funded : Funded F e h q
    · rcases step_request (r := r) (n := n) (w := w) funded with ⟨stop, _⟩ | ⟨_, _, shows⟩
      · exact nomatch go.symm.trans stop
      · exact nomatch silent.symm.trans shows
    · rw [step_dropped funded, step_dropped funded]

/-- **A resolved affordable request is the panic-carrying frame** at a bound that does not
fail it. -/
theorem step_call (funded : Funded F e h q)
    (installed : w.accounts (liftAddress q.target) = some ⟨k, st⟩)
    (resolved : code.entry k q.input = some entry) (enough : r.fails n = false) :
    let s := step F code r e h n w (.request q)
    (∀ out, outcomeOf (callOf code w q k entry).2 = some out →
      s.events = [.tx q.sender q.target q.value q.timestamp q.input out] ∧
        s.world = (callOf code w q k entry).1 ∧ s.stops = false) ∧
    (outcomeOf (callOf code w q k entry).2 = none → s.stops = true) := by
  dsimp only [step]
  rw [if_neg (by simp [funded, enough])]
  split
  · rename_i none; exact nomatch installed.symm.trans none
  · rename_i k' st' hk
    cases installed.symm.trans hk
    rw [resolved]
    dsimp only
    constructor
    · intro out eq; rw [eq]; exact ⟨rfl, rfl, rfl⟩
    · intro eq; rw [eq]

/-- A bound that fails the frame shows a revert with empty data. -/
theorem step_fails (funded : Funded F e h q)
    (installed : w.accounts (liftAddress q.target) = some ⟨k, st⟩)
    (resolved : code.entry k q.input = some entry) (fails : r.fails n = true) :
    (step F code r e h n w (.request q)).events =
      [.tx q.sender q.target q.value q.timestamp q.input (.revert [])] := by
  dsimp only [step]
  rw [if_pos (.inr fails)]
  exact Semantics.IntrinsicSession.request_fails (x := ⟨code, .fresh⟩) funded installed resolved
    fails

/-- The deployment shows its event, or stops. -/
theorem deploy_shows (go : (deploy F code r e).stops = false) :
    (deploy F code r e).events ≠ [] := by
  revert go
  simp only [deploy, Semantics.IntrinsicSession.deploy]
  repeat' split
  all_goals simp_all

/-- **A resolved deployment is the panic-carrying creation** at a bound that does not fail it:
it shows an outcome and address the frame `MatchesCreation`, and reaches its world. -/
theorem deploy_create (hk : code.main < code.contracts.length)
    {body : Prog (code.catalog ⟨code.main, hk⟩) [] []}
    (resolved : code.ctor ⟨code.main, hk⟩ e.deployArgs = some body)
    (enough : r.deployFails = false) :
    let s := deploy F code r e
    let res := createOf F code e ⟨code.main, hk⟩ body
    (completed res.2 = true → s.stops = false ∧ s.world = res.1 ∧ ∃ out address,
      s.events = [.deploy e.deployer e.deployValue e.deployArgs out address] ∧
        MatchesCreation res.2 out address) ∧
    (completed res.2 = false → s.stops = true ∧ s.events = []) := by
  have cover : covered (createOf F code e ⟨code.main, hk⟩ body).2 = true :=
    transact_covered.trans (create_covered ..)
  have address : ∀ {d}, (createOf F code e ⟨code.main, hk⟩ body).2 = .ok d →
      lowerAddress d.address = F.createAddress e.deployer e.deployNonce := by
    intro d ok
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := transact_create_commits ok
    exact Lowering.V08.EnvironmentProjection.lower_lift_address _
  dsimp only [deploy]
  rw [if_neg (by simp [enough]), dif_pos hk, resolved]
  dsimp only
  cases eq : (createOf F code e ⟨code.main, hk⟩ body).2 with
  | ok d => exact ⟨fun _ => ⟨rfl, rfl, _, _, rfl, rfl, by rw [address eq]⟩, fun no => nomatch no⟩
  | error halt =>
    rw [eq] at cover
    have some_ := halt.bytes_isSome
    rw [show halt.coded = true from cover, Bool.and_true] at some_
    dsimp only
    cases bytes : halt.bytes with
    | some data =>
      rw [bytes] at some_
      exact ⟨fun _ => ⟨rfl, rfl, _, _, rfl, ⟨data, bytes, rfl⟩, rfl⟩,
        fun no => nomatch some_.trans no⟩
    | none =>
      rw [bytes] at some_
      exact ⟨fun yes => (nomatch some_.trans yes), fun _ => ⟨rfl, rfl⟩⟩

/-- A bound that fails the deployment shows a revert with empty data and no address. -/
theorem deploy_fails (hk : code.main < code.contracts.length)
    {body : Prog (code.catalog ⟨code.main, hk⟩) [] []}
    (resolved : code.ctor ⟨code.main, hk⟩ e.deployArgs = some body)
    (fails : r.deployFails = true) :
    (deploy F code r e).events =
        [.deploy e.deployer e.deployValue e.deployArgs (.revert []) none] ∧
      (deploy F code r e).stops = false := by
  rw [deploy, if_pos fails]
  exact Semantics.IntrinsicSession.deploy_fails hk resolved fails

end Solidity.Correctness.Panic.Session
