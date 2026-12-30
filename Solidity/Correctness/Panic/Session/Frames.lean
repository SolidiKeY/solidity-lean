import Solidity.Correctness.Panic.Session.Machine

/-!
# The restated laws of the panic-carrying session

`FrameLaws` states the two fields of `Goals.IntrinsicSession.Laws` that name a frame, `transacts`
and `deploys`, over the panic-carrying one: `SessionLaw.transact`, `call` and `create` for
`World.transact`, `World.call` and `World.create`, `completed` for `Ends`, and `Matches` and
`MatchesCreation` for the current outcome relations. `frame_laws` proves them for `spec P F` and
`view P F` at every `P`.

The premises are those of the current fields; the proof does not use those on `callsBack`, the
response table, the sender's funds and `this ≠ e.deployer`. `covered` is a further premise of one clause only,
that a completed transaction is observed: a completed uncovered one has no outcome. By the second
clause of `transacts`, a result without an outcome adds nothing to the history at any bound
without resource failure. `deploys` needs no such premise, since every creation is covered.

Beyond these, the new relations fix the bytes of every failure that has an outcome. A creation
that succeeds shows `[]`, not some data, and the address of the handle it returns, where the
current field names `this`. The world of the first boundary `Shows` the frame's world after a
failure too, not only after a success; the current field leaves that world open.
-/

namespace Solidity.Correctness.Panic.Session

open Solidity.Roadmap
open Solidity.Semantics.IntrinsicSession (Bound Bound.upto Start catalog Run.Le StepOut prefix_head)
open Solidity.Goals.IntrinsicSession (Code TypedWorld View Good Observed Funded)
open Solidity.ContractWorld (World Handle Entry)
open Solidity.Correctness.Panic.SessionLaw
open Solidity.Lowering.V08.EnvironmentProjection
  (liftWord liftAddress requestContext)

/-- **The laws of a session that read a frame**, over the panic-carrying frames. -/
structure FrameLaws (F : Fixed) (I : IntrinsicSpec) (V : View I) : Prop where
  /-- **A transaction that never leaves its contract is the actual panic-carrying frame**, under
  the premises below. Shown without resource failure, it has the outcome the frame `Matches`, and
  a listed world that `Shows` the frame's is the next boundary. As the first event of a session,
  at any admissible bound, its outcome is that one or an empty revert. -/
  transacts : ∀ x en h n (code : Code) (cw : World code.catalog) (q : Request)
      (k : Fin code.contracts.length) (st : Storage (code.catalog k))
      (entry : Entry (code.catalog k) Bytes),
    I.lang.Allowed en → V.Boundary x en h n ⟨code, cw⟩ →
    (I.session en).requests h n = some (.request q) → Funded F (I.session en) h q →
    cw.accounts (liftAddress q.target) = some ⟨k, st⟩ → code.entry k q.input = some entry →
    Prog.callsBack true entry.body = false →
    (liftWord q.value).1 ≤ (cw.funds (liftAddress q.sender)).1 →
    let p := I.ofWorld x
    let frame := fun ext => transact (cw.atTime (liftWord q.timestamp)) fun w =>
      call w (⟨liftAddress q.target⟩ : Handle k) entry (requestContext q ext)
    let res := frame []
    let done := Event.tx q.sender q.target q.value q.timestamp q.input
    (∀ ext, frame ext = res) →
    (completed res.2 = true → covered res.2 = true → ∃ out, Observed I p en (h ++ [done out])) ∧
    (∀ r, Good I r → h <+: (I.lang.sem p en r).events →
      (I.lang.sem p en r).events = h ∨ ∃ out,
        h ++ [done out] <+: (I.lang.sem p en r).events ∧ Matches res.2 out ∧
        ∃ ω ∈ I.worlds p en r, (V.typed ω).Shows code res.1 ∧
          V.Boundary x en (h ++ [done out]) (n + 1) (V.typed ω)) ∧
    ∀ r, I.lang.Admissible r → h = [] → ∀ out, [done out] <+: (I.lang.sem p en r).events →
      Matches res.2 out ∨ out = .revert []
  /-- **A deployment that never leaves its contract is the actual panic-carrying creation**, under
  the premises below. Shown without resource failure, it has the outcome and address the creation
  `MatchesCreation`, and a world that `Shows` the creation's is the first boundary. At any
  admissible bound its outcome is that one or an empty revert without an address. -/
  deploys : ∀ (code : Code) (en : I.lang.Env) (k : Fin code.contracts.length)
      (body : Prog (code.catalog k) [] []),
    I.lang.Allowed en → k.val = code.main →
    code.ctor k (I.session en).deployArgs = some body → Prog.callsBack true body = false →
    let e := I.session en
    let p := I.ofWorld (V.initial code)
    let this := F.createAddress e.deployer e.deployNonce
    e.deployValue.val ≤ (e.balance e.deployer).val → this ≠ e.deployer →
    let frame := fun ext =>
      transact (World.empty code.catalog (Goals.IntrinsicSession.funds e.balance) code.roles)
        fun w => create w k (liftAddress this) body
          { sender := liftAddress e.deployer, mode := .ordinary (liftWord e.deployValue),
            ext := ext }
    let res := frame []
    let done := Event.deploy e.deployer e.deployValue e.deployArgs
    (∀ ext, frame ext = res) →
    (completed res.2 = true → ∃ out address, Observed I p en [done out address]) ∧
    (∀ r, Good I r → (I.lang.sem p en r).events ≠ [] → ∃ out address,
      [done out address] <+: (I.lang.sem p en r).events ∧ MatchesCreation res.2 out address ∧
        ∃ t', t'.Shows code res.1 ∧ V.Boundary (V.initial code) en [done out address] 0 t') ∧
    ∀ r, I.lang.Admissible r → ∀ out address,
      [done out address] <+: (I.lang.sem p en r).events →
      (out = .revert [] ∧ address = none) ∨ MatchesCreation res.2 out address

/-! ## Runs past a boundary -/

theorem not_shown {x : Event} {l : List Event} (shown : [x] <+: l) (none : l = []) : False := by
  subst none; cases List.prefix_nil.1 shown

section At

variable {contracts : List Contract} {e : SessionEnv} {step : StepFn contracts}
  {deploy : StepOut (catalog contracts)} {start : Semantics.IntrinsicSession.SessionWorld contracts}
  {h : List Event} {n m : Nat} {w : World (catalog contracts)} {a : Action}

/-- A run short of a boundary shows a prefix of its history. -/
theorem At.below (b : At e step deploy start h n w) (le : m ≤ n) :
    (iterate e step deploy start m).run.pfx.events <+: h :=
  b.2 ▸ (iterate_mono le).1.1

/-- **A run that has reached a boundary's history** shows no more, or shows its next action, which
completed and whose world is listed. -/
theorem At.after (b : At e step deploy start h n w) (next : e.requests h n = some a)
    (pre : h <+: (iterate e step deploy start m).run.pfx.events) :
    (iterate e step deploy start m).run.pfx.events = h ∨ (step h n w a).stops = false ∧
      h ++ (step h n w a).events <+: (iterate e step deploy start m).run.pfx.events ∧
      (step h n w a).world ∈ (iterate e step deploy start m).run.worlds := by
  by_cases lt : n < m
  · cases stop : (step h n w a).stops with
    | true => exact .inl (by rw [b.stops next stop lt])
    | false =>
      have ⟨⟨_, events⟩, listed⟩ := b.next next stop
      have le := iterate_mono (e := e) (step := step) (deploy := deploy) (start := start) lt
      exact .inr ⟨rfl, events ▸ le.1.1, le.2.1.subset listed⟩
  · have short := b.below (Nat.le_of_not_lt lt)
    exact .inl (short.eq_of_length (Nat.le_antisymm short.length_le pre.length_le))

theorem iterate_fresh : iterate e step deploy .fresh 0 = extend ⟨⟨[], none⟩, [], []⟩ deploy := rfl

end At

variable {P : Preimages} {F : Fixed} {x : Start} {e : SessionEnv} {r : Bound}

/-- **A boundary's history is observed.** -/
theorem Boundary.observed {h : List Event} {n : Nat} {t : TypedWorld} (b : Boundary F x e h n t) :
    Observed (spec P F) x e h :=
  let ⟨_, _, _, events⟩ := b
  ⟨.upto n, ⟨trivial, rfl, fun _ => rfl⟩, events ▸ List.prefix_refl _⟩

/-- A fresh session at any bound shows its deployment, unless that stops. -/
theorem fresh_shows (code : Code) : (deploy F code r e).stops = true ∧
      (runOf F (.initial code) e r).pfx.events = [] ∨
    (deploy F code r e).stops = false ∧
      (deploy F code r e).events <+: (runOf F (.initial code) e r).pfx.events := by
  have zero := iterate_fresh (e := e) (step := step F code r e) (deploy := deploy F code r e)
  cases stop : (deploy F code r e).stops <;> rw [extend, stop] at zero
  · have le := iterate_mono (e := e) (step := step F code r e) (deploy := deploy F code r e)
      (start := .fresh) (Nat.zero_le r.horizon)
    rw [zero] at le
    exact .inr ⟨rfl, le.1.1⟩
  · refine .inl ⟨rfl, ?_⟩
    have eq : reach F (.initial code) r e r.horizon = _ :=
      iterate_ended (by exact congrArg Reached.here zero) (Nat.zero_le _)
    exact (congrArg (·.run.pfx.events) eq).trans (congrArg (·.run.pfx.events) zero)

/-! ## The laws -/

/-- **The panic-carrying session satisfies the restated laws**, whatever its preimages are. -/
theorem frame_laws (P : Preimages) (F : Fixed) : FrameLaws F (spec P F) (view P F) where
  transacts := by
    rintro x en h n code cw q k st entry - ⟨w, eq, b⟩ next funded installed resolved - -
    cases eq
    intro p frame res done _
    have call := fun r fine =>
      step_call (F := F) (r := r) (n := n) (e := en) funded installed resolved fine
    have good := call (.upto 0) rfl
    refine ⟨fun ends cover => ?_, fun r fine pre => ?_, ?_⟩
    · obtain ⟨out, is⟩ := exists_matches.2 ⟨ends, cover⟩
      obtain ⟨evs, -, go⟩ := good.1 out (outcomeOf_eq.2 is)
      have nb := (b.next next go).1
      rw [evs] at nb
      exact ⟨out, Boundary.observed ⟨_, rfl, nb⟩⟩
    · change h <+: (runOf F x en r).pfx.events at pre
      change (runOf F x en r).pfx.events = h ∨ ∃ out, h ++ [done out] <+:
        (runOf F x en r).pfx.events ∧ _
      rw [runOf_good (P := P) fine] at pre ⊢
      refine (b.after next pre).imp_right fun ⟨go, shown, listed⟩ => ?_
      cases o : outcomeOf res.2 with
      | none => exact nomatch go.symm.trans (good.2 o)
      | some out =>
        obtain ⟨evs, world, -⟩ := good.1 out o
        have nb := (b.next next go).1
        rw [evs] at shown nb
        refine ⟨out, shown, outcomeOf_eq.1 o, ⟨x.code, .boundary _⟩, ?_, ⟨_, rfl, ?_⟩, _, rfl, nb⟩
        · refine List.mem_map.2 ⟨_, ?_, rfl⟩
          rw [runOf_good (P := P) fine]
          exact listed
        · exact world ▸ ⟨rfl, rfl, rfl⟩
    · rintro r - rfl out pre
      have quiet := b.quiet (step' := step F x.code r en) (deploy' := deploy F x.code r en)
        deploy_shows fun _ _ _ go silent => step_silent go silent
      have b' : At en (step F x.code r en) (deploy F x.code r en) x.world [] n w := by
        unfold At; rw [quiet]; exact b
      rcases b'.after next (List.nil_prefix (l := (reach F x r en r.horizon).run.pfx.events)) with
        none | ⟨go, shown, -⟩
      · exact (not_shown pre none).elim
      cases fine : r.fails n with
      | true =>
        cases prefix_head shown pre (step_fails funded installed resolved fine)
        exact .inr rfl
      | false =>
        have call := call r fine
        cases o : outcomeOf res.2 with
        | none => exact nomatch go.symm.trans (call.2 o)
        | some out' =>
          cases prefix_head shown pre (call.1 out' o).1
          exact .inl (outcomeOf_eq.1 o)
  deploys := by
    rintro code en ⟨_, hk⟩ body - rfl resolved -
    intro e p this _ _ frame res done _
    have made := fun r fine => deploy_create (F := F) (r := r) (e := en) hk resolved fine
    have shows := fun r => fresh_shows (F := F) (e := en) (r := r) code
    -- The first boundary, when the creation completed.
    have first : completed res.2 = true → ∃ out address, MatchesCreation res.2 out address ∧
        Boundary F (.initial code) en [done out address] 0 ⟨code, res.1⟩ := by
      intro ends
      obtain ⟨go, world, out, address, evs, is⟩ := (made (.upto 0) rfl).1 ends
      refine ⟨out, address, is, res.1, rfl, ?_⟩
      have eq := iterate_fresh (e := en) (step := step F code (.upto 0) en)
        (deploy := deploy F code (.upto 0) en)
      rw [extend, go, evs, world] at eq
      exact ⟨congrArg Reached.here eq, congrArg (·.run.pfx.events) eq⟩
    refine ⟨fun ends => ?_, fun r fine shown => ?_, fun r _ out address pre => ?_⟩
    · obtain ⟨out, address, -, b⟩ := first ends
      exact ⟨out, address, b.observed⟩
    · have made := made r fine.2.1
      rcases shows r with ⟨_, none⟩ | ⟨go, pre⟩
      · exact absurd none shown
      cases ends : completed res.2 with
      | false => exact nomatch go.symm.trans (made.2 ends).1
      | true =>
        obtain ⟨-, -, out, address, evs, is⟩ := made.1 ends
        obtain ⟨out', address', is', b⟩ := first ends
        obtain ⟨rfl, rfl⟩ := is.functional is'
        exact ⟨out, address, evs ▸ pre, is, _, ⟨_, rfl, rfl, rfl, rfl⟩, b⟩
    · rcases shows r with ⟨_, none⟩ | ⟨go, pre'⟩
      · exact (not_shown pre none).elim
      cases fine : r.deployFails with
      | true =>
        cases prefix_head pre' pre (deploy_fails hk resolved fine).1
        exact .inl ⟨rfl, rfl⟩
      | false =>
        have made := made r fine
        cases ends : completed res.2 with
        | false => exact nomatch go.symm.trans (made.2 ends).1
        | true =>
          obtain ⟨-, -, _, _, evs, is⟩ := made.1 ends
          cases prefix_head pre' pre evs
          exact .inr is

end Solidity.Correctness.Panic.Session
