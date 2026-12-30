import Solidity.Correctness.Panic.Session.Frames
import Solidity.Correctness.IntrinsicSession.Laws.Boundary

/-!
# The unchanged laws of the panic-carrying session

`SharedLaws` has the 18 fields of `Goals.IntrinsicSession.Laws` whose statements name neither a
frame nor its preimages, word for word. `shared_laws` proves them for `spec P F` and `view P F`
at every `P`; none needed another premise. No session shows a call, so `precompiles` and
`answered` hold with no call to speak of.
-/

namespace Solidity.Correctness.Panic.Session

open Solidity.Roadmap
open Solidity.Semantics.IntrinsicSession (Bound Bound.upto Start credit_credited outcomes_eq
  lastOutcome)
open Solidity.Goals.IntrinsicSession (Code TypedWorld View Good Observed Funded Credited Moved IsTx
  outcomes)
open Solidity.ContractWorld (World)
open Solidity.Lowering.V08.EnvironmentProjection (liftWord liftAddress)

/-- **The laws of a session that name neither a frame nor its preimages**, as
`Goals.IntrinsicSession.Laws` states them. -/
structure SharedLaws (F : Fixed) (I : IntrinsicSpec) (V : View I) : Prop where
  fixed : I.fixed = F
  precompiles : I.lang.PrecompilesFixed
  this : I.lang.ThisFromDeployment F I.session
  directed : ∀ r r', Good I r → Good I r' →
    ∃ r'', Good I r'' ∧ I.lang.resLE.le r r'' ∧ I.lang.resLE.le r' r''
  worlds_consistent : ∀ p e r r', I.lang.resLE.le r r' → I.worlds p e r <+: I.worlds p e r'
  final_last : ∀ p e r o, (I.lang.sem p e r).final = some o →
    outcomes (I.lang.sem p e r).events = [] ∨
      (outcomes (I.lang.sem p e r).events).getLast? = some o
  answered : ∀ p en r h callee value input static x, I.lang.Allowed en → Good I r →
    h ++ [Event.call callee value input static, x] <+: (I.lang.sem p en r).events →
    Moved ((I.session en).callee (h ++ [Event.call callee value input static])) x
  typed_resume : ∀ t, V.typed (V.resume t) = t
  initial_code : ∀ c, (V.typed (V.initial c)).code = c
  worlds_code : ∀ x e r, ∀ ω ∈ I.worlds (I.ofWorld x) e r,
    (V.typed ω).code = (V.typed x).code
  starts : ∀ (t : TypedWorld) (en : I.lang.Env), I.lang.Allowed en →
    V.Boundary (V.resume t) en [] 0 t
  boundary_observed : ∀ x en h n t, V.Boundary x en h n t → Observed I (I.ofWorld x) en h
  boundary_code : ∀ x en h n t, V.Boundary x en h n t → t.code = (V.typed x).code
  listed_boundary : ∀ x en r, Good I r → ∀ ω ∈ I.worlds (I.ofWorld x) en r,
    ∃ h n, V.Boundary x en h n (V.typed ω) ∧ h <+: (I.lang.sem (I.ofWorld x) en r).events
  idle : ∀ x en h n t, I.lang.Allowed en → V.Boundary x en h n t →
    (I.session en).requests h n = none →
    (∀ r, Good I r → h <+: (I.lang.sem (I.ofWorld x) en r).events →
      (I.lang.sem (I.ofWorld x) en r).events = h) ∧
    (outcomes h ≠ [] → ∃ r, Good I r ∧ (I.lang.sem (I.ofWorld x) en r).events = h ∧
      (I.lang.sem (I.ofWorld x) en r).final ≠ none)
  dropped : ∀ x en h n t (q : Request), I.lang.Allowed en → V.Boundary x en h n t →
    (I.session en).requests h n = some (.request q) → ¬ Funded F (I.session en) h q →
    V.Boundary x en h (n + 1) t
  credited : ∀ x en h n (code : Code) (cw : ContractWorld.World code.catalog)
      (target : Address) (value : Roadmap.Word),
    I.lang.Allowed en → V.Boundary x en h n ⟨code, cw⟩ →
    (I.session en).requests h n = some (.credit target value) →
    let p := I.ofWorld x
    let done := Event.credit target value
    Observed I p en (h ++ [done]) ∧
    (∀ r, Good I r → h <+: (I.lang.sem p en r).events →
      (I.lang.sem p en r).events = h ∨ h ++ [done] <+: (I.lang.sem p en r).events) ∧
    ∀ sum, PrimTy.ofInt? .uint ((cw.funds (liftAddress target)).1 + (liftWord value).1) =
        some sum →
      ∃ cw' : ContractWorld.World code.catalog, Credited cw (liftAddress target) sum cw' ∧
        V.Boundary x en (h ++ [done]) (n + 1) ⟨code, cw'⟩
  resumes : ∀ x en h n t (q : Request), I.lang.Allowed en → V.Boundary x en h n t →
    (I.session en).requests h n = some (.request q) → Funded F (I.session en) h q →
    let p := I.ofWorld x
    ∀ r, Good I r → ∀ (seg : List Event) (ev : Event), IsTx ev →
      (∀ y ∈ seg, ¬ IsTx y) → h ++ seg ++ [ev] <+: (I.lang.sem p en r).events →
      (∃ out, ev = Event.tx q.sender q.target q.value q.timestamp q.input out) ∧
      ∃ ω ∈ I.worlds p en r, V.Boundary x en (h ++ seg ++ [ev]) (n + 1) (V.typed ω)

/-! ## What a session shows -/

/-- A deployment at no address or at `this`, a transaction or a credit. -/
def Plain (this : Address) : Event → Prop
  | .deploy _ _ _ _ address => ∀ a, address = some a → a = this
  | .tx .. | .credit .. => True
  | _ => False

/-- Every event of a session is plain, at every bound. -/
theorem runOf_plain (F : Fixed) (x : Start) (e : SessionEnv) (r : Bound) :
    ∀ ev ∈ (runOf F x e r).pfx.events, Plain (F.createAddress e.deployer e.deployNonce) ev := by
  refine iterate_events ?_ (fun h n w a => ?_) _
  · simp only [deploy, Semantics.IntrinsicSession.deploy]
    repeat' split
    all_goals simp [Plain]
  · cases a <;> simp only [step, Semantics.IntrinsicSession.step,
      Semantics.IntrinsicSession.request, Semantics.IntrinsicSession.credit]
    · repeat' split
      all_goals simp [Plain]
    · simp [Plain]

/-! ## The laws -/

/-- **The panic-carrying session satisfies the unchanged laws**, whatever its preimages are. -/
theorem shared_laws (P : Preimages) (F : Fixed) : SharedLaws F (spec P F) (view P F) where
  fixed := rfl
  precompiles := fun x e r _ _ _ _ mem => (runOf_plain F x e r _ mem).elim
  this := fun x e r _ _ _ _ _ mem => runOf_plain F x e r _ mem _ rfl
  directed := fun _ _ => Semantics.IntrinsicSession.directed
  worlds_consistent := fun _ _ _ _ le => (runOf_mono le).2.1.map _
  final_last := fun x e r o final => by
    change (runOf F x e r).pfx.final = some o at final
    refine .inr (Eq.trans ?_ final)
    rw [outcomes_eq]
    exact ((iterate_final r.horizon).1.resolve_left
      fun none => nomatch none.symm.trans final).symm
  answered := fun x e r _ _ _ _ _ _ _ _ pre =>
    (runOf_plain F x e r _ (pre.subset (List.mem_append_right _ List.mem_cons_self))).elim
  typed_resume := Start.typed_resume
  initial_code := fun _ => rfl
  worlds_code := by
    rintro x e r ω mem
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 mem
    exact x.typed_code.symm
  starts := fun t _ _ => ⟨t.world, rfl, rfl, rfl⟩
  boundary_observed := fun _ _ _ _ _ b => Boundary.observed b
  boundary_code := by
    rintro x en h n t ⟨w, rfl, -⟩
    exact x.typed_code.symm
  listed_boundary := by
    rintro x en r good ω mem
    obtain ⟨w, listed, rfl⟩ := List.mem_map.1 mem
    change ∃ h n, _ ∧ h <+: (runOf F x en r).pfx.events
    rw [runOf_good (P := P) good] at listed ⊢
    obtain ⟨n, le, here⟩ := iterate_listed _ w listed
    exact ⟨_, n, ⟨w, rfl, here, rfl⟩, (iterate_mono le).1.1⟩
  idle := by
    rintro x en h n t - ⟨w, rfl, b⟩ idle
    refine ⟨fun r good pre => ?_, fun has => ⟨.upto (n + 1), ⟨trivial, rfl, fun _ => rfl⟩, ?_⟩⟩
    · change h <+: (runOf F x en r).pfx.events at pre
      change (runOf F x en r).pfx.events = h
      rw [runOf_good (P := P) good] at pre ⊢
      by_cases lt : n < r.horizon
      · exact congrArg (·.run.pfx.events) (b.idle idle lt)
      · have short := b.below (Nat.le_of_not_lt lt)
        exact short.eq_of_length (Nat.le_antisymm short.length_le pre.length_le)
    · have eq := b.idle idle (Nat.lt_succ_self n)
      refine ⟨congrArg (·.run.pfx.events) eq, fun final => has ?_⟩
      have none : lastOutcome h = none := (congrArg (·.run.pfx.final) eq).symm.trans final
      rw [outcomes_eq]
      exact List.getLast?_eq_none_iff.1 none
  dropped := by
    rintro x en h n t q - ⟨w, rfl, b⟩ next unfunded
    have eq := step_dropped (F := F) (code := x.code) (r := .upto 0) (e := en) (n := n) (w := w)
      unfunded
    have nb := (b.next next (by rw [eq])).1
    rw [eq, List.append_nil] at nb
    exact ⟨w, rfl, nb⟩
  credited := by
    rintro x en h n code cw target value - ⟨w, eq, b⟩ next
    cases eq
    have nb := (b.next next rfl).1
    refine ⟨Boundary.observed ⟨_, rfl, nb⟩, fun r good pre => ?_, fun sum word =>
      ⟨_, credit_credited w target value word, _, rfl, nb⟩⟩
    change h <+: (runOf F x en r).pfx.events at pre
    change (runOf F x en r).pfx.events = h ∨ _ <+: (runOf F x en r).pfx.events
    rw [runOf_good (P := P) good] at pre ⊢
    exact (b.after next pre).imp_right fun shown => shown.2.1
  resumes := by
    rintro x en h n t q - ⟨w, rfl, b⟩ next funded p r good seg ev - quiet pre
    change _ <+: (runOf F x en r).pfx.events at pre
    have world : ∀ w ∈ (runOf F x en r).worlds, (⟨x.code, .boundary w⟩ : Start) ∈
        (spec P F).worlds p en r := fun _ mem => List.mem_map.2 ⟨_, mem, rfl⟩
    rw [runOf_good (P := P) good] at pre world
    rcases b.after next (((List.prefix_append _ _).trans (List.prefix_append _ _)).trans pre) with
      none | ⟨go, shown, listed⟩
    · have := pre.length_le
      simp only [reach, none, List.length_append, List.length_singleton] at this
      omega
    obtain ⟨out, evs⟩ := ((step_request (r := .upto 0) (e := en) (n := n) (w := w) funded).resolve_left
      fun stop => nomatch go.symm.trans stop.1).2
    have nb := (b.next next go).1
    rw [evs] at shown nb
    -- Both the transaction and `seg ++ [ev]` follow `h`, so `ev` is the transaction.
    rw [List.append_assoc] at pre ⊢
    obtain ⟨u, hu⟩ := shown
    obtain ⟨v, hv⟩ := pre
    have same := hu.trans hv.symm
    rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at same
    cases seg with
    | nil =>
      cases (List.cons.inj same).1
      exact ⟨⟨out, rfl⟩, _, world _ listed, _, rfl, nb⟩
    | cons y seg =>
      cases (List.cons.inj same).1
      exact absurd trivial (quiet _ List.mem_cons_self)

end Solidity.Correctness.Panic.Session
