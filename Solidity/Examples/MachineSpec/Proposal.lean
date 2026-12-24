import Solidity.MachineSpec.Exact
import Solidity.MachineSpec.Lifetime
import Solidity.Calculus.Closers
import Solidity.Calculus.LifetimeMachine
import Solidity.Tools.Counterexample

/-!
# A proposal that is queued, then executed or cancelled

`queue(t)` and `cancel()` are the admin's; `execute()` is anyone's, once `timeNow` has reached
`readyAt`. `timeNow` is a state variable that the constructor sets and no function writes. The
obligations quantify over the storage a call starts in, so over every value of it.

The machine has a line per function and the fact that `readyAt` is not `0` in `Queued` and
`Executed`. For the fact `queue` must require `t != 0` (`queue_zero_refuted`).

**What the machine does not say.** Its clause for `execute` reads `phase` only. The deadline is
the separate theorem `execute_due`; without the check `execute` still meets its obligation
(`eager_execute`) and returns early (`eager_early`). That only the admin queues and cancels is
`queue_admin` and `cancel_admin`.

`execute_due` follows from `execute_box`; the finality theorems follow from the runs of `model`.
Neither uses the lifetime half of `Solidity.Goals.machineSpecs`, which is open, and no `Proved` is
claimed.
-/

namespace Solidity.Examples.MachineSpec.Proposal

open Solidity.MachineSpec Semantics Solidity.Lifetime
open scoped Scoped

def Proposal : Contract := contract!{
  enum Phase { Idle, Queued, Executed, Cancelled }
  address admin;
  Phase phase;
  uint readyAt;
  uint timeNow;
  constructor(address _admin, uint _timeNow) {
    admin = _admin;
    phase = Phase.Idle;
    timeNow = _timeNow;
  }
  function queue(uint t) public {
    require(phase == Phase.Idle);
    require(msg.sender == admin);
    require(t != 0);
    readyAt = t;
    phase = Phase.Queued;
  }
  function execute() public {
    require(phase == Phase.Queued);
    require(timeNow >= readyAt);
    phase = Phase.Executed;
  }
  function cancel() public {
    require(phase == Phase.Queued);
    require(msg.sender == admin);
    phase = Phase.Cancelled;
  }
}

/-- Each function body is `require`s and assignments, none of them to `timeNow`. -/
example : Proposal.funs.all (fun p => p.2.body.all fun
    | .require _ => true
    | .assign (.name x) _ => x != "timeNow"
    | _ => false) = true := by decide

/-- Its machine. -/
def proposal : Machine where
  var := "phase"
  enum := "Phase"
  external := ["queue", "execute", "cancel"]
  initial := ["Idle"]
  facts := [⟨["Queued", "Executed"], spec!(readyAt != 0)⟩]
  lines := [("queue", ⟨["Idle"], "Queued"⟩), ("execute", ⟨["Queued"], "Executed"⟩),
    ("cancel", ⟨["Queued"], "Cancelled"⟩)]

/-! ## Accepted, and the clauses -/

/-- The front end accepts the machine. -/
theorem proposal_accepted : proposal.Accepted Proposal := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := proposal.annotate Proposal

private abbrev E (S : Name) : SpecExpr := .field (.name "Phase") S

/-- `\old(phase) \in(S) && phase == T`. -/
private abbrev step (S T : Name) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "phase")) [E S]) (.binop .eqB (.name "phase") (E T))

/-- The contract has no clause of its own. -/
example : (Proposal.inv.length, (Proposal.funs.map (·.2) ++ Proposal.ctor.toList).map fun d =>
    (d.spec.requires.length, d.spec.ensures.length)) = (0, List.replicate 4 (0, 0)) := rfl

/-- The fact, as the one invariant. -/
example : Specified.inv =
    [.imp (.member .uint (.name "phase") [E "Queued", E "Executed"]) spec!(readyAt != 0)] := rfl

/-- Each function ensures its transition. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    [("queue", [step "Idle" "Queued"]), ("execute", [step "Queued" "Executed"]),
      ("cancel", [step "Queued" "Cancelled"])] := rfl

/-- The constructor ends in `Idle`. -/
example : Specified.ctor.map (·.spec.ensures) =
    some [.member .uint (.name "phase") [E "Idle"]] := rfl

/-! ## The obligations -/

/-- Deployment ends in `Idle`, where the fact asks nothing. -/
theorem spec_constructor : ⊨ᶠ spec[Specified]{constructor} := by sol_prove

/-- `queue(t)`: `Idle -> Queued`, with `readyAt != 0` from `t != 0`. -/
theorem spec_queue : ⊨ᶠ spec[Specified]{queue} := by sol_prove

/-- `execute()`: `Queued -> Executed`; the fact is kept. -/
theorem spec_execute : ⊨ᶠ spec[Specified]{execute} := by sol_spec

/-- `cancel()`: `Queued -> Cancelled`. -/
theorem spec_cancel : ⊨ᶠ spec[Specified]{cancel} := by sol_prove

/-- `Proposal` with the body of `f` changed. -/
private def edit (f : Name) (g : List RawStmt → List RawStmt) : Contract :=
  { Proposal with funs := Proposal.funs.map fun (h, d) =>
      (h, if h == f then { d with body := g d.body } else d) }

/-- `queue` without `require(t != 0)`. -/
def Unchecked : Contract := proposal.annotate (edit "queue" (·.eraseIdx 2))

/-- **`queue` must require `t != 0`**: without it the fact fails. -/
theorem queue_zero_refuted : ¬ (⊨ᶠ spec[Unchecked]{queue}) := by sol_refute

/-! ## The caller and the deadline -/

/-- Called by anyone but the admin, `queue(t)` does not return. -/
theorem queue_admin : ⊨ᶠ dl[Specified]{ msg.sender != admin → [ queue(t); ] false } := by sol_prove

/-- Nor does `cancel()`. -/
theorem cancel_admin : ⊨ᶠ dl[Specified]{ msg.sender != admin → [ cancel(); ] false } := by sol_prove

/-- `execute()` returns only where `readyAt <= timeNow`, before the call and after it. -/
theorem execute_box : ⊨ᶠ Fml.imp .tt (.upd .box snapOld (.modal .box
    (sol[Specified]{ execute(); }.wk (.drop (.drop .refl))).2.2 .nil
      cdlIn[Specified | old, oldNet]{
        find(old, readyAt) <= find(old, timeNow) ∧ readyAt <= timeNow })) := by
  sol_symex
  sol_close

/-- `execute` without `require(timeNow >= readyAt)`. -/
def Eager : Contract := proposal.annotate (edit "execute" (·.eraseIdx 1))

/-- The machine accepts it. -/
example : proposal.Accepted (edit "execute" (·.eraseIdx 1)) := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- **The machine does not state the deadline**: `Eager`'s `execute` meets its obligation, … -/
theorem eager_execute : ⊨ᶠ spec[Eager]{execute} := by sol_spec

/-- … and its `execute()` returns early. -/
theorem eager_early : ¬ (⊨ᶠ dl[Eager]{ [ execute(); ] readyAt <= timeNow }) := by sol_refute

/-- The clauses are the same, the bodies apart. -/
example : Eager.inv = Specified.inv ∧
    Eager.funs.map (fun p => (p.1, p.2.spec)) = Specified.funs.map fun p => (p.1, p.2.spec) :=
  ⟨rfl, rfl⟩

/-! ## The deployed contract -/

/-- The external calls. -/
inductive Action where
  | queue (t : PrimTy.uint.Denote) | execute | cancel

/-- The word arguments of a call, the last one first. -/
private def fill : List PrimTy.uint.Denote → {ps : Ctx} → Args Specified [] ps → Args Specified [] ps
  | w :: ws, _, .snoc as .uint x _ => .snoc (fill ws as) .uint x (.simple (.lit w.1 w.2))
  | _, _, as => as

private def withArgs (ws : List PrimTy.uint.Denote) :
    {Γ : Ctx} → Prog Specified [] Γ → Prog Specified [] Γ
  | _, .cons (.call f as ret body) P => .cons (.call f (fill ws as) ret body) P
  | _, P => P

/-- Every external function of `Proposal`, with every argument, caller and deployment. -/
def model : System Specified (PrimTy.uint.Denote × PrimTy.uint.Denote) Action where
  deploy := fun (admin, now) => withArgs [now, admin] sol[Specified]{ constructor(0, 0); }
  call
    | .queue t => withArgs [t] sol[Specified]{ queue(0); }
    | .execute => sol[Specified]{ execute(); }
    | .cancel => sol[Specified]{ cancel(); }

/-- The arguments are where a written call has them. -/
example : model.call (.queue ⟨7, rfl⟩) = sol[Specified]{ queue(7); } ∧
    model.deploy (⟨1, rfl⟩, ⟨5, rfl⟩) = sol[Specified]{ constructor(1, 5); } := ⟨rfl, rfl⟩

def phase : Storage Specified → Int
  | .cons _ (.cons (.prim n) _) => n.1

def readyAt : Storage Specified → Int
  | .cons _ (.cons _ (.cons (.prim n) _)) => n.1

def timeNow : Storage Specified → Int
  | .cons _ (.cons _ (.cons _ (.cons (.prim n) _))) => n.1

private theorem kept (s : Storage Specified) : Storage.resetTransient s = s :=
  Storage.resetTransient_none _ rfl

/-- **`execute()` commits only at or after `readyAt`.** -/
theorem execute_due : model.Relates .execute (fun _ => True) fun s t =>
    readyAt s.storage ≤ timeNow s.storage ∧ readyAt t.storage ≤ timeNow t.storage := by
  refine System.relates_of_entry_box (.of_wk rfl fun _ => rfl) execute_box
    (fun _ _ _ _ _ => trivial) ?_
  intro s tx σ ⟨τ, _⟩ _ _ _ post
  rw [kept] at post
  obtain ⟨st, _, _, _, _⟩ := s
  obtain ⟨st', _, _, _, _, _, _⟩ := τ
  match st, st', post with
  | .cons _ (.cons _ (.cons (.prim _) (.cons (.prim _) .nil))),
    .cons _ (.cons _ (.cons (.prim _) (.cons (.prim _) .nil))), ⟨h, h'⟩ =>
    exact ⟨of_decide_eq_true (Option.some.inj h), of_decide_eq_true (Option.some.inj h')⟩

/-! ## `Executed` and `Cancelled` are final -/

/-- The final states of the machine. -/
theorem final_states :
    (proposal.states Proposal).filter proposal.final = ["Executed", "Cancelled"] := by decide

/-- `Machine.At`, read off the storage. -/
theorem at_iff {s : World Specified} {S : Name} {n : Int}
    (h : (S, n) ∈ [("Idle", 0), ("Queued", 1), ("Executed", 2), ("Cancelled", 3)]) :
    proposal.At s S ↔ phase s.storage = n := by
  have key : ∀ {φ : Fml Specified []}, stateFml Specified (.binop .eqB (.name "phase") (E S)) = .ok φ →
      (holds s.observe φ ↔ phase s.storage = n) → (proposal.At s S ↔ phase s.storage = n) :=
    fun hφ iff => ⟨fun ⟨_, h, hs⟩ => iff.1 (Except.ok.inj (hφ.symm.trans h) ▸ hs),
      fun h => ⟨_, hφ, iff.2 h⟩⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  obtain ⟨st, _, _, _, _⟩ := s
  match st with
  | .cons (.prim _) (.cons (.prim m) (.cons (.prim _) (.cons (.prim _) .nil))) =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · refine key (by simp only [stateFml, SpecExpr.fml, SpecExpr.termPair, SpecExpr.term,
        SpecExpr.read, SpecExpr.path, SpecExpr.memPath]; rfl) ?_
      exact ⟨fun h => congrArg Subtype.val (Option.some.inj h),
        fun h => congrArg some (Subtype.ext h)⟩

/-- In a final state every call fails. -/
private theorem stuck {s t : World Specified} {a : Action} {tx : TTx}
    (h : phase s.storage = 2 ∨ phase s.storage = 3) : model.run s a tx ≠ .ok t := by
  intro run
  obtain ⟨σ, o, enter, ran, -⟩ := System.run_ok run
  obtain ⟨b, -, rfl⟩ := World.enter_ok enter
  obtain ⟨st, _, _, _, _⟩ := s
  match st with
  | .cons (.prim _) (.cons (.prim ⟨n, _⟩) (.cons (.prim _) (.cons (.prim _) .nil))) =>
    rcases (h : n = 2 ∨ n = 3) with rfl | rfl <;> cases a <;> cases ran

private theorem frozen {s t : World Specified} {as : List (Event Action)}
    (path : Trace model s as t) (h : phase s.storage = 2 ∨ phase s.storage = 3) :
    t.storage = s.storage :=
  match path with
  | .nil _ => rfl
  | .cons (.commit _ _ run) _ => (stuck h run).elim
  | .cons (.rollback _ _ _ _) rest => (frozen rest h).trans rfl
  | .cons (.wait _) rest => (frozen rest h).trans rfl

/-- **A final state of the machine is never left**: from any world in it, whoever calls and
however long one waits, the storage stays as it is. -/
theorem final_stays {S : Name} (hS : S ∈ proposal.states Proposal) (final : proposal.final S = true)
    {s t : World Specified} {as : List (Event Action)} (path : Trace model s as t)
    (here : proposal.At s S) : proposal.At t S ∧ t.storage = s.storage := by
  have hS : S ∈ ["Executed", "Cancelled"] := final_states ▸ List.mem_filter.2 ⟨hS, final⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · have h := (at_iff (n := 2) (by decide)).1 here
    have e := frozen path (.inl h)
    exact ⟨(at_iff (n := 2) (by decide)).2 (e ▸ h), e⟩
  · have h := (at_iff (n := 3) (by decide)).1 here
    have e := frozen path (.inr h)
    exact ⟨(at_iff (n := 3) (by decide)).2 (e ▸ h), e⟩

/-- **No run executes a cancelled proposal**: after any trace from a cancelled world the
proposal is not executed, and `execute()` does not commit. -/
theorem cancelled_never_executed {s t : World Specified} {as : List (Event Action)}
    (path : Trace model s as t) (here : proposal.At s "Cancelled") :
    ¬ proposal.At t "Executed" ∧ ∀ tx u, model.run t .execute tx ≠ .ok u := by
  have h := (at_iff (n := 3) (by decide)).1 (final_stays (by decide) (by decide) path here).1
  refine ⟨fun h' => ?_, fun _ _ => stuck (.inr h)⟩
  have h' := (at_iff (n := 2) (by decide)).1 h'
  omega

/-! ### Both are reached -/

private def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }

/-- Admin `1`, `timeNow` `5`. -/
private def world (phase readyAt : PrimTy.uint.Denote) : World Specified :=
  ⟨.cons (.prim ⟨1, rfl⟩) (.cons (.prim phase) (.cons (.prim readyAt) (.cons (.prim ⟨5, rfl⟩) .nil))),
    [(⟨1, rfl⟩, 0)], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

private theorem deployed : model.Init (world ⟨0, rfl⟩ ⟨0, rfl⟩) :=
  ⟨(⟨1, rfl⟩, ⟨5, rfl⟩), tx, { (world ⟨0, rfl⟩ ⟨0, rfl⟩).observe with tx := tx }, trivial, rfl, rfl⟩

private theorem queued : Lifetime.Reachable model (world ⟨1, rfl⟩ ⟨5, rfl⟩) :=
  .step (.init deployed) (.commit (a := .queue ⟨5, rfl⟩) (tx := tx)
    ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl)

/-- `queue(5); execute();` with `timeNow` `5`. -/
theorem executed_reachable : ∃ t, Lifetime.Reachable model t ∧ proposal.At t "Executed" :=
  ⟨world ⟨2, rfl⟩ ⟨5, rfl⟩, .step queued (.commit (a := .execute) (tx := tx)
    ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl), (at_iff (n := 2) (by decide)).2 rfl⟩

/-- `queue(5); cancel();`. -/
theorem cancelled_reachable : ∃ t, Lifetime.Reachable model t ∧ proposal.At t "Cancelled" :=
  ⟨world ⟨3, rfl⟩ ⟨5, rfl⟩, .step queued (.commit (a := .cancel) (tx := tx)
    ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl), (at_iff (n := 3) (by decide)).2 rfl⟩

/-- One unit early `execute()` reverts, and so does `cancel()` by another caller. -/
example : model.run (world ⟨1, rfl⟩ ⟨6, rfl⟩) .execute tx = .error .revert ∧
    model.run (world ⟨1, rfl⟩ ⟨5, rfl⟩) .cancel { tx with msgSender := ⟨2, rfl⟩ } = .error .revert :=
  ⟨rfl, rfl⟩

/-! ## Control: a `cancel` that also accepts `Executed` -/

private def isPhase (S : Name) : RawExpr := .binop .eqB (.name "phase") (.field (.name "Phase") S)

/-- `cancel` with `require(phase == Phase.Queued || phase == Phase.Executed)`. -/
def Loose : Contract := edit "cancel" (·.set 0 (.require (.binop .or (isPhase "Queued") (isPhase "Executed"))))

def LooseSpecified : Contract := proposal.annotate Loose

/-- The front end does not see it; the obligation does. -/
theorem loose_accepted : proposal.Accepted Loose := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- An executed proposal, `readyAt = timeNow = 1`, and its admin `1` calling. -/
def executed : Tools.Cand LooseSpecified where
  st := .cons (.prim ⟨1, rfl⟩) (.cons (.prim ⟨2, rfl⟩) (.cons (.prim ⟨1, rfl⟩) (.cons (.prim ⟨1, rfl⟩) .nil)))
  args := []
  tx := { msgSender := ⟨1, rfl⟩ }

/-- `cancel`'s obligation fails from `executed`. -/
theorem loose_cancel_refuted : ¬ (⊨ᶠ spec[LooseSpecified]{cancel}) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] executed.tstate (by decide +kernel)

/-- The machine that says so: `Queued, Executed -> Cancelled`. -/
def loosened : Machine := { proposal with lines := proposal.lines.map fun (f, l) =>
  (f, if f == "cancel" then { l with sources := ["Queued", "Executed"] } else l) }

example : loosened.Accepted Loose := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

def Loosened : Contract := loosened.annotate Loose

/-- With that line the obligation holds: the source `Executed` is all that was missing, … -/
theorem loosened_cancel : ⊨ᶠ spec[Loosened]{cancel} := by sol_spec

/-- … and `Executed` is no longer final. -/
example : (loosened.states Loose).filter loosened.final = ["Cancelled"] := by decide

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.Proposal.proposal_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proposal_accepted
/-- info: 'Solidity.Examples.MachineSpec.Proposal.spec_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_constructor
/-- info: 'Solidity.Examples.MachineSpec.Proposal.spec_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_queue
/-- info: 'Solidity.Examples.MachineSpec.Proposal.spec_execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_execute
/-- info: 'Solidity.Examples.MachineSpec.Proposal.spec_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_cancel
/-- info: 'Solidity.Examples.MachineSpec.Proposal.queue_zero_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queue_zero_refuted
/-- info: 'Solidity.Examples.MachineSpec.Proposal.queue_admin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queue_admin
/-- info: 'Solidity.Examples.MachineSpec.Proposal.cancel_admin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_admin
/-- info: 'Solidity.Examples.MachineSpec.Proposal.execute_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms execute_box
/-- info: 'Solidity.Examples.MachineSpec.Proposal.eager_execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eager_execute
/-- info: 'Solidity.Examples.MachineSpec.Proposal.eager_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eager_early
/-- info: 'Solidity.Examples.MachineSpec.Proposal.execute_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms execute_due
/-- info: 'Solidity.Examples.MachineSpec.Proposal.final_states' depends on axioms: [propext] -/
#guard_msgs in #print axioms final_states
/-- info: 'Solidity.Examples.MachineSpec.Proposal.at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_iff
/-- info: 'Solidity.Examples.MachineSpec.Proposal.final_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final_stays
/-- info: 'Solidity.Examples.MachineSpec.Proposal.cancelled_never_executed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms cancelled_never_executed
/-- info: 'Solidity.Examples.MachineSpec.Proposal.executed_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms executed_reachable
/-- info: 'Solidity.Examples.MachineSpec.Proposal.cancelled_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancelled_reachable
/-- info: 'Solidity.Examples.MachineSpec.Proposal.loose_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loose_accepted
/-- info: 'Solidity.Examples.MachineSpec.Proposal.loose_cancel_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loose_cancel_refuted
/-- info: 'Solidity.Examples.MachineSpec.Proposal.loosened_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loosened_cancel

end Solidity.Examples.MachineSpec.Proposal
