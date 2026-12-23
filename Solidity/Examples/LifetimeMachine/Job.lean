import Solidity.Calculus.LifetimeMachine
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# A job that is opened, run and done: a contract as a three-state machine

`phase` is `0`, `1` or `2`. Each function has a hand-written postcondition over
the entry snapshots; from them follow the machine's moves, that `phase` spells
the abstract state in every reachable world, and that `done` is final.
-/

namespace Solidity.Examples.LifetimeMachine.Job

open Solidity.Lifetime
open scoped Scoped

def Job : Contract := contract!{
  uint phase;
  constructor() { phase = 0; }
  function start() public payable { require(phase == 0); phase = 1; }
  ensures \old(phase) == 1 && phase == 2;
  function finish() public { require(phase == 1); phase = 2; }
}

local instance : InContract := ⟨Job⟩

inductive Action where | start | finish

/-- Every external function of `Job`, with its `payable` flag. -/
def model : System Job Unit Action where
  deploy := fun _ => sol[Job]{ constructor(); }
  call
    | .start => sol[Job]{ start(); }
    | .finish => sol[Job]{ finish(); }
  payable := fun a => match a with | .start => true | .finish => false

inductive Phase where | opened | running | done

/-- The value `phase` holds in each state. -/
def Phase.code : Phase → Int
  | .opened => 0 | .running => 1 | .done => 2

/-- The moves each function declares. -/
inductive Allowed : Action → Phase → Phase → Prop where
  | start : Allowed .start .opened .running
  | finish : Allowed .finish .running .done

/-- The value of `phase`. -/
def phase : Storage Job → Int
  | .cons (.prim n) .nil => n.1

def abs (w : World Job) : Phase :=
  if phase w.storage = 0 then .opened else if phase w.storage = 1 then .running else .done

/-- The variable spells the abstract state: no fourth value occurs. -/
def Fact (x : Phase) (w : World Job) : Prop := phase w.storage = x.code

private theorem abs_of {w : World Job} : (x : Phase) → Fact x w → abs w = x
  | .opened, h => if_pos h
  | .running, h => by unfold Fact at h; unfold abs; rw [h]; rfl
  | .done, h => by unfold Fact at h; unfold abs; rw [h]; rfl

/-! ## The obligations, one box per function -/

/-- `start();` goes from `0` to `1`; `oldNet` already has the payment. -/
theorem start_box : ⊨ᶠ Fml.imp .tt (.upd .box snapOld (.modal .box
    ((model.call .start).wk (.drop (.drop .refl))).2.2 .nil cdlIn![old, oldNet]{
      find(old, phase) = 0 ∧ phase = 1 ∧ net(msg.sender) = net(oldNet, msg.sender) })) := by
  sol_symex
  sol_close

/-- `finish();` goes from `1` to `2`, from its `ensures` clause: the premises
`msg.value = 0` and the range of `phase` are the transaction's and the state's. -/
theorem finish_box : ⊢ spec!{ finish } := by sol_prove

/-! ## The machine -/

private theorem kept (s : World Job) : Storage.resetTransient s.storage = s.storage :=
  Storage.resetTransient_none _ rfl

private theorem moved {a : Action} {x y : Phase} {s t : World Job} (h : Allowed a x y)
    (hs : Fact x s) (ht : Fact y t) : Allowed a (abs s) (abs t) ∧ Fact (abs t) t := by
  rw [abs_of x hs, abs_of y ht]
  exact ⟨h, ht⟩

/-- What an equation of two evaluated numbers says of them. -/
private theorem num {n m : PrimTy.uint.Denote} (h : some n = some m) : n.1 = m.1 :=
  congrArg Subtype.val (Option.some.inj h)

private theorem phase_range : ⊨ᶠ dl!{ 0 <= find(storage, phase) ∧ find(storage, phase) <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 } := by sol_prove

/-- **Each function moves the machine as declared, and keeps the fact.** -/
theorem relates (a : Action) : model.Relates a (fun w => Fact (abs w) w)
    fun s t => Allowed a (abs s) (abs t) ∧ Fact (abs t) t := by
  cases a
  · refine System.relates_of_entry_box (.of_wk rfl fun _ => rfl) start_box
      (fun _ _ _ _ _ => trivial) ?_
    intro s tx σ τ _ _ post
    rw [kept] at post
    obtain ⟨st, _, _, _, _⟩ := s
    obtain ⟨st', _, _, _, _, _, _⟩ := τ
    match st, st', post with
    | .cons (.prim n) .nil, .cons (.prim m) .nil, ⟨h, h', _⟩ =>
      exact moved .start (num h) (num h')
  · -- `spec!{ finish }` declares `old` alone, and books nothing
    refine System.relates_of_snapshot_box (Γ := [.old]) (h := .drop .refl)
      ?_ finish_box.fmlValid (fun _ _ σ => σ) (fun _ _ σ => (σ.storage, ())) ?_ ?_ ?_
    · exact .of_wk rfl fun _ => rfl
    · intro s tx σ _ _
      exact ⟨_, Upd.lands_decl (Upd.lands_nil σ) _ rfl⟩
    · intro s tx σ en _
      obtain ⟨b, -, rfl⟩ := World.enter_ok en.entered
      exact ⟨phase_range _, congrArg some (Subtype.ext (en.unpaid rfl))⟩
    · intro s tx σ o en _ post
      obtain ⟨b, -, rfl⟩ := World.enter_ok en.entered
      obtain ⟨⟨st', _, _, _, _, _, _⟩, _⟩ := o
      change
        holds (State.withEnv (C := Job) (Δ := [.old]) _ (Storage.resetTransient s.storage, ())) _ at post
      rw [kept] at post
      obtain ⟨st, _, _, _, _⟩ := s
      match st, st', post with
      | .cons (.prim n) .nil, .cons (.prim m) .nil, ⟨h, h'⟩ =>
        exact moved .finish (num h) (num h')

theorem moves : model.Moves abs Fact Allowed :=
  fun a s tx t ok ad here run => (relates a s tx t ok ad here run).1

theorem keeps : model.Keeps abs Fact :=
  fun a s tx t ok ad here run => (relates a s tx t ok ad here run).2

private theorem blind : TimeBlind abs := fun _ _ => rfl

private theorem constructor_box : ⊨ᶠ Fml.modal .box (model.deploy ()) .nil dl!{ phase = 0 } := by
  sol_prove

private theorem deployed (d : Unit) (tx : TTx) (σ : State Job []) (_ : model.allowDeploy d tx)
    (run : Job.deployT (model.deploy d) tx = .ok σ) :
    abs (World.ofState σ) = .opened ∧ Fact .opened (World.ofState σ) := by
  have post := post_of_deploy_box (constructor_box _) run
  obtain ⟨st, _, _, _, _, _, _⟩ := σ
  match st, post with
  | .cons (.prim n) .nil, h =>
    have hf : n.1 = 0 := num h
    exact ⟨abs_of .opened hf, hf⟩

/-- In every reachable world `phase` spells the abstract state. -/
theorem always : AG model fun w => Fact (abs w) w :=
  AG.facts .opened deployed keeps blind fun _ _ _ _ h => h

theorem invariant : Invariant model fun w => Fact (abs w) w :=
  .ofFacts (fun d tx σ ad run => let ⟨h, hf⟩ := deployed d tx σ ad run; h.symm ▸ hf) keeps blind
    fun _ _ _ _ h => h

/-- **`done` is final**: no calls and no waiting leave it. -/
theorem done_final {s t : World Job} {as : List (Event Action)}
    (reached : Lifetime.Reachable model s) (path : Trace model s as t) (h : abs s = .done) :
    abs t = .done :=
  path.absorbing (x := .done) invariant moves blind (fun _ _ move => nomatch move) (always s reached) h

/-! ## Runs: the theorems are about something -/

private def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }

private def world (n : PrimTy.uint.Denote) (net : Ledger) (balance : PrimTy.uint.Denote) : World Job :=
  ⟨.cons (.prim n) .nil, net, balance, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

private theorem opened_reachable : Lifetime.Reachable model (world ⟨0, rfl⟩ [(⟨1, rfl⟩, 0)] ⟨0, rfl⟩) :=
  .init ⟨(), tx, { (world ⟨0, rfl⟩ [(⟨1, rfl⟩, 0)] ⟨0, rfl⟩).observe with tx := tx }, trivial, rfl, rfl⟩

/-- `start{value: 7}(); finish();` from deployment reaches `done`, with the payment. -/
theorem to_done : ∃ t, Lifetime.Reachable model t ∧ abs t = .done ∧ t.balance.1 = 7 :=
  ⟨world ⟨2, rfl⟩ [(⟨1, rfl⟩, 7)] ⟨7, rfl⟩,
    .step (.step opened_reachable
      (.commit (a := .start) (tx := { tx with msgValue := ⟨7, rfl⟩ })
        (t := world ⟨1, rfl⟩ [(⟨1, rfl⟩, 7)] ⟨7, rfl⟩) ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl))
      (.commit (a := .finish) (tx := tx) ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl), rfl, rfl⟩

/-- info: 'Solidity.Examples.LifetimeMachine.Job.always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms always
/-- info: 'Solidity.Examples.LifetimeMachine.Job.done_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms done_final

end Solidity.Examples.LifetimeMachine.Job
