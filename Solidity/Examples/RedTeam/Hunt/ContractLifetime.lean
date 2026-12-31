import Solidity.Theory.Reachable.CallerModel
import Solidity.Calculus.LifetimeMachine
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Hunt: invariants over a contract's lifetime

`Lifetime.AG M I`: `I` holds in every world that `M : System C D A` reaches. Is a false `I` accepted
by the layer (`Semantics/Lifetime.lean`, `Calculus/Lifetime.lean`, `Theory/Reachable`)? At the six
points below, a claim that a real sequence breaks is refused, or it is accepted only because a named
premise leaves that sequence out; each such premise is shown to be needed. Not attacked here: the
abstract machine of `LifetimeMachine.lean`, `MachineSpec`, `ContractWorld`, gas (a caught
out-of-gas is a gap of `docs/semantic-gaps.md`), and a callee that answers two equal payments
differently (`State.canPay` reads one answer).

1. **Constructor.** One that leaves the claim false: refused (`zero_refused`), though the function
   keeps the claim (`zero_kept`). One that reverts after a write: no world, so the claim is true
   (`capped_always`). Premise: `System.deploy` is the constructor call, for an implicit constructor
   too; with `.nil` in its place the false claim is accepted (`raw_accepts`).
2. **Missing function.** Premise: `System.call` and `System.payable` list the whole interface. If
   `deposit` is missing, or not marked payable, a false claim is accepted (`missing_accepts`,
   `unpaid_accepts`); the full interface refutes both (`complete_refutes`).
3. **Ether without a call.** After deployment: `Step` has no such credit. With one, an accepted
   claim breaks (`unpaid_breaks`); an invariant that survives credits holds with them
   (`Invariant.forced`, `backed_forced`). Before deployment: `State.deploy` starts with the value
   sent alone. A claim about what the constructor read is accepted (`born_accepts`), and breaks at
   an address that already holds 1 wei (`born_prefunded`); surviving later credits does not help.
4. **Revert after a write.** True: a rolled-back transaction keeps all but the clock
   (`failed_keeps`); shown for a revert, a panic and a caught revert (`unwritten_always`).
5. **Time and sender.** A claim that waiting breaks is refused by the time premise of
   `Invariant.ofRuns` alone (`early_runs`, `early_refused`). A claim about who calls needs
   `System.allowCall` (`strangers_always`, `owner_refutes`). One that reads `msg.sender` is about
   `World.observe`, where it is `0` (`observed_sender`); `PersistentFml` refuses it
   (`sender_not_persistent`).
6. **Callback.** Premise: `Reachable` reads calls without callbacks (`reachableE_noCallback_iff`).
   A claim that is false while `move` waits is accepted (`calm_always`); one nested call of `check`
   breaks it (`nested_check`, `calm_breaks`). The callback reading refuses it (`calm_refused`).

Known before: `failedDeployment`, `paymentRollback` (`Examples/Tactics/Lifetime.lean`);
`dirty_refutes`, `eleven_refutes`: an entry that breaks a claim (`Examples/Tactics/Reachable.lean`);
`rollback_moves_clock` (`Examples/LifetimeMachine/Job.lean`); reentry in
`Examples/Reentrancy/NoLock.lean`; the prefunded address in `docs/solkey-feedback.md`. The findings
`SpecInvariantNoCtor`, `FallbackInvariant` and `ForcedBalanceInvariant` are about `spec!{…}` and the
testing API; points 1 to 3 show the lifetime layer's own premises there (`docs/lifetime.md`).
-/

namespace Solidity.HuntContractLifetime

open Solidity.Lifetime Solidity.Reachable
open scoped Scoped

variable {C : Contract} {D A : Type}

/-- A transaction of account `1` to the contract at address `9`, at time `0`. -/
def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }
def paid : TTx := { tx with msgValue := ⟨7, rfl⟩ }

theorem word_range (w : PrimTy.uint.Denote) : 0 ≤ w.1 ∧ w.1 < Semantics.uintBound :=
  of_decide_eq_true w.2

/-- The world of the contract at address `9`, at time `0`. -/
def world (st : Storage C) (net : Ledger) (balance : PrimTy.uint.Denote) : World C :=
  ⟨st, net, balance, ⟨9, rfl⟩, ⟨0, rfl⟩⟩
/-! ## 1. The constructor -/

/-- An initializer and an implicit constructor. -/
def Four : Contract := contract!{
  uint a = 4;
  function touch() public { }
}

def four : System Four Unit Unit where
  deploy := fun _ => sol[Four]{ constructor(); }
  call := fun _ => sol[Four]{ touch(); }

def zeroA : PersistentFml Four := .ofStorage dl[Four]{ a == 0 } rfl fun _ => Iff.rfl
def four0 : World Four := world (.cons (.prim ⟨4, rfl⟩) .nil) [(⟨1, rfl⟩, 0)] ⟨0, rfl⟩

/-- Every function keeps `a == 0`: the calls alone do not refuse the claim. -/
theorem zero_kept : ⊨ᶠ dl[Four]{ a == 0 → [ touch(); ] a == 0 } := by sol_prove

/-- **Refused**: the constructor leaves `a == 0` false. -/
theorem zero_refused : ¬ AG four zeroA.At :=
  fun h => by cases h four0 (.init ⟨(), tx, _, trivial, rfl, rfl⟩)

/-- `Four` without its implicit constructor. -/
def fourRaw : System Four Unit Unit := { four with deploy := fun _ => .nil }

/-- **`System.deploy` must be `constructor();`**: here the false claim is a theorem. -/
theorem raw_accepts : AG fourRaw zeroA.At :=
  (zeroA.invariant (M := fourRaw) (fun _ _ _ => ⟨rfl, nofun⟩) fun _ => zero_kept).always

/-- The constructor writes, then may revert. -/
def Capped : Contract := contract!{
  uint x;
  constructor() payable { x = msg.value; require(msg.value < 5); }
  function touch() public { }
}

def capped : System Capped Unit Unit where
  deploy := fun _ => sol[Capped]{ constructor(); }
  call := fun _ => sol[Capped]{ touch(); }

def below : PersistentFml Capped := .ofStorage dl[Capped]{ x < 5 } rfl fun _ => Iff.rfl

/-- **True**: a deployment that writes `7` and then reverts leaves no world. -/
theorem capped_always : AG capped below.At :=
  (below.invariant (M := capped)
    (fun _ _ _ => (show ⊨ᶠ dl[Capped]{ [ constructor(); ] x < 5 } by sol_prove) _)
    fun _ => (show ⊨ᶠ dl[Capped]{ x < 5 → [ touch(); ] x < 5 } by sol_prove)).always

/-- 7 wei revert the deployment; 3 commit it, so the claim is not vacuous. -/
example : (Capped.deployT (capped.deploy ()) paid).toOption.isNone ∧ (Capped.deployT
    (capped.deploy ()) { tx with msgValue := ⟨3, rfl⟩ }).toOption.isSome := by decide +kernel

/-! ## 2. A function missing from the interface -/

def Bank : Contract := contract!{
  uint total;
  function deposit() public payable { total = total + msg.value; }
}

def bank : System Bank Unit Unit where
  deploy := fun _ => sol[Bank]{ constructor(); }
  call := fun _ => sol[Bank]{ deposit(); }
  payable := fun _ => true
def total : Storage Bank → Int | .cons (.prim n) .nil => n.1

theorem bank_deployed {d : Unit} {tx : TTx} {σ : State Bank []}
    (run : Bank.deployT (bank.deploy d) tx = .ok σ) :
    total (World.ofState σ).storage = 0 ∧ (World.ofState σ).balance.1 = 0 := by
  unfold Contract.deployT at run
  split at run
  · cases run
  · next h =>
    cases run
    exact ⟨rfl, Classical.byContradiction fun hv => h (bne_iff_ne.2 hv)⟩

def bank0 : World Bank := world (.cons (.prim ⟨0, rfl⟩) .nil) [(⟨1, rfl⟩, 0)] ⟨0, rfl⟩
def bank7 : World Bank := world (.cons (.prim ⟨7, rfl⟩) .nil) [(⟨1, rfl⟩, 7)] ⟨7, rfl⟩
theorem bank0_init : bank.Init bank0 := ⟨(), tx, _, trivial, rfl, rfl⟩
theorem bank7_reachable : Lifetime.Reachable bank bank7 :=
  .step (.init bank0_init)
    (.commit (a := ()) (tx := paid) ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl)

/-- `Bank` with `deposit` missing. -/
def bankNone : System Bank Unit Empty where
  deploy := bank.deploy
  call := nofun

/-- `Bank` with `deposit` listed, but not as `payable`. -/
def bankUnpaid : System Bank Unit Unit := { bank with payable := fun _ => false }

theorem missing_accepts : AG bankNone fun s => total s.storage = 0 :=
  (Invariant.ofRuns (M := bankNone) (fun _ _ _ _ run => (bank_deployed (d := ()) run).1)
    (fun _ a => nomatch a) fun _ _ _ h => h).always

theorem unpaid_accepts : AG bankUnpaid fun s => s.balance.1 = 0 :=
  (Invariant.ofRuns (M := bankUnpaid) (I := fun s => s.balance.1 = 0)
    (fun _ _ _ _ run => (bank_deployed (d := ()) run).2)
    (fun s a tx t ok ad here run => by
      obtain ⟨σ, o, en, ran, rfl⟩ := System.run_enters ok ad run
      obtain ⟨b, hb, rfl⟩ := World.enter_ok en.entered
      obtain rfl : b = ⟨0, rfl⟩ := Subtype.ext (by rw [hb, here, en.unpaid rfl]; rfl)
      have post := post_of_fml_box ((show ⊨ᶠ dl[Bank]{ address(this).balance == 0 →
        [ deposit(); ] address(this).balance == 0 } by sol_prove) _ (by exact rfl)) ran
      exact congrArg Subtype.val (Option.some.inj post))
    fun _ _ _ h => h).always

/-- **Excluded by the interface premise, which is needed**: one deposit refutes both claims. -/
theorem complete_refutes :
    ¬ AG bank (fun s => total s.storage = 0) ∧ ¬ AG bank (fun s => s.balance.1 = 0) :=
  ⟨fun h => absurd (h _ bank7_reachable) (by decide),
    fun h => absurd (h _ bank7_reachable) (by decide)⟩

/-! ## 3. Ether without a call -/

/-- `Reachable`, and the balance may also grow between two transactions after deployment. -/
inductive Forced (M : System C D A) : World C → Prop where
  | init {s : World C} (deployed : M.Init s) : Forced M s
  | step {s t : World C} {e : Event A} (before : Forced M s) (next : Step M s e t) : Forced M t
  | credit {s : World C} {b : PrimTy.uint.Denote} (before : Forced M s)
      (more : s.balance.1 ≤ b.1) : Forced M { s with balance := b }

/-- **The premise that admits ether forced in after deployment**: `I` survives a credit. -/
theorem Invariant.forced {M : System C D A} {I : World C → Prop} (inv : Lifetime.Invariant M I)
    (credit : ∀ s b, s.balance.1 ≤ b.1 → I s → I { s with balance := b }) {s : World C}
    (h : Forced M s) : I s := by
  induction h with
  | init d => exact inv.initially _ d
  | step _ next ih => exact inv.preserved ih next
  | credit _ more ih => exact credit _ _ more ih

/-- The total is covered by the balance. -/
def Backed (s : World Bank) : Prop := total s.storage ≤ s.balance.1

theorem backed_invariant : Lifetime.Invariant bank Backed := by
  refine .ofRuns (fun _ _ _ _ run => Int.le_of_eq
    ((bank_deployed run).1.trans (bank_deployed run).2.symm))
    (fun s a tx t ok ad here run => ?_) fun _ _ _ h => h
  refine System.preserves_of_fml _ _ (I := Backed)
    (show ⊨ᶠ dl[Bank]{ total + msg.value <= address(this).balance →
      [ deposit(); ] total <= address(this).balance } by sol_prove)
    (fun s tx σ _ _ here en => ?_) (fun σ h => ?_) ok ad here run
  · obtain ⟨b, hb, rfl⟩ := World.enter_ok en
    obtain ⟨st, net, bal, _, _⟩ := s
    match st, here with
    | .cons (.prim n) .nil, here =>
      have here : n.1 ≤ bal.1 := here
      have hb : b.1 = bal.1 + tx.msgValue.1 := hb
      have hr : PrimTy.uint.inRange (n.1 + tx.msgValue.1) = true := by
        have := word_range n; have := word_range tx.msgValue; have := word_range b
        exact decide_eq_true (p := 0 ≤ _ ∧ _ < Semantics.uintBound) (by omega)
      show (PrimTy.ofInt? .uint (n.1 + tx.msgValue.1)).bind _ = _
      rw [show PrimTy.ofInt? .uint (n.1 + tx.msgValue.1) = some ⟨_, hr⟩ from dif_pos hr]
      exact congrArg some (decide_eq_true (show n.1 + tx.msgValue.1 ≤ b.1 by omega))
  · obtain ⟨st, _, _, _, _, _, _⟩ := σ
    match st, h with
    | .cons (.prim n) .nil, h => exact of_decide_eq_true (p := n.1 ≤ _) (Option.some.inj h)

/-- **Excluded by the transition premise, which is needed**: `Step` has no credit, and one
credited wei breaks `unpaid_accepts`, the claim of a contract that accepts no payment. -/
theorem unpaid_breaks : ∃ s, Forced bankUnpaid s ∧ s.balance.1 ≠ 0 :=
  ⟨_, .credit (b := ⟨1, rfl⟩) (.init (s := bank0) bank0_init) (by decide), by decide⟩

/-- **True**, with ether forced in after deployment. -/
theorem backed_forced {s : World Bank} (h : Forced bank s) : Backed s :=
  Invariant.forced backed_invariant (fun _ _ more here => Int.le_trans here more) h

/-- The constructor records the balance it finds. -/
def Born : Contract := contract!{
  uint funds;
  constructor() { funds = address(this).balance; }
}

def born : System Born Unit Empty where
  deploy := fun _ => sol[Born]{ constructor(); }
  call := nofun
def bornWith (n : PrimTy.uint.Denote) : Storage Born := .cons (.prim n) .nil

/-- **Accepted**: `State.deploy` gives the contract the value sent, here none, and no more. -/
theorem born_accepts : AG born fun s => s.storage = bornWith ⟨0, rfl⟩ := by
  refine (Invariant.ofRuns (fun d tx σ _ run => ?_) (fun _ a => nomatch a) fun _ _ _ h => h).always
  unfold Contract.deployT at run
  split at run
  · cases run
  · next h =>
    cases run
    exact congrArg bornWith (Subtype.ext (Classical.byContradiction fun hv => h (bne_iff_ne.2 hv)))

/-- **That premise is needed**: at an address that holds 1 wei the constructor records `1`. -/
theorem born_prefunded : ((born.deploy ()).run
    { State.deploy Born tx with selfBalance := ⟨1, rfl⟩ }).map (·.st.storage) =
      .ok (bornWith ⟨1, rfl⟩) := rfl

/-! ## 4. A revert after a write -/

/-- **True of every contract**: a rolled-back transaction changes the clock alone. -/
theorem failed_keeps {M : System C D A} {s t : World C} {a : A} {tx : TTx} {e : THalt}
    (step : Step M s (.call a tx) t) (run : M.run s a tx = .error e) :
    t = s.atTime tx.timestamp :=
  match step with
  | .commit _ _ ok => nomatch run.symm.trans ok
  | .rollback _ _ _ _ => rfl

def Fail : Contract := contract!{
  uint x;
  function bad() public { x = 1; revert(); }
  function boom() public payable { x = 1; assert(false); }
  function caught() public { try this.bad() { } catch { } }
}

inductive FailAct where | bad | boom | caught
def fail : System Fail Unit FailAct where
  deploy := fun _ => sol[Fail]{ constructor(); }
  call
    | .bad => sol[Fail]{ bad(); }
    | .boom => sol[Fail]{ boom(); }
    | .caught => sol[Fail]{ caught(); }
  payable := fun a => match a with | .boom => true | _ => false

def unwritten : PersistentFml Fail := .ofStorage dl[Fail]{ x == 0 } rfl fun _ => Iff.rfl
def fail0 : World Fail := world (.cons (.prim ⟨0, rfl⟩) .nil) [(⟨1, rfl⟩, 0)] ⟨0, rfl⟩

/-- **True**: a write before a revert, a panic or a caught revert never stays. -/
theorem unwritten_always : AG fail unwritten.At := by
  refine (Invariant.ofRuns (fun d tx σ _ run => ?_) (fun s a tx t ok ad here run => ?_)
    fun s _ _ hi => unwritten.reads s.observe _ rfl hi).always
  · unfold Contract.deployT at run
    split at run <;> cases run
    rfl
  · have box : a ≠ .boom → Fml.Valid (.imp unwritten.fml (.modal .box (fail.call a) .nil
        unwritten.fml)) := fun h => match a with
      | .bad => (show ⊨ᶠ dl[Fail]{ x == 0 → [ bad(); ] x == 0 } by sol_prove)
      | .caught => (show ⊨ᶠ dl[Fail]{ x == 0 → [ caught(); ] x == 0 } by sol_prove)
      | .boom => absurd rfl h
    refine System.preserves_of_fml _ _ (box ?_) (fun _ _ _ _ _ hs en => unwritten.at_enter hs en)
      (fun _ h => unwritten.at_ofState h) ok ad here run
    rintro rfl  -- `boom` panics, so it has no box; it never commits
    obtain ⟨σ, o, _, ran, _⟩ := System.run_ok run
    cases ran

/-- The three transactions do run: two roll back, `caught` commits. -/
example : (fail.run fail0 .bad tx).toOption.isNone ∧ (fail.run fail0 .boom paid).toOption.isNone ∧
    (fail.run fail0 .caught tx).toOption.isSome := by decide +kernel

/-! ## 5. Time and sender -/

def Clock : Contract := contract!{
  address owner;
  bool early;
  uint x;
  constructor() { owner = msg.sender; }
  function enter() public { require(block.timestamp < 100); early = true; }
  function own() public { require(msg.sender == owner); x = 1; }
}

inductive ClockAct where | enter | own
def clock : System Clock Unit ClockAct where
  deploy := fun _ => sol[Clock]{ constructor(); }
  call
    | .enter => sol[Clock]{ enter(); }
    | .own => sol[Clock]{ own(); }

def clockAt (early : Bool) (x : PrimTy.uint.Denote) : World Clock :=
  world (.cons (.prim ⟨1, rfl⟩) (.cons (.prim early) (.cons (.prim x) .nil))) [(⟨1, rfl⟩, 0)]
    ⟨0, rfl⟩

def early : Storage Clock → Bool | .cons _ (.cons (.prim b) _) => b
def owner : Storage Clock → Int | .cons (.prim o) _ => o.1
def clock0 : World Clock := clockAt false ⟨0, rfl⟩
theorem clock0_init : clock.Init clock0 := ⟨(), tx, _, trivial, rfl, rfl⟩

/-- "`early` is set only before time 100", as a claim about the present. -/
def Early (s : World Clock) : Prop := early s.storage = true → s.timestamp.1 < 100

/-- `enter` alone. -/
def onlyEnter : System Clock Unit Unit where
  deploy := clock.deploy
  call := fun _ => clock.call .enter

/-- `Early` holds after deployment and every call of `enter` establishes it. -/
theorem early_runs : (∀ s, onlyEnter.Init s → Early s) ∧
    ∀ s a tx t, s.accepts tx → onlyEnter.run s a tx = .ok t → Early t := by
  refine ⟨fun s ⟨d, tx, σ, _, run, eq⟩ h => ?_, fun s a tx t ok run => ?_⟩
  · subst eq
    unfold Contract.deployT at run
    split at run <;> cases run
    exact nomatch h
  · obtain ⟨σ, o, _, ran, rfl⟩ := System.run_ok run
    exact fun _ => of_decide_eq_true (p := _ < (100 : Int)) (Option.some.inj (post_of_fml_box
      ((show ⊨ᶠ dl[Clock]{ [ enter(); ] block.timestamp < 100 } by sol_prove) σ) ran))

/-- **Refused by the time premise, which is needed**: waiting breaks `Early`. -/
theorem early_refused : ¬ AG onlyEnter Early := fun h =>
  absurd (h _ (.step (.step (.init (s := clock0) ⟨(), tx, _, trivial, rfl, rfl⟩)
    (.commit (a := ()) (tx := tx) (t := clockAt true ⟨0, rfl⟩)
      ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl))
    (.wait (t := ⟨200, rfl⟩) (by decide))) rfl) (by decide)

/-- `own` alone, called only as `allow` admits. -/
def onlyOwn (allow : World Clock → TTx → Prop) : System Clock Unit Unit where
  deploy := clock.deploy
  call := fun _ => clock.call .own
  allowCall := fun s _ tx => allow s tx

/-- `own();` commits for nobody but the owner. -/
theorem own_refuses : ⊨ᶠ dl[Clock]{ msg.sender != owner → [ own(); ] false } := by sol_prove

def unowned : PersistentFml Clock := .ofStorage dl[Clock]{ x == 0 } rfl fun _ => Iff.rfl

/-- **True where the owner is not admitted**, by the premise `System.allowCall`. -/
theorem strangers_always :
    AG (onlyOwn fun s tx => tx.msgSender.1 ≠ owner s.storage) unowned.At := by
  refine (Invariant.ofRuns (fun d tx σ _ run => ?_) (fun s a tx t ok ad here run => ?_)
    fun s _ _ hi => unowned.reads s.observe _ rfl hi).always
  · unfold Contract.deployT at run
    split at run <;> cases run
    rfl
  · obtain ⟨σ, o, en, ran, rfl⟩ := System.run_enters ok ad run
    obtain ⟨b, -, rfl⟩ := World.enter_ok en.entered
    refine (post_of_fml_box (own_refuses _ ?_) ran trivial).elim
    obtain ⟨st, net, bal, a, t⟩ := s
    match st, ad with
    | .cons (.prim o) (.cons (.prim b) (.cons (.prim m) .nil)), ad =>
      exact fun h => ad (congrArg Subtype.val (Option.some.inj h))

/-- **That premise is needed**: account `2` is refused, and then the deployer calls again. -/
theorem owner_refutes :
    clock.run clock0 .own { tx with msgSender := ⟨2, rfl⟩ } = .error .revert ∧
    ¬ AG (onlyOwn fun _ _ => True) unowned.At :=
  ⟨rfl, fun h => by
    cases h _ (.step (.init (s := clock0) ⟨(), tx, _, trivial, rfl, rfl⟩)
      (.commit (a := ()) (tx := tx) (t := clockAt false ⟨1, rfl⟩)
        ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl))⟩

/-- `World.observe` has no caller: a true claim, but not about a transaction's sender. -/
theorem observed_sender : AG clock (fun s => holds s.observe dl[Clock]{ msg.sender == 0 }) :=
  fun _ _ => rfl

/-- **`PersistentFml.reads` refuses it**, and a transaction does start with another sender. -/
theorem sender_not_persistent :
    (¬ ∃ J : PersistentFml Clock, J.fml = dl[Clock]{ msg.sender == 0 }) ∧
    ¬ ValidStart (.reachable clock) dl[Clock]{ msg.sender == 0 } := by
  refine ⟨fun ⟨J, h⟩ => ?_, fun h => ?_⟩
  · have := J.reads clock0.observe { clock0.observe with tx := tx } rfl (h ▸ rfl)
    rw [h] at this
    cases this
  · cases h { clock0.observe with tx := tx } ⟨clock0, tx, .own, .init clock0_init,
      ⟨rfl, Int.le_refl _, by decide⟩, rfl, trivial, rfl⟩

/-! ## 6. A callback in the middle -/

def Mid : Contract := contract!{
  bool busy;
  bool bad;
  function move() public { busy = true; (bool ok, ) = msg.sender.call{value: 0}(""); busy = false; }
  function check() public { if (busy) { bad = true; } }
}

inductive MidAct where | move | check
def mid : System Mid Unit MidAct where
  deploy := fun _ => sol[Mid]{ constructor(); }
  call
    | .move => sol[Mid]{ move(); }
    | .check => sol[Mid]{ check(); }

def calm : PersistentFml Mid :=
  .ofStorage dl[Mid]{ busy == false ∧ bad == false } rfl fun _ => Iff.rfl

/-- **Accepted**, on every sequence of transactions that are not nested. -/
theorem calm_always : AG mid calm.At :=
  (calm.invariant (M := mid) (fun _ _ _ => ⟨⟨rfl, rfl⟩, nofun⟩) fun a => match a with
    | .move => (show ⊨ᶠ dl[Mid]{ busy == false ∧ bad == false → [ move(); ]
        (busy == false ∧ bad == false) } by sol_prove)
    | .check => (show ⊨ᶠ dl[Mid]{ busy == false ∧ bad == false → [ check(); ]
        (busy == false ∧ bad == false) } by sol_prove)).always

def midSt (busy bad : Bool) : Storage Mid := .cons (.prim busy) (.cons (.prim bad) .nil)
def midAt (busy bad : Bool) : World Mid := world (midSt busy bad) [(⟨1, rfl⟩, 0)] ⟨0, rfl⟩
theorem mid_init : mid.Init (midAt false false) := ⟨(), tx, _, trivial, rfl, rfl⟩

/-- What the callee does while `move` waits: one call of `check`. -/
theorem nested_check : mid.run (midAt true false) .check tx = .ok (midAt true true) := rfl

/-- A callee of `move` that leaves the storage as it is, or as one call of `check` leaves it. -/
def checker : StateInv Mid :=
  ⟨fun σ => σ.storage = midSt true false ∨ σ.storage = midSt true true, false⟩

/-- One transaction whose callee leaves the world of `nested_check`. -/
theorem move_reenters : ∃ t, StepE (CallerStub.withCallback checker).exec mid (midAt false false)
    (.call .move tx) t ∧ t.storage = midSt false true := by
  refine ⟨_, .commit ⟨rfl, Int.le_refl _, by decide⟩ trivial (.ok rfl rfl
    (.cons (.callBody (o := .ok _) rfl
      (.cons (.det rfl) (.cons (.det rfl) (.cons
        (.sendResume (st := midSt true true) (nt := [(⟨1, rfl⟩, 0)]) (sb := ⟨0, rfl⟩) rfl rfl
          (by exact Or.inl rfl) (by exact Or.inr rfl))
        (.cons (.det rfl) .nil))))) .nil)), rfl⟩

/-- **Excluded by the premise `CallerStub.noCallback`** (`reachableE_noCallback_iff`: the only
reading of `Reachable`), **which is needed**: with that callee one transaction breaks `calm`. -/
theorem calm_breaks : ∃ t, ReachableE (CallerStub.withCallback checker).exec mid t ∧
    ¬ calm.At t := by
  obtain ⟨⟨_, _, _, _, _⟩, step, rfl⟩ := move_reenters
  exact ⟨_, .step (.init mid_init) step, fun h => by cases h.2⟩

/-- **The callback reading refuses the claim**: `calm` is broken where `move` hands over control. -/
theorem calm_refused :
    ¬ InvariantE (CallerStub.withCallback ⟨fun σ => holds σ calm.fml, false⟩).exec mid calm.At := by
  intro h
  have := h.preserved (t := midAt true true) (h.initially _ mid_init)
    (.commit (a := .move) (tx := tx) ⟨rfl, Int.le_refl _, by decide⟩ trivial
      (.violated rfl rfl (.violated (.callBody (o := .violated) rfl
        (.cons (o := .violated) (.det rfl) (.cons (o := .violated) (.det rfl) (.violated
          (.sendViolated rfl rfl fun h => by cases h.1)))))) _))
  cases this.1

/-- Uses the results above, so that the next line pins the axioms of all of them. -/
theorem results : True :=
  have _ := And.intro zero_refused (And.intro raw_accepts (And.intro capped_always unpaid_breaks))
  have _ := And.intro unpaid_accepts (And.intro complete_refutes missing_accepts)
  have _ := And.intro calm_refused born_prefunded
  have _ := And.intro (@Invariant.forced) (And.intro (@backed_forced) (@failed_keeps))
  have _ := And.intro unwritten_always (And.intro early_refused (And.intro early_runs calm_breaks))
  have _ := And.intro calm_always (And.intro owner_refutes (And.intro observed_sender nested_check))
  have _ := And.intro sender_not_persistent (And.intro strangers_always born_accepts)
  trivial

/-- info: 'Solidity.HuntContractLifetime.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms results

end Solidity.HuntContractLifetime
