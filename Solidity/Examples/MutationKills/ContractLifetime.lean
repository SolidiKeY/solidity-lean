import Solidity.Calculus.Surface
import Solidity.Semantics.ContractWorld
import Solidity.Semantics.Lifetime

/-!
# Mutation kills: deployment and a contract's lifetime

`Calculus/{ContractWorld,Lifetime,Deploy}.lean` hold theorems only; what they mean by a
deployment, a reachable world and an invariant is defined in `Semantics/Lifetime.lean`,
`Semantics/Deploy.lean` and `Semantics/ContractWorld.lean`. Each theorem here states a property
of those definitions (or helps one that does) that fails under a one-change mutant of them
(protocol of `docs/audits/direction-tools/mutation-run/`) which the rebuilt modules accepted, or
refused only by the form of a proof whose statement stayed true.
-/

namespace Solidity.Examples.MutationKills.ContractLifetime

/-! ## One contract: `Lifetime` -/

section
open Solidity.Lifetime

/-- A sale that is paid (`state == 1`) or cancelled (`state == 2`), once. -/
def Sale : Contract := contract!{
  uint state;
  uint transient busy;
  constructor() payable { }
  function pay() public payable { require(state == 0); state = 1; }
  function cancel() public { require(state == 0); state = 2; }
  function mark() public { busy = 1; }
}

inductive Action where
  | pay | cancel | mark

/-- The deployment and call restrictions are the defaults of `System`. -/
def sale : System Sale Unit Action where
  deploy := fun _ => sol[Sale]{ constructor(); }
  call
    | .pay => sol[Sale]{ pay(); }
    | .cancel => sol[Sale]{ cancel(); }
    | .mark => sol[Sale]{ mark(); }
  payable := fun a => match a with | .pay => true | _ => false

/-- A transaction of account 1 to the sale. -/
def user (value : PrimTy.uint.Denote) : TTx :=
  { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩, msgValue := value }

/-- `state` is `n`, and `busy` is clear. -/
def cells (n : PrimTy.uint.Denote) : Storage Sale := .cons (.prim n) (.cons (.prim ⟨0, rfl⟩) .nil)

/-- The world a deployment paid with `value` leaves. -/
def opened (value : PrimTy.uint.Denote) : World Sale :=
  ⟨cells ⟨0, rfl⟩, [(⟨1, rfl⟩, value.1)], value, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

/-- **A deployment may carry value**: `System` restricts none by default, and the payment is
in the deployed world's ledger and balance. -/
theorem init_paid : sale.Init (opened ⟨5, rfl⟩) :=
  ⟨(), user ⟨5, rfl⟩, { (opened ⟨5, rfl⟩).observe with tx := user ⟨5, rfl⟩ }, trivial, rfl, rfl⟩

/-- **A transient write ends with its call**: `mark();` leaves the world as it was. -/
theorem mark_forgotten : sale.run (opened ⟨5, rfl⟩) .mark (user ⟨0, rfl⟩) = .ok (opened ⟨5, rfl⟩) := rfl

/-- The sale is paid. -/
def Paid (s : World Sale) : Prop := s.storage = cells ⟨1, rfl⟩
/-- The sale is cancelled. -/
def Cancelled (s : World Sale) : Prop := s.storage = cells ⟨2, rfl⟩

/-- No call, rollback or wait leaves `Cancelled`. -/
theorem cancelled_step {s t : World Sale} {a : Event Action} (h : Cancelled s)
    (step : Step sale s a t) : Cancelled t := by
  cases step with
  | wait _ => exact h
  | rollback _ _ _ _ => exact h
  | commit _ _ run =>
    rename_i a _ _ _
    obtain ⟨σ, o, enter, ran, rfl⟩ := System.run_ok run
    have hs : σ.storage = cells ⟨2, rfl⟩ := by rw [World.enter_storage enter, h]; rfl
    obtain ⟨st, H, heap, env, net, bal, tx⟩ := σ
    cases hs
    cases a with
    | pay => cases ran
    | cancel => cases ran
    | mark => cases ran; rfl

/-- A cancelled sale stays cancelled. -/
theorem cancelled_trace {s t : World Sale} {as : List (Event Action)} (h : Cancelled s)
    (path : Trace sale s as t) : Cancelled t :=
  match path with
  | .nil _ => h
  | .cons step rest => cancelled_trace (cancelled_step h step) rest

/-- Some sale is paid. -/
theorem payment_possible : EF sale Paid :=
  ⟨_, init_paid, _, _, .cons (.commit (a := .pay) (tx := user ⟨0, rfl⟩)
    (t := { opened ⟨5, rfl⟩ with storage := cells ⟨1, rfl⟩ })
    ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl) (.nil _), rfl⟩

/-- **Possible once is not always possible**: a cancelled sale can no longer be paid. -/
theorem payment_not_always_possible : ¬ AGEF sale Paid := fun h =>
  have reached : Lifetime.Reachable sale { opened ⟨5, rfl⟩ with storage := cells ⟨2, rfl⟩ } :=
    .step (.init init_paid) (.commit (a := .cancel) (tx := user ⟨0, rfl⟩)
      ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl)
  let ⟨_, _, path, paid⟩ := h _ reached
  have still : Cancelled _ := cancelled_trace (s := { opened ⟨5, rfl⟩ with storage := cells ⟨2, rfl⟩ }) rfl path
  nomatch still.symm.trans paid

end

/-! ## Several contracts: `ContractWorld` -/

namespace Worlds
open Solidity.ContractWorld

/-- A contract whose constructor and calls take value. -/
def Till : Contract := contract!{
  bool used;
  constructor() payable { }
  function use() public payable { used = true; }
}

/-- A contract whose constructor panics. -/
def Broken : Contract := contract!{ constructor() payable { assert(false); } }

/-- A contract whose constructor exhausts the model: `assume` is a modelling statement. -/
def Stuck : Contract := contract!{ constructor() payable { assume(false); } }

/-- `plain` is an empty contract, `library` an empty library; each `with…` is a library with
one reason to refuse its deployment. -/
inductive Kind where
  | till | broken | stuck | plain | library | withField | withConstructor | withInitializer
  deriving DecidableEq

/-- The code of each kind. -/
def contracts : Kind → Contract
  | .till => Till
  | .broken => Broken
  | .stuck => Stuck
  | .plain | .library => contract!{ }
  | .withField => contract!{ uint x; }
  | .withConstructor => contract!{ constructor() { } }
  | .withInitializer => { vars := [], inits := (contract!{ uint x = 5; } : Contract).inits }

def word (n : Nat) (h : PrimTy.uint.inRange n = true := by decide +kernel) : Word := ⟨n, h⟩
def account (n : Nat) (h : PrimTy.uint.inRange n = true := by decide +kernel)
    (b : (n : Int) < (2 : Int) ^ 160 := by decide +kernel) : Address := ⟨⟨n, h⟩, b⟩

def alice : Address := account 1
def shop : Address := account 2
def link : Address := account 6

/-- Alice owns ten; nothing is deployed. -/
def start : World contracts :=
  .empty contracts (fun a => if a = alice then word 10 else word 0) fun
    | .till | .broken | .stuck | .plain => .contractCode
    | _ => .libraryCode

def tillCtor : Prog Till [] [] := sol[Till]{ constructor(); }
def brokenCtor : Prog Broken [] [] := sol[Broken]{ constructor(); }
def stuckCtor : Prog Stuck [] [] := sol[Stuck]{ constructor(); }

/-- The entry `use();`. -/
def use : Entry Till Unit := .unit sol[Till]{ use(); } true

def till : Handle Kind.till := ⟨shop⟩

/-- The till at `shop`, deployed by Alice with three. -/
def opened : TRes (World contracts) := do
  pure (← start.create .till shop tillCtor { sender := alice, mode := .ordinary (word 3) }).1

/-- The run reverts. -/
def refused {α : Type} : TRes α → Bool
  | .error .revert => true
  | _ => false

/-- How a run from the opened till ends, seen through `view`. -/
def after {α β : Type} (run : World contracts → TRes α) (view : α → β) : Option β :=
  (do let w ← opened; let r ← run w; pure (view r)).toOption

/-- A word of more than 160 bits is no address. -/
theorem not_an_address : Address.ofWord? (word (2 ^ 160)) = none := by decide +kernel

/-- **A call sees and receives its value**: seven from Alice, on top of the till's three. -/
theorem call_sees_value : after (fun w => w.callFrame till use
    { sender := alice, mode := .ordinary (word 7) })
    (fun r => (r.2.tx.msgValue.1, (r.1.balance shop).1, (r.1.balance alice).1)) = some (7, 10, 0) := by
  decide +kernel

/-- A call of the till by itself moves no funds and books no payment. -/
theorem self_call_moves_nothing : after (fun w => w.callFrame till use
    { sender := shop, mode := .ordinary (word 2) })
    (fun r => ((r.1.balance shop).1, r.2.net.length)) = some (3, 0) := by decide +kernel

/-- Settlement charges a repeated key once, and skips the frame's own entry. -/
theorem settle_once : ((settle (fun _ => word 10) shop
    [(alice.1, 4), (alice.1, 4), (shop.1, 4)]).toOption.map
      fun f => ((f alice).1, (f shop).1)) = some (6, 10) := by decide +kernel

/-- Only a library is deployed as one, and only without fields, constructor and initializers. -/
theorem library_deployments :
    [Kind.library, .plain, .withField, .withConstructor, .withInitializer].map
      (fun k => refused (start.deployLibrary k link { sender := alice })) =
        [false, true, true, true, true] := by decide +kernel

/-- A library is no caller of a library. -/
theorem library_calls_no_library : refused (do
    let (w, own) ← start.deployLibrary .library link { sender := alice }
    w.libraryCall own ⟨.library, link, .unit .nil⟩ { sender := alice }) = true := by decide +kernel

/-- A panicking constructor is caught and rolled back. -/
theorem panic_caught : ((Operation.tryCreate (.ok ()) .broken (fun _ => shop) (fun _ => brokenCtor)
    (fun _ => { sender := alice, mode := .ordinary (word 3) })).run start).toOption.map
      (fun w => ((w.accounts shop).isNone, (w.balance alice).1)) = some (true, 10) := by decide +kernel

/-- An exhausted constructor is not caught: the try ends in the same halt. -/
theorem exhausted_not_caught : ((Operation.tryCreate (.ok ()) .stuck (fun _ => shop) (fun _ => stuckCtor)
    (fun _ => { sender := alice })).run start).halt? = some .exhausted := by decide +kernel

/-- **The restriction on operations is read**: where none is allowed, nothing is ever deployed. -/
theorem idle {w : World contracts} {funding roles}
    (h : ContractWorld.Reachable funding roles (fun _ _ => False) w) : w.accounts = fun _ => none := by
  induction h with
  | initial => rfl
  | step _ next ih =>
    cases next with
    | commit admitted _ => exact admitted.elim
    | rollback _ _ _ => exact ih
    | wait _ => exact ih

/-- **Time does not go back** by waiting or by a rollback. -/
theorem idle_step_time {w next : World contracts} (h : ContractWorld.Step (fun _ _ => False) w next) :
    w.timestamp.1 ≤ next.timestamp.1 := by
  cases h with
  | commit admitted _ => exact admitted.elim
  | rollback _ _ _ => exact Int.le_refl _
  | wait later => exact later

/-- Waiting may take time. -/
theorem waits_later : ContractWorld.Step (fun _ _ => False) start (start.atTime (word 5)) :=
  .wait (by decide +kernel)

end Worlds

/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.init_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms init_paid
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.mark_forgotten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mark_forgotten
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.payment_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_possible
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.payment_not_always_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_not_always_possible
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.not_an_address' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.not_an_address
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.call_sees_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.call_sees_value
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.self_call_moves_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.self_call_moves_nothing
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.settle_once' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.settle_once
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.library_deployments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.library_deployments
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.library_calls_no_library' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.library_calls_no_library
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.panic_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.panic_caught
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.exhausted_not_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.exhausted_not_caught
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.idle
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.idle_step_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.idle_step_time
/-- info: 'Solidity.Examples.MutationKills.ContractLifetime.Worlds.waits_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Worlds.waits_later
end Solidity.Examples.MutationKills.ContractLifetime
