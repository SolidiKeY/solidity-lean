import Solidity.MachineSpec.Lifetime
import Solidity.MachineSpec.Exact
import Solidity.Calculus.SolSpec
import Solidity.Calculus.Closers
import Solidity.Tools.Verify

/-!
# An order whose paid amount is fixed by its phase

A machine whose state facts relate two variables: `paid` is `0` in `Open` and `Cancelled`,
and equals `price` in `Paid` and `Shipped`. Amounts are numbers in storage; no Ether is sent.

The machine is accepted (`order_accepted`), and the constructor and each function meet the
obligations it generates (`constructor_spec`, `pay_spec`, `ship_spec`, `cancel_spec`).
`Shipped` and `Cancelled` are final (`final_states`): no function of the machine has a move
from them (`no_moves`), and in the contract no call from them returns (`pay_closed`,
`ship_closed`, `cancel_closed`), while each function does return from some state
(`pay_returns`, `ship_returns`, `cancel_returns`).

Two controls break a fact: a `cancel` that keeps `paid` (`forgetful_cancel_refuted`) and a
`ship` that follows a machine with a line from `Open` (`eager_ship_refuted`). That line alone
does not break `ship`: a line permits a transition and does not ask for it, so the guarded
`ship` of `Order` meets the looser machine too (`loose_ship_spec`).
-/

namespace Solidity.Examples.MachineSpec.Order

open Semantics Solidity.MachineSpec Lifetime
open scoped Scoped

/-- The order. -/
def Order : Contract := contract!{
  enum Phase { Open, Paid, Shipped, Cancelled }
  Phase phase;
  uint price;
  uint paid;
  constructor(uint _price) { price = _price; paid = 0; phase = Phase.Open; }
  function pay(uint v) public {
    require(phase == Phase.Open);
    require(v == price);
    paid = v;
    phase = Phase.Paid;
  }
  function ship() public {
    require(phase == Phase.Paid);
    phase = Phase.Shipped;
  }
  function cancel() public {
    require(phase == Phase.Open || phase == Phase.Paid);
    paid = 0;
    phase = Phase.Cancelled;
  }
}

/-- Its machine. -/
def order : Machine where
  var := "phase"
  enum := "Phase"
  external := ["pay", "ship", "cancel"]
  initial := ["Open"]
  facts := [⟨["Open"], spec!(paid == 0)⟩, ⟨["Paid", "Shipped"], spec!(paid == price)⟩,
    ⟨["Cancelled"], spec!(paid == 0)⟩]
  lines := [("pay", ⟨["Open"], "Paid"⟩), ("ship", ⟨["Paid"], "Shipped"⟩),
    ("cancel", ⟨["Open", "Paid"], "Cancelled"⟩)]

/-! ## Accepted -/

theorem order_accepted : order.Accepted Order := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := order.annotate Order

/-! ## The clauses -/

private abbrev E (S : Name) : SpecExpr := .field (.name "Phase") S
private abbrev now (Ss : List Name) : SpecExpr := .member .uint (.name "phase") (Ss.map E)
private abbrev was (Ss : List Name) : SpecExpr := .member .uint (.old (.name "phase")) (Ss.map E)

/-- The invariants: `phase` is a declared state, and the three facts. -/
example : Specified.inv = [now ["Open", "Paid", "Shipped", "Cancelled"],
    .imp (now ["Open"]) spec!(paid == 0),
    .imp (now ["Paid", "Shipped"]) spec!(paid == price),
    .imp (now ["Cancelled"]) spec!(paid == 0)] := rfl

/-- Each function ensures its transition, and nothing else. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    [("pay", [.binop .and (was ["Open"]) spec!(phase == Phase.Paid)]),
      ("ship", [.binop .and (was ["Paid"]) spec!(phase == Phase.Shipped)]),
      ("cancel", [.binop .and (was ["Open", "Paid"]) spec!(phase == Phase.Cancelled)])] := rfl

/-- The constructor ends in `Open`. -/
example : Specified.ctor.map (·.spec.ensures) = some [now ["Open"]] := rfl

/-! ## The obligations -/

theorem constructor_spec : ⊢ spec[Specified]{constructor} := by sol_prove
theorem pay_spec : ⊢ spec[Specified]{pay} := by sol_prove
theorem ship_spec : ⊢ spec[Specified]{ship} := by
  sol_prove
  all_goals (sol_leaf; sol_merge; sol_close)
theorem cancel_spec : ⊢ spec[Specified]{cancel} := by
  sol_prove
  all_goals (sol_leaf; sol_merge; sol_close)

/-! ## The final states -/

/-- `Shipped` and `Cancelled` are the final states: no transition line leaves them. -/
theorem final_states : (order.states Order).filter order.final = ["Shipped", "Cancelled"] := by
  decide

/-- A world in a final state is in no source state of a line. -/
theorem not_at_source {s : World Specified} {S S₀ : Name} (hS : S ∈ ["Shipped", "Cancelled"])
    (h₀ : S₀ ∈ ["Open", "Paid"]) (h : order.At s S) : ¬ order.At s S₀ := by
  intro h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS h₀
  rcases hS with rfl | rfl <;> rcases h₀ with rfl | rfl
  all_goals
    obtain ⟨φ, e, hφ⟩ := h
    obtain ⟨ψ, e', hψ⟩ := h'
    simp only [stateFml, Machine.here, Machine.state, order, SpecExpr.fml, SpecExpr.termPair,
      SpecExpr.term, SpecExpr.read, SpecExpr.path, SpecExpr.memPath] at e e'
    cases e
    cases e'
    have k := hφ.symm.trans hψ
    simp only [Tm.denote, Op0.denote] at k
    exact absurd k (by decide)

/-- **No move leaves a final state**: from one, `Moves` holds for no external function. -/
theorem no_moves {s t : World Specified} {S f : Name}
    (hS : S ∈ (order.states Order).filter order.final) (hf : f ∈ order.external)
    (h : order.At s S) : ¬ order.Moves f s t := by
  rw [final_states] at hS
  have lines : ∀ f ∈ order.external, order.linesOf f ≠ [] ∧
      ∀ l ∈ order.linesOf f, ∀ S₀ ∈ l.sources, S₀ ∈ ["Open", "Paid"] := by decide
  rintro (⟨l, hl, S₀, h₀, hs, -⟩ | ⟨none, -⟩)
  · exact not_at_source hS ((lines f hf).2 l hl S₀ h₀) h hs
  · exact (lines f hf).1 none

/-- The world with these values. -/
private abbrev world (phase price paid : Nat) : World Specified :=
  .ofState (Γ := []) (.ofStorage (.cons (.prim (uintOfNat phase)) (.cons (.prim (uintOfNat price))
    (.cons (.prim (uintOfNat paid)) .nil))))

/-- The states are inhabited, so the two theorems above are not vacuous: worlds in the source
and final states, and moves between them. -/
theorem moves_to_final : order.Moves "ship" (world 1 1 1) (world 2 1 1) ∧
    order.Moves "cancel" (world 1 1 1) (world 3 1 0) := by
  refine ⟨.inl ⟨⟨["Paid"], "Shipped"⟩, by decide, "Paid", by decide, ?_, ?_⟩,
    .inl ⟨⟨["Open", "Paid"], "Cancelled"⟩, by decide, "Paid", by decide, ?_, ?_⟩⟩
  all_goals
    refine ⟨_, by
      simp only [stateFml, Machine.here, Machine.state, order, SpecExpr.fml, SpecExpr.termPair,
        SpecExpr.term, SpecExpr.read, SpecExpr.path, SpecExpr.memPath]
      rfl, ?_⟩
    exact rfl

/-- `Order` without the machine, where each function ensures instead that its call did not
start in a final state. -/
def Closed : Contract := { Order with funs := Order.funs.map fun (f, d) =>
  (f, Machine.ensure (.unop .not (was ["Shipped", "Cancelled"])) d) }

/-! The bodies agree: a call that returns did not start in a final state. -/

theorem pay_closed : ⊢ spec[Closed]{pay} := by sol_prove
theorem ship_closed : ⊢ spec[Closed]{ship} := by sol_prove
theorem cancel_closed : ⊢ spec[Closed]{cancel} := by sol_auto

/-- `Order` where each function ensures `false`: refuting an obligation finds a call that returns. -/
def Never : Contract := { Order with funs := Order.funs.map fun (f, d) =>
  (f, Machine.ensure (.bool false) d) }

theorem pay_returns : ¬ (⊢ spec[Never]{pay}) := by sol_refute
theorem ship_returns : ¬ (⊢ spec[Never]{ship}) := by sol_refute
theorem cancel_returns : ¬ (⊢ spec[Never]{cancel}) := by sol_refute

/-! ## Controls -/

/-- A `cancel` that forgets to reset `paid`, and a `ship` that also ships from `Open`. -/
def Wrong : Contract := contract!{
  enum Phase { Open, Paid, Shipped, Cancelled }
  Phase phase;
  function ship() public {
    require(phase == Phase.Open || phase == Phase.Paid);
    phase = Phase.Shipped;
  }
  function cancel() public {
    require(phase == Phase.Open || phase == Phase.Paid);
    phase = Phase.Cancelled;
  }
}

/-- `Order` with `f` taken from `Wrong`. -/
def swap (f : Name) : Contract := { Order with funs := Order.funs.map fun (g, d) =>
  (g, if g == f then (lookupBy g Wrong.funs).getD d else d) }

/-- The storage of `swap f` with these values. -/
private abbrev stored {m : Machine} {f : Name} (phase price paid : Nat) :
    Storage (m.annotate (swap f)) :=
  .cons (.prim (uintOfNat phase)) (.cons (.prim (uintOfNat price))
    (.cons (.prim (uintOfNat paid)) .nil))

/-! ### A `cancel` that forgets to reset `paid` -/

/-- The translated contract. -/
def Forgetful : Contract := order.annotate (swap "cancel")

/-- The front end accepts it: only the obligation can object. -/
theorem forgetful_accepted : order.Accepted (swap "cancel") :=
  Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- `cancel()` from `phase = Paid`, `price = 1`, `paid = 1` ends in `Cancelled` with `paid = 1`. -/
theorem forgetful_cancel_refuted : ¬ (⊢ spec[Forgetful]{cancel}) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) []
    (.ofStorage (stored 1 1 1)) (by decide +kernel))

/--
info: ✗ cancel (certified):
  msg.sender = 0, msg.value = 0
  before: phase = 1; price = 1; paid = 1
  after: phase = 3; price = 1; paid = 1
  fails: invariant \in uint (phase; Phase.Cancelled) -> paid == 0
-/
#guard_msgs in #verify Forgetful.cancel

/-! ### A machine that allows shipping from `Open` -/

/-- `order` with `Open` among the sources of `ship`. -/
def loose : Machine := { order with lines := [("pay", ⟨["Open"], "Paid"⟩),
  ("ship", ⟨["Open", "Paid"], "Shipped"⟩), ("cancel", ⟨["Open", "Paid"], "Cancelled"⟩)] }

/-- `Order` with the clauses of `loose`. -/
def Loose : Contract := loose.annotate Order

theorem loose_accepted : loose.Accepted Order := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- Only the clause of `ship` differs from `Specified`. -/
example : Loose.inv = Specified.inv ∧ Loose.ctor = Specified.ctor ∧
    Loose.funs.filter (·.1 != "ship") = Specified.funs.filter (·.1 != "ship") :=
  ⟨rfl, rfl, rfl⟩

/-- The line alone does not break it: `Order`'s own `ship` still ships from `Paid` only. -/
theorem loose_ship_spec : ⊢ spec[Loose]{ship} := by
  sol_prove
  all_goals (sol_leaf; sol_merge; sol_close)

/-- The contract that uses the line: its `ship` accepts `Open`. -/
def Eager : Contract := loose.annotate (swap "ship")

theorem eager_accepted : loose.Accepted (swap "ship") := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- `ship()` from `phase = Open`, `price = 1`, `paid = 0` ends in `Shipped` with `paid ≠ price`. -/
theorem eager_ship_refuted : ¬ (⊢ spec[Eager]{ship}) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) []
    (.ofStorage (stored 0 1 0)) (by decide +kernel))

/--
info: ✗ ship (certified):
  msg.sender = 0, msg.value = 0
  before: phase = 0; price = 1; paid = 0
  after: phase = 2; price = 1; paid = 0
  fails: invariant \in uint (phase; Phase.Paid, Phase.Shipped) -> paid == price
-/
#guard_msgs in #verify Eager.ship

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.Order.order_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms order_accepted
/-- info: 'Solidity.Examples.MachineSpec.Order.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constructor_spec
/-- info: 'Solidity.Examples.MachineSpec.Order.pay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pay_spec
/-- info: 'Solidity.Examples.MachineSpec.Order.ship_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ship_spec
/-- info: 'Solidity.Examples.MachineSpec.Order.cancel_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_spec
/-- info: 'Solidity.Examples.MachineSpec.Order.final_states' depends on axioms: [propext] -/
#guard_msgs in #print axioms final_states
/-- info: 'Solidity.Examples.MachineSpec.Order.not_at_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_at_source
/-- info: 'Solidity.Examples.MachineSpec.Order.no_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_moves
/-- info: 'Solidity.Examples.MachineSpec.Order.pay_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pay_closed
/-- info: 'Solidity.Examples.MachineSpec.Order.ship_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ship_closed
/-- info: 'Solidity.Examples.MachineSpec.Order.cancel_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_closed
/-- info: 'Solidity.Examples.MachineSpec.Order.forgetful_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forgetful_accepted
/-- info: 'Solidity.Examples.MachineSpec.Order.forgetful_cancel_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms forgetful_cancel_refuted
/-- info: 'Solidity.Examples.MachineSpec.Order.loose_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loose_accepted
/-- info: 'Solidity.Examples.MachineSpec.Order.loose_ship_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loose_ship_spec
/-- info: 'Solidity.Examples.MachineSpec.Order.eager_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eager_accepted
/-- info: 'Solidity.Examples.MachineSpec.Order.eager_ship_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eager_ship_refuted
/-- info: 'Solidity.Examples.MachineSpec.Order.moves_to_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moves_to_final
/-- info: 'Solidity.Examples.MachineSpec.Order.pay_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pay_returns
/-- info: 'Solidity.Examples.MachineSpec.Order.ship_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ship_returns
/-- info: 'Solidity.Examples.MachineSpec.Order.cancel_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_returns

end Solidity.Examples.MachineSpec.Order
