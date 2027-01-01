import Solidity.MachineSpec.Exact
import Solidity.MachineSpec.Lifetime
import Solidity.Calculus.Closers
import Solidity.Tools.Counterexample

/-!
# A breaker that trips and is reset: a machine with a cycle

`fail` counts failures and trips the breaker at the third, `probe` starts a test of a
tripped breaker, and `settle` ends the test: back to `Closed`, or to `Tripped` again. So
every phase is left by some transition, and no phase is final (`no_final`); one run from
deployment goes through all three and ends in the world it started in (`cycle`).

The machine states a fact of `Closed` and one of `Tripped`, and none of `Testing`. So
`settle(false)` may not rely on the count it finds, and writes it; without that write its
obligation is false, unless the fact also covers `Testing` (`relying_settle_refuted`,
`carried_settle`).
-/

namespace Solidity.Examples.MachineSpec.Breaker

open Solidity.MachineSpec Solidity.Lifetime Semantics
open scoped Scoped

/-- The contract; the limit is `3`. -/
def Breaker : Contract := contract!{
  enum Phase { Closed, Tripped, Testing }
  Phase phase;
  uint failures;
  function fail() public {
    require(phase == Phase.Closed);
    failures = failures + 1;
    if (failures >= 3) { phase = Phase.Tripped; }
  }
  function probe() public {
    require(phase == Phase.Tripped);
    phase = Phase.Testing;
  }
  function settle(bool ok) public {
    require(phase == Phase.Testing);
    if (ok) { failures = 0; phase = Phase.Closed; }
    else { failures = 3; phase = Phase.Tripped; }
  }
}

/-- Its machine. -/
def breaker : Machine where
  var := "phase"
  enum := "Phase"
  external := ["fail", "probe", "settle"]
  initial := ["Closed"]
  facts := [⟨["Closed"], spec!(failures < 3)⟩, ⟨["Tripped"], spec!(failures >= 3)⟩]
  lines := [("fail", ⟨["Closed"], "Closed"⟩), ("fail", ⟨["Closed"], "Tripped"⟩),
    ("probe", ⟨["Tripped"], "Testing"⟩),
    ("settle", ⟨["Testing"], "Closed"⟩), ("settle", ⟨["Testing"], "Tripped"⟩)]

/-! ## Accepted, and the clauses it adds -/

theorem breaker_accepted : breaker.Accepted Breaker := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := breaker.annotate Breaker

private abbrev E (S : Name) : SpecExpr := .field (.name "Phase") S

/-- `\old(phase) \in(S) && phase == T`. -/
private abbrev step (S T : Name) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "phase")) [E S]) (.binop .eqB (.name "phase") (E T))

/-- The invariants: `phase` is a declared state, and the two facts. -/
example : Breaker.inv = [] ∧ Specified.inv =
    [.member .uint (.name "phase") [E "Closed", E "Tripped", E "Testing"],
      .imp (.member .uint (.name "phase") [E "Closed"]) spec!(failures < 3),
      .imp (.member .uint (.name "phase") [E "Tripped"]) spec!(failures >= 3)] := ⟨rfl, rfl⟩

/-- Each function ensures one of its transitions. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    [("fail", [.binop .or (step "Closed" "Closed") (step "Closed" "Tripped")]),
      ("probe", [step "Tripped" "Testing"]),
      ("settle", [.binop .or (step "Testing" "Closed") (step "Testing" "Tripped")])] := rfl

/-- The implicit constructor is written out, and ends in `Closed`. -/
example : Breaker.ctor.isNone ∧ Specified.ctor.map (·.spec.ensures) =
    some [.member .uint (.name "phase") [E "Closed"]] := ⟨rfl, rfl⟩

/-! ## The obligations -/

/-- Deployment leaves `Closed` with no failure. -/
theorem spec_constructor : ⊨ᶠ spec[Specified]{constructor} := by sol_prove
/-- `fail()`: `Closed -> Closed` below the limit, `Closed -> Tripped` at it. -/
theorem spec_fail : ⊨ᶠ spec[Specified]{fail} := by sol_prove
/-- `probe()`: `Tripped -> Testing`. -/
theorem spec_probe : ⊨ᶠ spec[Specified]{probe} := by sol_prove
/-- `settle(ok)`: `Testing -> Closed` or `Testing -> Tripped`. -/
theorem spec_settle : ⊨ᶠ spec[Specified]{settle} := by sol_prove

/-! ## No phase is final -/

inductive Action where
  | fail | probe | settle (ok : Bool)

/-- The function an action calls. -/
def Action.name : Action → Name
  | .fail => "fail" | .probe => "probe" | .settle _ => "settle"

/-- Every external function of the translated contract, `settle` at both arguments. -/
def model : System Specified Unit Action where
  deploy := fun _ => sol[Specified]{ constructor(); }
  call
    | .fail => sol[Specified]{ fail(); }
    | .probe => sol[Specified]{ probe(); }
    | .settle true => sol[Specified]{ settle(true); }
    | .settle false => sol[Specified]{ settle(false); }

private def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }

/-- The world whose `phase` is the word `p`, after `n` failures. -/
private def world (p n : Nat) : World Specified :=
  ⟨.cons (.prim (uintOfNat p)) (.cons (.prim (uintOfNat n)) .nil), [(⟨1, rfl⟩, 0)],
    ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

private theorem deployed : model.Init (world 0 0) :=
  ⟨(), tx, { (world 0 0).observe with tx := tx }, trivial, rfl, rfl⟩

/-- A successful call, from a run that evaluates. -/
private theorem call {s t : World Specified} (a : Action) (h : s.accepts tx)
    (run : model.run s a tx = .ok t) : Step model s (.call a tx) t := .commit h trivial run

private theorem accepts (p n : Nat) : (world p n).accepts tx := ⟨rfl, Int.le_refl _,
  show (⟨1, rfl⟩ : PrimTy.uint.Denote) ≠ ⟨9, rfl⟩ by decide⟩

private theorem fail0 : Step model (world 0 0) (.call .fail tx) (world 0 1) :=
  call _ (accepts _ _) rfl
private theorem fail1 : Step model (world 0 1) (.call .fail tx) (world 0 2) :=
  call _ (accepts _ _) rfl
private theorem trip : Step model (world 0 2) (.call .fail tx) (world 1 3) :=
  call _ (accepts _ _) rfl
private theorem probe : Step model (world 1 3) (.call .probe tx) (world 2 3) :=
  call _ (accepts _ _) rfl
private theorem again : Step model (world 2 3) (.call (.settle false) tx) (world 1 3) :=
  call _ (accepts _ _) rfl
private theorem close : Step model (world 2 3) (.call (.settle true) tx) (world 0 0) :=
  call _ (accepts _ _) rfl

/-- From deployment, three failures trip the breaker, a failed test trips it again, and a
passed one closes it: the run ends in the world it started in. -/
theorem cycle : model.Init (world 0 0) ∧ Trace model (world 0 0)
    ([.fail, .fail, .fail, .probe, .settle false, .probe, .settle true].map (.call · tx))
    (world 0 0) :=
  ⟨deployed, .cons fail0 (.cons fail1 (.cons trip (.cons probe (.cons again (.cons probe
    (.cons close (.nil _)))))))⟩

/-- A reachable world in phase `S` is left by a successful call, along a line of the called
function, for another phase. -/
def Left (S : Name) : Prop :=
  ∃ s t a, Lifetime.Reachable model s ∧ Step model s (.call a tx) t ∧ breaker.At s S ∧
    ∃ l ∈ breaker.linesOf a.name, S ∈ l.sources ∧ l.target ≠ S ∧ breaker.At t l.target

/-- A phase that is left is not final: `Machine.final` reads the lines only, and the step
follows one. -/
theorem Left.not_final {S : Name} : Left S → breaker.final S = false := by
  rintro ⟨_, _, a, -, -, -, l, hl, hS, -⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
  simp only [Machine.final, Bool.not_eq_false', List.any_eq_true]
  exact ⟨p, (List.mem_filter.1 hp).1, List.contains_iff_mem.2 hS⟩

/-- `phase == Phase.S` compiles, and holds by evaluation. -/
local macro "at_phase" : tactic => `(tactic|
  (refine ⟨_, by
    simp only [stateFml, SpecExpr.fml, SpecExpr.termPair, SpecExpr.term, SpecExpr.read,
      SpecExpr.path, SpecExpr.memPath]
    rfl, ?_⟩
   exact rfl))

private theorem closed_at (n : Nat) : breaker.At (world 0 n) "Closed" :=
  show Sat _ spec!(phase == Phase.Closed) by at_phase
private theorem tripped_at (n : Nat) : breaker.At (world 1 n) "Tripped" :=
  show Sat _ spec!(phase == Phase.Tripped) by at_phase
private theorem testing_at (n : Nat) : breaker.At (world 2 n) "Testing" :=
  show Sat _ spec!(phase == Phase.Testing) by at_phase

private theorem two : Lifetime.Reachable model (world 0 2) :=
  .step (.step (.init deployed) fail0) fail1

/-- A step of the run `cycle` leaves each phase: its third, fourth and seventh. -/
theorem left : ∀ S ∈ breaker.states Breaker, Left S := by
  intro S hS
  have hS : S ∈ ["Closed", "Tripped", "Testing"] := hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact ⟨_, _, .fail, two, trip, closed_at _, ⟨["Closed"], "Tripped"⟩, by decide,
      by decide, by decide, tripped_at _⟩
  · exact ⟨_, _, .probe, two.step trip, probe, tripped_at _, ⟨["Tripped"], "Testing"⟩,
      by decide, by decide, by decide, testing_at _⟩
  · exact ⟨_, _, .settle true, (two.step trip).step probe, close, testing_at _,
      ⟨["Testing"], "Closed"⟩, by decide, by decide, by decide, closed_at _⟩

/-- **No phase is final.** -/
theorem no_final : ∀ S ∈ breaker.states Breaker, breaker.final S = false :=
  fun S hS => (left S hS).not_final

/-! ## Controls

Two mistakes the front end accepts. Each makes `settle`'s obligation false: a state in
`Testing` refutes it. -/

/-- `Breaker` with the `settle` of `D`. -/
private def withSettle (D : Contract) : Contract :=
  { Breaker with funs := Breaker.funs.map fun (f, d) => (f, (lookupBy f D.funs).getD d) }

/-- The storage with `phase` at `Testing`, after `n` failures. -/
private abbrev testing (n : Nat) : Storage Breaker :=
  .cons (.prim (uintOfNat 2)) (.cons (.prim (uintOfNat n)) .nil)

/-- A passed test closes the breaker and keeps the count. -/
def Unreset : Contract := withSettle contract!{
  enum Phase { Closed, Tripped, Testing }
  Phase phase;
  uint failures;
  function settle(bool ok) public {
    require(phase == Phase.Testing);
    if (ok) { phase = Phase.Closed; } else { failures = 3; phase = Phase.Tripped; }
  }
}

theorem unreset_accepted : breaker.Accepted Unreset := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def UnresetSpecified : Contract := breaker.annotate Unreset

/-- `settle(true)` after three failures ends in `Closed` with `failures == 3`, against
the fact of `Closed`. -/
theorem unreset_settle_refuted : ¬ (⊨ᶠ spec[UnresetSpecified]{settle}) := by
  refine Fml.not_valid_of_eval3Peel (C := UnresetSpecified) (dom := Tools.poolDom [])
    [(.user "ok", .bool true)] (.ofStorage (testing 3)) ?_
  decide +kernel

/-- The machine without the edge from `Testing` back to `Tripped`. -/
def oneWay : Machine := { breaker with
  lines := breaker.lines.filter (· != ("settle", ⟨["Testing"], "Tripped"⟩)) }

example : oneWay.linesOf "settle" = [⟨["Testing"], "Closed"⟩] := by decide

theorem oneWay_accepted : oneWay.Accepted Breaker := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def OneWaySpecified : Contract := oneWay.annotate Breaker

/-- `settle(false)` ends in `Tripped`, where no line of `settle` leads. -/
theorem oneWay_settle_refuted : ¬ (⊨ᶠ spec[OneWaySpecified]{settle}) := by
  refine Fml.not_valid_of_eval3Peel (C := OneWaySpecified) (dom := Tools.poolDom [])
    [(.user "ok", .bool false)] (.ofStorage (testing 3)) ?_
  decide +kernel

/-! ### The phase without a fact

With the machine as it is, `settle(false)` has to write the count. A `settle` that relies on
it needs the second fact in `Testing` too. -/

/-- A failed test trips the breaker again and leaves the count as it finds it. -/
def Relying : Contract := withSettle contract!{
  enum Phase { Closed, Tripped, Testing }
  Phase phase;
  uint failures;
  function settle(bool ok) public {
    require(phase == Phase.Testing);
    if (ok) { failures = 0; phase = Phase.Closed; } else { phase = Phase.Tripped; }
  }
}

/-- The translated contract. -/
def RelyingSpecified : Contract := breaker.annotate Relying

example : breaker.Accepted Relying := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- No fact of `Testing` excludes a count of `0` there, and `settle(false)` takes it to
`Tripped`. -/
theorem relying_settle_refuted : ¬ (⊨ᶠ spec[RelyingSpecified]{settle}) := by
  refine Fml.not_valid_of_eval3Peel (C := RelyingSpecified) (dom := Tools.poolDom [])
    [(.user "ok", .bool false)] (.ofStorage (testing 0)) ?_
  decide +kernel

/-- The machine whose second fact also covers `Testing`. -/
def carried : Machine := { breaker with
  facts := [⟨["Closed"], spec!(failures < 3)⟩, ⟨["Tripped", "Testing"], spec!(failures >= 3)⟩] }

/-- The translated contract. -/
def CarriedSpecified : Contract := carried.annotate Relying

example : carried.Accepted Relying := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- `probe` hands the fact on to `Testing`. -/
theorem carried_probe : ⊨ᶠ spec[CarriedSpecified]{probe} := by
  sol_prove
  all_goals (sol_leaf; sol_close)
/-- `settle(false)` takes it back to `Tripped`. -/
theorem carried_settle : ⊨ᶠ spec[CarriedSpecified]{settle} := by
  sol_prove
  all_goals (sol_leaf; sol_close)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.Breaker.breaker_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms breaker_accepted
/-- info: 'Solidity.Examples.MachineSpec.Breaker.spec_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_constructor
/-- info: 'Solidity.Examples.MachineSpec.Breaker.spec_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_fail
/-- info: 'Solidity.Examples.MachineSpec.Breaker.spec_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_probe
/-- info: 'Solidity.Examples.MachineSpec.Breaker.spec_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_settle
/-- info: 'Solidity.Examples.MachineSpec.Breaker.cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cycle
/-- info: 'Solidity.Examples.MachineSpec.Breaker.left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms left
/-- info: 'Solidity.Examples.MachineSpec.Breaker.no_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_final
/-- info: 'Solidity.Examples.MachineSpec.Breaker.unreset_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unreset_accepted
/-- info: 'Solidity.Examples.MachineSpec.Breaker.unreset_settle_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unreset_settle_refuted
/-- info: 'Solidity.Examples.MachineSpec.Breaker.oneWay_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oneWay_accepted
/-- info: 'Solidity.Examples.MachineSpec.Breaker.oneWay_settle_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oneWay_settle_refuted
/-- info: 'Solidity.Examples.MachineSpec.Breaker.relying_settle_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms relying_settle_refuted
/-- info: 'Solidity.Examples.MachineSpec.Breaker.carried_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carried_probe
/-- info: 'Solidity.Examples.MachineSpec.Breaker.carried_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carried_settle

end Solidity.Examples.MachineSpec.Breaker
