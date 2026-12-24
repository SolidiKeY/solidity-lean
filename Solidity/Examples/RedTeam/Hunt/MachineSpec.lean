import Solidity.MachineSpec.Exact
import Solidity.MachineSpec.Lifetime
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Machine-specification hunt: a public function the machine leaves out

**Claim.** `Solidity/MachineSpec/Basic.lean:42`: `external` is "the public and external functions
of the contract", so the lines are all the moves, and a state is final when no line leaves it (`:61`).

**Culprit.** `Machine.Accepted` checks that each listed function is declared (`declared`,
`Basic.lean:144`), not that each public function is listed. A function left out gets no clause, and
no obligation is asked of it. The header there says that `external` is an input, read off the
source, because a contract keeps no visibility: a wrong list breaks a documented assumption, and
this is a missing check of an input. But a declaration can carry its visibility
(`FunDecl.sourceDecl`, which `Solidity/Frontend/Import.lean:284` copies), and the translation does
not read it.

**Witness.** `gate` leaves out the public `reopen`. The translation accepts it (`translated`),
although `Gate` records `reopen` as an ABI entry (`omitted`); `Gate` stamps this identity by hand,
in place of an import. The obligations asked for, `spec[…]` of the constructor and of `close`, are
valid (`spec_constructor`, `spec_close`), and `Closed` is final (`claimed_final`). Yet from a
reachable world in `Closed`, `reopen();` commits to `Open`, which is no move of the machine
(`escapes`).

**Not refuted.** `Solidity.Goals.machineLifetime` keeps its premise `Interface`, which asks for a
model that calls exactly the listed functions: `model`, with its action named `reopen`, does not
meet it (`interface_refuses`). That premise compares the model with `external`, not with the
contract. In the one control with such a function listed and given no line, its obligation is
refuted: `spec_reopen_refuted` in `Examples/MachineSpec/PiggyBankProofs.lean`.

**Suggested fix.** Refuse in `Machine.errors` a function that is not listed and whose `sourceDecl`
is an external entry, `receive` or `fallback`; for a contract without source identities, report the
functions that are not listed.

The hunt stops at this finding, as its plan step asks: the other five points (a value outside the
phases, the initial phase, a false fact, a final phase that is left by a listed function, an
inherited or internal writer) are not attacked here.
-/

namespace Solidity.HuntMachineSpec

open Solidity.MachineSpec Solidity.Lifetime

/-- `reopen` is public and leaves `Closed`. -/
def Written : Contract := contract!{
  enum Phase { Open, Closed }
  Phase phase;
  constructor() { phase = Phase.Open; }
  function close() public { require(phase == Phase.Open); phase = Phase.Closed; }
  function reopen() public { phase = Phase.Open; }
}

/-- `Written`, each function stamped by hand with the source identity of a public ABI entry. -/
def Gate : Contract := { Written with
  funs := Written.funs.map fun (f, d) => (f, { d with
    sourceDecl := some { name := f, callable := .abi .publicFn .selected none } }) }

/-- The machine without `reopen`: `Open -> Closed`, and nothing leaves `Closed`. -/
def gate : Machine where
  var := "phase"
  enum := "Phase"
  external := ["close"]
  initial := ["Open"]
  lines := [("close", ⟨["Open"], "Closed"⟩)]

/-- The contract with the machine's clauses. -/
def Claimed : Contract := gate.annotate Gate

/-- Actual: the front end accepts the machine. -/
theorem translated : gate.translate Gate = .ok Claimed :=
  Machine.translate_eq_ok_iff.2 ⟨Machine.errors_eq_nil_iff.1 (by decide +kernel), rfl⟩

/-- Expected: a refusal, since the contract itself records the ABI entry left out. -/
theorem omitted : (Gate.funs.filter fun (f, d) =>
    d.sourceDecl.any (·.externalEntry) && !gate.external.contains f).map (·.1) = ["reopen"] := by
  decide +kernel

/-- Actual: no line leaves `Closed`. -/
theorem claimed_final : gate.final "Closed" = true := by decide +kernel

/-! The obligations of the constructor and of every function in `external`. -/

theorem spec_constructor : ⊨ᶠ spec[Claimed]{constructor} := by sol_prove
theorem spec_close : ⊨ᶠ spec[Claimed]{close} := by sol_prove

inductive Action where | close | reopen

/-- Both public functions. -/
def model : System Claimed Unit Action where
  deploy := fun _ => sol[Claimed]{ constructor(); }
  call
    | .close => sol[Claimed]{ close(); }
    | .reopen => sol[Claimed]{ reopen(); }

def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }

/-- The world with `phase = n`. -/
def world (n : PrimTy.uint.Denote) : World Claimed :=
  ⟨.cons (.prim n) .nil, [(⟨1, rfl⟩, 0)], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

/-- Deployment, then `close();`. -/
theorem closed_reachable : Lifetime.Reachable model (world ⟨1, rfl⟩) :=
  .step (.init ⟨(), tx, { (world ⟨0, rfl⟩).observe with tx := tx }, trivial, rfl, rfl⟩)
    (.commit (a := .close) (tx := tx) ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl)

/-- `reopen();` commits. -/
theorem reopens : Step model (world ⟨1, rfl⟩) (.call .reopen tx) (world ⟨0, rfl⟩) :=
  .commit ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl

/-- The world `world n` is in the state `S` exactly when `n` is the number of `S`. -/
theorem at_iff (n : PrimTy.uint.Denote) (S : Name) :
    gate.At (world n) S ↔ S = "Open" ∧ n.1 = 0 ∨ S = "Closed" ∧ n.1 = 1 := by
  have h1 : Semantics.lookupBy "Phase" Claimed.enums = some ["Open", "Closed"] := by decide +kernel
  have h2 : Claimed.rootType "Phase" = none := by decide +kernel
  have h3 : Claimed.rootType "phase" = some (.prim .uint) := by decide +kernel
  simp only [Machine.At, Sat, stateFml, Machine.here, Machine.state, gate, SpecExpr.fml,
    SpecExpr.term, SpecExpr.termPair, SpecExpr.read, SpecExpr.path, SpecExpr.memPath,
    Semantics.lookupBy, h1, h2, h3]
  by_cases ho : S = "Open"
  · subst ho
    constructor
    · rintro ⟨φ, h, hs⟩
      cases h
      exact .inl ⟨rfl, congrArg Subtype.val (Option.some.inj hs)⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact ⟨_, rfl, congrArg some (Subtype.ext h)⟩
      · exact absurd h (by decide)
  by_cases hc : S = "Closed"
  · subst hc
    constructor
    · rintro ⟨φ, h, hs⟩
      cases h
      exact .inr ⟨rfl, congrArg Subtype.val (Option.some.inj hs)⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h (by decide)
      · exact ⟨_, rfl, congrArg some (Subtype.ext h)⟩
  · have hi : ["Open", "Closed"].findIdx? (· == S) = none := by
      simp [Ne.symm ho, Ne.symm hc]
    simp only [hi, ho, hc, false_and, or_false, iff_false]
    rintro ⟨φ, h, _⟩
    cases h

/-- The machine has no such move. -/
theorem not_moves : ¬ gate.Moves "reopen" (world ⟨1, rfl⟩) (world ⟨0, rfl⟩) := by
  rintro (⟨l, hl, _⟩ | ⟨_, S, hs, ht⟩)
  · exact absurd hl (by simp [Machine.linesOf, gate])
  · rcases (at_iff _ _).1 hs with ⟨_, h⟩ | ⟨rfl, _⟩
    · exact absurd h (by decide)
    · exact absurd ((at_iff _ _).1 ht) (by decide)

/-- **The false claim**: a reachable world in the final state `Closed`, a committed call that leaves
it for `Open`, and no move of the machine. -/
theorem escapes : ∃ s t, Lifetime.Reachable model s ∧ gate.At s "Closed" ∧
    Step model s (.call .reopen tx) t ∧ gate.At t "Open" ∧ ¬ gate.At t "Closed" ∧
    ¬ gate.Moves "reopen" s t :=
  ⟨_, _, closed_reachable, (at_iff _ _).2 (.inr ⟨rfl, rfl⟩), reopens,
    (at_iff _ _).2 (.inl ⟨rfl, rfl⟩), fun h => absurd ((at_iff _ _).1 h) (by decide), not_moves⟩

/-- The premise of `Solidity.Goals.machineLifetime` that fails for `model`. -/
theorem interface_refuses (fn : Action → Name) (h : fn .reopen = "reopen") :
    ¬ Interface model gate.external fn := fun hi =>
  absurd ((hi.lists "reopen").2 ⟨.reopen, h⟩) (by decide)

/-- info: 'Solidity.HuntMachineSpec.translated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms translated
/-- info: 'Solidity.HuntMachineSpec.omitted' depends on axioms: [propext] -/
#guard_msgs in #print axioms omitted
/-- info: 'Solidity.HuntMachineSpec.claimed_final' does not depend on any axioms -/
#guard_msgs in #print axioms claimed_final
/-- info: 'Solidity.HuntMachineSpec.spec_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_constructor
/-- info: 'Solidity.HuntMachineSpec.spec_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_close
/-- info: 'Solidity.HuntMachineSpec.escapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escapes
/-- info: 'Solidity.HuntMachineSpec.interface_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interface_refuses

end Solidity.HuntMachineSpec
