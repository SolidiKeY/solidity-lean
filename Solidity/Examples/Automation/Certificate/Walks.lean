import Solidity.Automation.Certificate.Sound
import Solidity.Calculus.Notation

/-!
# Worked tactic examples checked by certificate

Two goals of `Examples/Tactics/Derive.lean`, each checked by the kernel
from its certificate (`Cert.check`, by `decide`): the walk `sol_derive?`
writes there for the branching program (15 rule applications), and
`sol_prove`'s storage write and read, its leaf closed by a witness.  A
certificate naming a rule `Stmt.step` does not fire, or with a leaf its
decider refutes, is rejected.
-/

namespace Solidity.Examples.Automation.Certificate.Walks

open Solidity Solidity.Automation.Certificate RuleName

local instance : InContract := ⟨StandardExample⟩

/-- The steps of `sol_derive?`'s walk for the branching program, in
pre-order; `split` and `update` swappable to show a wrong rule. -/
def ifWalk (r : RuleName) : List Step :=
  [allIntro, bind, update, unfold, bind, update, r,
    update, updIntro, updIntro, closeTrue, update, updIntro, updIntro, closeTrue].map .rule

/-- `∀ uint a; [ uint x = a + 1; if (x > 3) { total = 1; } else { total = 2; } ] true`. -/
def ifCert (r : RuleName) : Cert StandardExample where
  goal := cdl!{ ∀ uint a; [ uint x = a + 1; if (x > 3) { total = 1; } else { total = 2; }; ] true }
  steps := ifWalk r

theorem ifCert_check : (ifCert split).check = true := by decide

example : (ifWalk split).length = 15 := rfl

/-- `∀ uint a; [ uint x = a + 1; if (x > 3) { total = 1; } else { total = 2; } ] true`,
from its certificate alone. -/
example : Fml.Valid cdl!{ ∀ uint a; [ uint x = a + 1; if (x > 3) { total = 1; } else { total = 2; }; ] true } :=
  check_sound _ (ifCert split) ifCert_check

/-- A wrong rule application: `ifElseSplit` is a `split` rule, not an `update`. -/
example : (ifCert update).check = false := by decide

/-- The walk of a storage write and read, its leaf closed by `w`. -/
def readWalk (w : Witness) : List Step := [.rule update, .rule bind, .rule update, .closeHolds w]

/-- `[ alice.age = 10; uint y = alice.age; ] y == v`, `v` 10 or 11. -/
def readCert (v : Nat) (w : Witness) : Cert StandardExample where
  goal := cond (v == 10) cdl!{ [ alice.age = 10; uint y = alice.age; ] y == 10 }
    cdl!{ [ alice.age = 10; uint y = alice.age; ] y == 11 }
  steps := readWalk w

theorem readCert_check : (readCert 10 .scoped).check = true := by decide

/-- `[ alice.age = 10; uint y = alice.age; ] y == 10`, from its certificate. -/
example : Fml.Valid cdl!{ [ alice.age = 10; uint y = alice.age; ] y == 10 } :=
  check_sound _ (readCert 10 .scoped) readCert_check

/-- U03's reflected leaf checker closes the same leaf. -/
example : (readCert 10 .reflectAll).check = true := by decide

/-- A false leaf witness: the scoped closer does not prove `y == 11`. -/
example : (readCert 11 .scoped).check = false := by decide

/-- A misplaced leaf witness: the goal still has its program, which no
decider reads. -/
example : ({ readCert 10 .scoped with steps := [.closeHolds .scoped] }).check = false := by decide

/-- A rule list too long or too short is rejected: every entry is consumed. -/
example : (ifCert split |>.steps |>.dropLast |> fun s => ({ ifCert split with steps := s })).check
    = false := by decide

end Solidity.Examples.Automation.Certificate.Walks
