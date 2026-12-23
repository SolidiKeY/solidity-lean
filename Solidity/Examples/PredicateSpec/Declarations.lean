import Solidity.PredicateSpec.Accepted
import Solidity.Calculus.Spec

/-!
# Predicates declared, translated and refused

A bank whose `requires`, `ensures` and `invariant` share a predicate, with a
two-state one.  Each formula is the one today's notation reads.
-/

namespace Solidity.Examples.PredicateSpec

open Solidity.PredicateSpec Solidity.SpecPred

def Bank : Contract := contract!{
  uint total;
  uint cap;
}

local instance : InContract := ⟨Bank⟩

/-- `predicate capped(uint n) { n <= cap }` -/
def capped : PredDecl := { name := "capped", params := [("n", .uint)], body := .expr (spec!(n <= cap)) }

/-- `predicate open(uint n) { capped(total + n) && 0 < n }` -/
def isOpen : PredDecl :=
  { name := "open", params := [("n", .uint)]
    body := .and (.call "capped" [spec!(total + n)]) (.expr (spec!(uint(0) < n))) }

/-- `twostate predicate grew(uint n) { total == \old(total) + n }` -/
def grew : PredDecl :=
  { name := "grew", params := [("n", .uint)], kind := .two
    body := .expr (spec!(total == \old(total) + n)) }

/-- `isOpen` comes before the predicate it calls. -/
def bank : List PredDecl := [isOpen, capped, grew]

/-- What an `invariant`, a `requires` and an `ensures` of
`f(uint amount) returns (uint)` read, and where. -/
def inv : SpecCtx Bank := { storage := .storage, ensures := false, locals := [], result := none }
def pre : SpecCtx Bank := { inv with locals := [("amount", .uint)] }
def post : SpecCtx Bank := { pre with ensures := true, result := some .uint }
def args : NCtx := [(.user "amount", .val .uint)]
def ends : NCtx := (.user "result", .val .uint) :: Kind.scope .two args

def core (ds : List PredDecl) (sc : SpecCtx Bank) (Γ : NCtx) (φ : Clause) : Except String (Fml Bank Γ.ctx) :=
  (do let E ← translate Bank ds; let ψ ← φ.form E sc Γ; .ok ψ.toFml).mapError SpecError.text

/-- The core formula of a clause, computed here. -/
local syntax "core!(" term ", " term ", " term ")" : term
open Lean Elab Term in
elab_rules : term
  | `(core!($sc, $Γ, $φ)) => do
    elabAgainst (← `(Bank)) fun q => `((core bank $sc $Γ $φ).map (Fml.quote $q))

/-- `invariant capped(total);` -/
example : core!(inv, [], .call "capped" [spec!(total)]) =
    cdlIn![]{ find(storage, total) <= find(storage, cap) } := rfl

/-- `requires capped(amount);` -/
example : core!(pre, args, .call "capped" [spec!(amount)]) =
    cdlIn![uint amount]{ amount <= find(storage, cap) } := rfl

/-- `requires open(amount);`, a call in a body. -/
example : core!(pre, args, .call "open" [spec!(amount)]) =
    cdlIn![uint amount]{ find(storage, total) + amount <= find(storage, cap) ∧ 0 < amount } := rfl

/-- `ensures capped(\result) && grew(amount);` -/
example : core!(post, ends, .and (.call "capped" [spec!(\result)]) (.call "grew" [spec!(amount)])) =
    cdlIn![uint amount, old, oldNet, uint result]{
      result <= find(storage, cap) ∧ find(storage, total) = find(old, total) + amount } := rfl

/-- Two predicates that call each other. -/
def even : PredDecl := { name := "even", params := [("n", .uint)], body := .call "odd" [spec!(n - 1)] }
def odd : PredDecl := { name := "odd", params := [("n", .uint)], body := .not (.call "even" [spec!(n)]) }

def refused (ds : List PredDecl) (sc : SpecCtx Bank) (Γ : NCtx) (φ : Clause) : String :=
  match core ds sc Γ φ with
  | .ok _ => "accepted"
  | .error e => e

/--
info: unknown predicate caped
in predicate open: unknown predicate capped
predicate capped is declared twice
in predicate capped: the name n is already used or reserved
predicate capped takes 1 argument(s), not 2
argument n of predicate capped: a bool where a uint is expected
argument n of predicate capped: unknown name amout
recursive predicate: loop calls loop
recursive predicate: odd calls even calls odd
two-state predicate grew is called where there is only one state
in predicate late: two-state predicate grew is called where there is only one state
-/
#guard_msgs in
#eval IO.println <| "\n".intercalate [
  refused bank pre args (.call "caped" [spec!(amount)]),
  refused [isOpen] pre args (.expr (spec!(true))),
  refused (bank ++ [capped]) pre args (.expr (spec!(true))),
  refused [{ capped with params := [("n", .uint), ("n", .uint)] }] pre args (.expr (spec!(true))),
  refused bank pre args (.call "capped" [spec!(amount), spec!(1)]),
  refused bank pre args (.call "capped" [spec!(true)]),
  refused bank pre args (.call "capped" [spec!(amout)]),
  refused [{ name := "loop", params := [], body := .call "loop" [] }] pre args (.expr (spec!(true))),
  -- `user` calls into the cycle and is not on it
  refused [{ name := "user", params := [], body := .call "odd" [spec!(1)] }, even, odd] pre args
    (.expr (spec!(true))),
  refused bank pre args (.call "grew" [spec!(amount)]),
  refused [grew, { name := "late", params := [], body := .call "grew" [spec!(1)] }] pre args
    (.expr (spec!(true)))]

/-- info: 'Solidity.PredicateSpec.call_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_ok
/-- info: 'Solidity.PredicateSpec.accepted_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted_body
/-- info: 'Solidity.PredicateSpec.accepted_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted_call
/-- info: 'Solidity.PredicateSpec.accepted_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted_acyclic

end Solidity.Examples.PredicateSpec
