import Solidity.MachineSpec.Exact
import Solidity.Examples.Benchmark.Purchase

/-!
# Purchase as a state machine

The port `Examples/Benchmark/Purchase.lean` with its states as clause data, the
obligations of the generated clauses, and which of the port's state clauses they imply.

The port writes no clause in the contract: its specifications are theorems. It
has no invariant, so no fact that holds in a state, and the machine has no `in`
line: its one invariant is that `state` is a `State`. Its constructor is marked `skip;` and so has no obligation; `Base` clears that mark.
-/

namespace Solidity.Examples.MachineSpec.Purchase

open Solidity.MachineSpec
open scoped Scoped

/-- The port. -/
abbrev Port : Contract := Benchmark.Purchase.Purchase

/-- The port with the constructor's `skip` mark cleared. -/
def Base : Contract :=
  { Port with ctor := Port.ctor.map fun d => { d with spec := { d.spec with skip := false } } }

/-- There is no hand-written clause to remove. -/
example : (Port.inv.length, (Port.funs.map (·.2) ++ Port.ctor.toList).map fun d =>
    (d.spec.requires.length, d.spec.ensures.length, d.spec.assignable.isSome)) =
    (0, List.replicate 5 (0, 0, false)) := rfl

/-- Its machine: `State` starts at `Created`, its first member. -/
def purchase : Machine where
  var := "state"
  enum := "State"
  external := ["abort", "confirmPurchase", "confirmReceived", "refundSeller"]
  initial := ["Created"]
  lines := [("abort", ⟨["Created"], "Inactive"⟩), ("confirmPurchase", ⟨["Created"], "Locked"⟩),
    ("confirmReceived", ⟨["Locked"], "Release"⟩), ("refundSeller", ⟨["Release"], "Inactive"⟩)]

/-! ## Accepted -/

/-- The front end accepts the machine. -/
theorem purchase_accepted : purchase.Accepted Base := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := purchase.annotate Base

/-- `Inactive` is the only final state. -/
example : (purchase.states Base).filter purchase.final = ["Inactive"] := by decide

/-- Without `confirmPurchase`'s line nothing ends in `Locked`. -/
def unlocked : Machine :=
  { purchase with lines := purchase.lines.filter (·.1 != "confirmPurchase") }

/-- info: Except.error "state Locked is never reached: no transition or constructor ends in it" -/
#guard_msgs in #eval (unlocked.translate Base).map fun _ => ()

/-- It is refused: `Locked` is unreachable. -/
theorem unlocked_refused : ¬ unlocked.Accepted Base := fun h =>
  absurd (h.reached "Locked" (by decide)) (by decide)

/-! ## The clauses -/

private abbrev E (S : Name) : SpecExpr := .field (.name "State") S

/-- `\old(state) \in(S) && state == T`. -/
private abbrev step (S T : Name) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "state")) [E S]) (.binop .eqB (.name "state") (E T))

/-- No fact: the one invariant lists the states. -/
example : Specified.inv =
    [.member .uint (.name "state") [E "Created", E "Locked", E "Release", E "Inactive"]] := rfl

/-- Each function's `ensures` is its transition, and nothing else. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    [("abort", [step "Created" "Inactive"]), ("confirmPurchase", [step "Created" "Locked"]),
      ("confirmReceived", [step "Locked" "Release"]),
      ("refundSeller", [step "Release" "Inactive"])] := rfl

/-- The constructor ends in `Created`. -/
example : Specified.ctor.map (·.spec.ensures) = some [.member .uint (.name "state") [E "Created"]] := rfl

/-! ## The obligations -/

-- over the port itself the constructor's is refused: the mark `skip`
/-- info: some "constructor is marked `skip`: it has no obligation" -/
#guard_msgs in
#eval match specObligation (purchase.annotate Port) "constructor" with
  | .ok _ => none
  | .error e => some e

/-- The constructor leaves `state` at `State.Created`. -/
theorem constructor_spec : ⊢ spec[Specified]{constructor} := by
  sol_prove

/-- `abort()`: `Created -> Inactive`. -/
theorem abort_spec : ⊢ spec[Specified]{abort} := by
  sol_prove

/-- `confirmPurchase()`: `Created -> Locked`. -/
theorem confirmPurchase_spec : ⊢ spec[Specified]{confirmPurchase} := by
  sol_prove
  -- merged first, the leaf has fewer updates for `sol_close` to read
  all_goals (sol_leaf; sol_merge; sol_close)

/-- `confirmReceived()`: `Locked -> Release`. -/
theorem confirmReceived_spec : ⊢ spec[Specified]{confirmReceived} := by
  sol_prove

/-- `refundSeller()`: `Release -> Inactive`. -/
theorem refundSeller_spec : ⊢ spec[Specified]{refundSeller} := by
  sol_prove

/-! ## Against the hand-written specifications

Of the state, the port's theorem of each function assumes `state == S` before the
call and ensures `state == T` after it. The generated clause implies the second,
and `\old(state) == S` in place of the first: a call that returns began in `S`.
The clauses are compared one by one; the port's theorems are not derived. Their
premises on `msgSender` and `msgValue` say nothing of the state, and the
obligations above do without them. -/

/-- The clause `e` as an `ensures` is compiled, with `\old`'s snapshot in scope
(which the constructor's clause does not read). -/
def post (e : SpecExpr) : Except String (Fml Specified [.old]) := do
  let φ ← e.fml Specified { storage := .storage, ensures := true, locals := [], result := none }
  φ [(oldVar, .old)]

/-- Both clauses compile, and `hand` holds wherever `e` does. -/
def Implies (e hand : SpecExpr) : Prop :=
  ∃ φ ψ, post e = .ok φ ∧ post hand = .ok ψ ∧ ∀ σ, holds σ φ → holds σ ψ

/-- Compile a clause given by its constructors. -/
local macro "compile_clause" : tactic => `(tactic|
  (simp only [post, SpecExpr.fml, SpecExpr.termPair, SpecExpr.term, SpecExpr.read, SpecExpr.path,
    SpecExpr.memPath, List.mapM_cons, List.mapM_nil]; rfl))

/-- `hand` is the clause's `state == T`, or its `\old(state) \in(S)`. -/
local macro "implied" : tactic => `(tactic|
  (refine ⟨_, _, by compile_clause, by compile_clause, ?_⟩
   first
     | exact fun _ h => h.2
     | exact fun _ h => Classical.byContradiction fun n => h.1 ⟨n, fun k => k trivial⟩))

/-- `abort()`'s `state == State.Inactive`. -/
theorem abort_post : Implies (purchase.callClause "abort") (spec!(state == State.Inactive)) :=
  show Implies (step "Created" "Inactive") _ by implied

/-- `abort()`'s premise `state == State.Created`. -/
theorem abort_pre : Implies (purchase.callClause "abort") (spec!(\old(state) == State.Created)) :=
  show Implies (step "Created" "Inactive") _ by implied

/-- `confirmPurchase()`'s `state == State.Locked`. -/
theorem confirmPurchase_post :
    Implies (purchase.callClause "confirmPurchase") (spec!(state == State.Locked)) :=
  show Implies (step "Created" "Locked") _ by implied

/-- `confirmPurchase()`'s premise `state == State.Created`. -/
theorem confirmPurchase_pre :
    Implies (purchase.callClause "confirmPurchase") (spec!(\old(state) == State.Created)) :=
  show Implies (step "Created" "Locked") _ by implied

/-- `confirmReceived()`'s `state == State.Release`. -/
theorem confirmReceived_post :
    Implies (purchase.callClause "confirmReceived") (spec!(state == State.Release)) :=
  show Implies (step "Locked" "Release") _ by implied

/-- `confirmReceived()`'s premise `state == State.Locked`. -/
theorem confirmReceived_pre :
    Implies (purchase.callClause "confirmReceived") (spec!(\old(state) == State.Locked)) :=
  show Implies (step "Locked" "Release") _ by implied

/-- `refundSeller()`'s `state == State.Inactive`. -/
theorem refundSeller_post :
    Implies (purchase.callClause "refundSeller") (spec!(state == State.Inactive)) :=
  show Implies (step "Release" "Inactive") _ by implied

/-- `refundSeller()`'s premise `state == State.Release`. -/
theorem refundSeller_pre :
    Implies (purchase.callClause "refundSeller") (spec!(\old(state) == State.Release)) :=
  show Implies (step "Release" "Inactive") _ by implied

/-! ### Not implied

What the port ensures of `buyer`, `seller` and `value` the machine cannot say:
it needs an ordinary `ensures`, and until then stays in the port's theorems. -/

private theorem not_implies {e hand : SpecExpr} {φ ψ : Fml Specified [.old]} (hφ : post e = .ok φ)
    (hψ : post hand = .ok ψ) (σ : State Specified [.old]) (h : holds σ φ) (n : ¬ holds σ ψ) :
    ¬ Implies e hand := by
  rintro ⟨_, _, h₁, h₂, H⟩
  cases hφ.symm.trans h₁
  cases hψ.symm.trans h₂
  exact n (H σ h)

/-- Before: every variable `0`, so `Created`. -/
private def before : Storage Specified := Storage.init Specified

/-- `state` is `s`, `msgSender` is `5`, `msgValue` is `1`, the rest `0`. -/
private def after (s : Nat) : State Specified [.old] where
  storage := .cons (.prim (uintOfNat 0)) (.cons (.prim (uintOfNat 0)) (.cons (.prim (uintOfNat 0))
    (.cons (.prim (uintOfNat 5)) (.cons (.prim (uintOfNat 1)) (.cons (.prim (uintOfNat 0))
      (.cons (.prim (uintOfNat s)) .nil))))))
  H := []
  heap := Heap.empty
  env := (before, ())

/-- `confirmPurchase()`'s `buyer == msgSender`. -/
theorem confirmPurchase_buyer_kept :
    ¬ Implies (purchase.callClause "confirmPurchase") (spec!(buyer == msgSender)) :=
  show ¬ Implies (step "Created" "Locked") _ from
    not_implies (by compile_clause) (by compile_clause) (after 1)
      (by exact ⟨fun h => h.1 rfl, rfl⟩) (by exact fun h => nomatch h)

private theorem initial_kept {hand : SpecExpr} {ψ : Fml Specified [.old]} (hψ : post hand = .ok ψ)
    (n : ¬ holds (after 0) ψ) : ¬ Implies purchase.initialClause hand :=
  show ¬ Implies (.member .uint (.name "state") [E "Created"]) _ from
    not_implies (by compile_clause) hψ (after 0) (by exact fun h => h.1 rfl) n

/-- The constructor's `seller == msgSender`. -/
theorem constructor_seller_kept : ¬ Implies purchase.initialClause (spec!(seller == msgSender)) :=
  initial_kept (by compile_clause) (by exact fun h => nomatch h)

/-- The constructor's `value + value == msgValue`. -/
theorem constructor_value_kept :
    ¬ Implies purchase.initialClause (spec!(value + value == msgValue)) :=
  initial_kept (by compile_clause) (by exact fun h => nomatch h)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.Purchase.purchase_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms purchase_accepted

/-- info: 'Solidity.Examples.MachineSpec.Purchase.unlocked_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms unlocked_refused

/-- info: 'Solidity.Examples.MachineSpec.Purchase.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constructor_spec

/-- info: 'Solidity.Examples.MachineSpec.Purchase.abort_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abort_spec

/-- info: 'Solidity.Examples.MachineSpec.Purchase.confirmPurchase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmPurchase_spec

/-- info: 'Solidity.Examples.MachineSpec.Purchase.confirmReceived_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmReceived_spec

/-- info: 'Solidity.Examples.MachineSpec.Purchase.refundSeller_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refundSeller_spec

/-- info: 'Solidity.Examples.MachineSpec.Purchase.abort_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abort_post

/-- info: 'Solidity.Examples.MachineSpec.Purchase.abort_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abort_pre

/-- info: 'Solidity.Examples.MachineSpec.Purchase.confirmPurchase_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmPurchase_post

/-- info: 'Solidity.Examples.MachineSpec.Purchase.confirmPurchase_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmPurchase_pre

/-- info: 'Solidity.Examples.MachineSpec.Purchase.confirmReceived_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmReceived_post

/-- info: 'Solidity.Examples.MachineSpec.Purchase.confirmReceived_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmReceived_pre

/-- info: 'Solidity.Examples.MachineSpec.Purchase.refundSeller_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refundSeller_post

/-- info: 'Solidity.Examples.MachineSpec.Purchase.refundSeller_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refundSeller_pre

/-- info: 'Solidity.Examples.MachineSpec.Purchase.confirmPurchase_buyer_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms confirmPurchase_buyer_kept

/-- info: 'Solidity.Examples.MachineSpec.Purchase.constructor_seller_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms constructor_seller_kept

/-- info: 'Solidity.Examples.MachineSpec.Purchase.constructor_value_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms constructor_value_kept

end Solidity.Examples.MachineSpec.Purchase
