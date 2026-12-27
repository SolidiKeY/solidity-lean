import Solidity.Examples.Benchmark.SolcVerify.OldExpr
import Solidity.Examples.Benchmark.SolcVerify.OverflowSpec
import Solidity.Examples.TotalSpecs.OZPausable
import Solidity.Semantics.TryConditions
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specifications of counters of narrow and signed types

The functions of the solc-verify ports `OldExpr` (an `int256` and a `uint40` counter) and
`OverflowSpec` (two `uint8` counters).  In these internal calls `x++;` at `uint8` or `uint40`
elaborates to the increment and `require(x <= max);`, so each bound is the type's.  A call returns
exactly where `requires` holds (at the diamond, exhaustion aside) and reverts elsewhere.

`OldExpr`:
* `increment_total`: `requires counter < 2^255 - 1 && counter2 < 2^40 - 1`, the owner kept.
* `changeOwnerCorrect_total`, `changeOwnerIncorrect_total`: the caller is the owner; `true`.
* `counter2_overflow`: the control, `counter2` at its maximum and `counter` at `0`; the self-call a
  `try` catches ends in `Panic(0x11)`, and the caller goes on from the old state.

`OverflowSpec`, with its invariant `x == y + 1`:
* `inc_total`: `requires x < 255 && y < 255`; `inv_bound`: the invariant leaves only `x < 255`.
* `inc_returns_inv`, `inc_keeps_inv`: `inc` keeps the invariant.
* `set_total`: `requires true`; `set_breaks_inv`: the invariant fails after `set`, from every state.
* `incs_return_iff`: from `x == 1`, `y == 0`, `n` calls of `inc` in a row return iff `n ≤ 254`.
-/

namespace Solidity.Examples.TotalSpecs.NarrowCounters

open scoped Scoped
open OZPausable (Reverting ofValidReverting call_reverting)

namespace OldExpr

open Solidity.Examples.Benchmark.SolcVerify.OldExpr
local instance : InContract := ⟨OldExpr⟩

def incrementCall : Fml OldExpr [] := dl!{ [ increment(); ] true }
def correctCall : Fml OldExpr [] := dl!{ [ changeOwnerCorrect(n); ] true }
def incorrectCall : Fml OldExpr [] := dl!{ [ changeOwnerIncorrect(n); ] true }

/-- `increment`'s body halts only by a revert. -/
theorem increment_reverting : Reverting (call_part% 2 incrementCall) := by reverting

/-- `requires counter < 2^255 - 1 && counter2 < 2^40 - 1; ensures counter ==
\old(counter) + 1 && counter2 == \old(counter2) + 1; assignable counter, counter2;`, a
revert otherwise, of `function increment() { counter++; counter2++; }`. -/
theorem increment_total :
    TotalSpec (call_part% 1 incrementCall) (call_part% 2 incrementCall)
      cdlIn![]{
        counter < 57896044618658097711785492504343953926634992332820282019728792003956564819967 ∧
          counter2 < 1099511627775 }
      cdlIn![old, oldNet]{ find(storage, counter) = find(old, counter) + 1 ∧
        find(storage, counter2) = find(old, counter2) + 1 }
      cdlIn![old, oldNet]{ find(storage, owner) = find(old, owner) } := by
  refine ofValidReverting (args := call_part% 0 incrementCall) increment_reverting ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `requires msg.sender == owner; ensures owner == newOwner; assignable owner;`, a revert
otherwise, of `function changeOwnerCorrect(address newOwner) { require(msg.sender ==
owner); owner = newOwner; }`. -/
theorem changeOwnerCorrect_total :
    TotalSpec (call_part% 1 correctCall) (call_part% 2 correctCall)
      cdlIn![uint se1]{ msg.sender == owner }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = se1 }
      cdlIn![uint se1, old, oldNet]{ find(storage, counter) = find(old, counter) ∧
        find(storage, counter2) = find(old, counter2) } := by
  refine ofValidReverting (args := call_part% 0 correctCall) (by reverting) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `requires true; ensures owner == newOwner; assignable owner;` of
`function changeOwnerIncorrect(address newOwner) { owner = newOwner; }`. -/
theorem changeOwnerIncorrect_total :
    TotalSpec (call_part% 1 incorrectCall) (call_part% 2 incorrectCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = se1 }
      cdlIn![uint se1, old, oldNet]{ find(storage, counter) = find(old, counter) ∧
        find(storage, counter2) = find(old, counter2) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 incorrectCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-! ## Control: only `counter2` overflows -/

/-- `counter++;` alone returns from the control's state, with `counter` changed. -/
theorem counter_alone_returns : ⊨ᶠ dl!{ (counter == 0 ∧ counter2 == 1099511627775) →
    ⟨ counter++; ⟩ (counter == 1 ∧ counter2 == 1099511627775) } := by
  sol_symex; sol_close

/-- `counter2 == 2^40 - 1` contradicts `increment`'s `requires`. -/
theorem max_not_requires : ⊨ᶠ dl!{ (counter == 0 ∧ counter2 == 1099511627775) →
    ¬ (counter < 57896044618658097711785492504343953926634992332820282019728792003956564819967 ∧
      counter2 < 1099511627775) } := by
  sol_symex; sol_close

/-- `increment();`, as a statement. -/
def incrementStmt : Stmt OldExpr [] [] :=
  .call "increment" (call_part% 0 incrementCall) (call_part% 1 incrementCall)
    (call_part% 2 incrementCall)

/-- `try this.increment() { } catch { }`: a caller that goes on after a revert. -/
def tryIncrement : Prog OldExpr [] [] := sol[OldExpr]{ try this.increment() { } catch { } }

/-- Where `requires` fails, `increment();` reverts, with no state. -/
theorem increment_reverts (σ : State OldExpr []) (h : ¬ holds σ cdlIn![]{
    counter < 57896044618658097711785492504343953926634992332820282019728792003956564819967 ∧
      counter2 < 1099511627775 }) : Stmt.run σ incrementStmt = .error .revert := by
  obtain ⟨e, he, -⟩ := increment_total.revert.call_reverts "increment"
    (args := call_part% 0 incrementCall) rfl h
  exact call_reverting "increment" (call_part% 0 incrementCall) (call_part% 1 incrementCall)
    increment_reverting σ e he ▸ he

/-- How the callee of a program's leading self-call `try` halts, if it does: its own body,
entered from `σ`, before a clause is chosen. -/
def calleeHalt {C : Contract} {Γ Γ' : Ctx} (σ : State C Γ) : Prog C Γ Γ' → Option THalt
  | .cons (.tryCall _ rets _ _ _ _ _ sargs sbody _) _ =>
    (TRun.call sargs (.rets rets.toRet) sbody.ext sbody.runR σ).halt?
  | _ => none

/-- Where the callee ends in `Panic(0x11)`, the `try` catches it and returns the state before
the call. -/
theorem tryIncrement_caught (σ : State OldExpr []) (hs : σ.tx.selfAddress.1 ≠ 0)
    (h : calleeHalt σ tryIncrement = some (.revertWith (Semantics.encodePanic 17))) :
    ∃ o, Prog.run σ tryIncrement = .ok o ∧ o.st = σ := by
  refine ⟨_, Prog.run_cons_ok (P := .nil) (o := ⟨σ, List.prefix_refl _⟩)
    ((TRun.tryCall_eq_iff _ _ _ _ _ _ _ _ _ _ _ _).2 ?_), rfl⟩
  unfold TRun.tryCondition
  have hs' : ¬ (ExtCall.addr (C := OldExpr) (Γ := [])
    ⟨.env .selfAddress rfl, "increment", [], .call, .unknown⟩ |>.evalT σ).1 = 0 := hs
  rw [if_neg hs', if_pos (by rw [Bool.true_and]; exact decide_eq_true rfl)]
  revert h
  show (TRes.halt? (TRun.call _ _ _ _ σ) = _) → _
  cases TRun.call _ _ _ _ σ with
  | ok _ => exact nofun
  | error e => intro h; cases h; rfl

/-- The control's state: `owner == 0`, `counter == 0`, `counter2 == 2^40 - 1`, the contract
at address `7`. -/
def atMax : State OldExpr [] := { State.init OldExpr with
  storage := .cons (.prim ⟨0, by decide⟩) (.cons (.prim ⟨0, by decide⟩)
    (.cons (.prim ⟨1099511627775, by decide⟩) .nil))
  tx := { selfAddress := ⟨7, by decide⟩ } }

/-- **Control**: a state where `counter2` overflows and `counter` does not (`counter++;` alone
meets its diamond).  `increment();` reverts; the self-call of `try this.increment() { } catch { }`
ends in `Panic(0x11)`, and the `try` returns with the old `counter`. -/
theorem counter2_overflow : ∃ σ : State OldExpr [],
    holds σ cdlIn![]{ counter == 0 ∧ counter2 == 1099511627775 } ∧
      holds σ dl!{ ⟨ counter++; ⟩ (counter == 1 ∧ counter2 == 1099511627775) } ∧
      Stmt.run σ incrementStmt = .error .revert ∧
      calleeHalt σ tryIncrement = some (.revertWith (Semantics.encodePanic 17)) ∧
      ∃ o, Prog.run σ tryIncrement = .ok o ∧
        holds o.st cdlIn![]{ counter == 0 ∧ counter2 == 1099511627775 } := by
  have hσ : holds atMax cdlIn![]{ counter == 0 ∧ counter2 == 1099511627775 } := ⟨rfl, rfl⟩
  have hc : calleeHalt atMax tryIncrement = some (.revertWith (Semantics.encodePanic 17)) := by
    decide +kernel
  obtain ⟨o, ho, hs⟩ := tryIncrement_caught atMax (by decide) hc
  exact ⟨atMax, hσ, counter_alone_returns _ hσ, increment_reverts _ (max_not_requires _ hσ), hc,
    o, ho, by rw [hs]; exact hσ⟩

end OldExpr

namespace OverflowSpec

open Solidity.Examples.Benchmark.SolcVerify.OverflowSpec
local instance : InContract := ⟨Overflow⟩

def incCall : Fml Overflow [] := dl!{ [ inc(); ] true }
def setCall : Fml Overflow [] := dl!{ [ set(); ] true }

/-- `inc`'s body halts only by a revert. -/
theorem inc_reverting : Reverting (call_part% 2 incCall) := by reverting

/-- `requires x < 255 && y < 255; ensures x == \old(x) + 1 && y == \old(y) + 1;`, a revert
otherwise, of `function inc() { x++; y++; }`. -/
theorem inc_total :
    TotalSpec (call_part% 1 incCall) (call_part% 2 incCall)
      cdlIn![]{ x < 255 ∧ y < 255 }
      cdlIn![old, oldNet]{ find(storage, x) = find(old, x) + 1 ∧
        find(storage, y) = find(old, y) + 1 }
      cdlIn![old, oldNet]{ true } := by
  refine ofValidReverting (args := call_part% 0 incCall) inc_reverting ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `requires true; ensures x == 0 && y == 255;` of `function set() { x = 0; y = 255; }`. -/
theorem set_total :
    TotalSpec (call_part% 1 setCall) (call_part% 2 setCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet]{ find(storage, x) = 0 ∧ find(storage, y) = 255 }
      cdlIn![old, oldNet]{ true } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 setCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-! ## The invariant `x == y + 1` -/

/-- Under the invariant the bound on `x` is enough. -/
theorem inv_bound : ⊨ᶠ dl!{ x == y + 1 → ((x < 255 ∧ y < 255) ↔ x < 255) } := by
  sol_symex; sol_close

/-- `(x == y + 1 && x < 255) → ⟨ inc(); ⟩ x == y + 1`: the call returns with the
invariant (exhaustion aside). -/
theorem inc_returns_inv : ⊨ᶠ dl!{ (x == y + 1 ∧ x < 255) → ⟨ inc(); ⟩ x == y + 1 } := by
  total_contract .nonpayable inc_total
  all_goals (sol_symex; sol_close)

/-- `x == y + 1 → [ inc(); ] x == y + 1`, by `inc_total` at the box: no bound is owed. -/
theorem inc_keeps_inv : ⊨ᶠ dl!{ x == y + 1 → [ inc(); ] x == y + 1 } := by
  total_contract .nonpayable inc_total
  all_goals (sol_symex; sol_close)

/-- `⟨ set(); ⟩ !(x == y + 1)`: from every state `set` returns with the
invariant broken (exhaustion aside). -/
theorem set_breaks_inv : ⊨ᶠ dl!{ ⟨ set(); ⟩ ¬ (x == y + 1) } := by
  total_contract .nonpayable set_total
  all_goals (sol_symex; sol_close)

/-! ## 254 calls -/

/-- `inc();`, as a statement. -/
def incStmt : Stmt Overflow [] [] :=
  .call "inc" (call_part% 0 incCall) (call_part% 1 incCall) (call_part% 2 incCall)

/-- `inc();`, `n` times. -/
def incs : Nat → Prog Overflow [] []
  | 0 => .nil
  | n + 1 => .cons incStmt (incs n)

/-- `x == n + 1 && y == n`: the state after `n` calls from `x == 1`, `y == 0`. -/
def Counted (σ : State Overflow []) (n : Nat) : Prop := ∃ k : PrimTy.uint.Denote, k.1 = n ∧
  holds (σ.push (t := .val .uint) k) cdlIn![uint k]{ x == k + 1 ∧ y == k }

/-- In such a state `inc`'s `requires` is `n < 254`. -/
theorem counted_requires : ⊨ᶠ dl!{ ∀ uint k; ((x == k + 1 ∧ y == k) →
    ((x < 255 ∧ y < 255) ↔ k < 254)) } := by
  sol_symex; sol_close

/-- A `uint` sum in range, as a clause computes it. -/
private theorem some_uintOf (m : Int) (h : PrimTy.uint.inRange m = true) : (if 0 ≤ m ∧
    m < 115792089237316195423570985008687907853269984665640564039457584007913129639936 then
    some (CloseS.uintOf m) else none) = some ⟨m, h⟩ :=
  (CloseS.ofInt?_uint m).symm.trans (dif_pos h)

/-- `inc`'s `ensures` leads from the `n`-th state to the next one. -/
theorem counted_succ {σ τ : State Overflow []} {n : Nat} (h : Counted σ n) (hn : n < 254)
    (he : holds (τ.withOlds [] σ.net σ.storage) cdlIn![old, oldNet]{
      find(storage, x) = find(old, x) + 1 ∧ find(storage, y) = find(old, y) + 1 }) :
    Counted τ (n + 1) := by
  obtain ⟨k, hkn, hk⟩ := h
  obtain ⟨j, hj⟩ : ∃ j : PrimTy.uint.Denote, j.1 = k.1 + 1 :=
    ⟨⟨k.1 + 1, CloseS.inRange_uint_of (by omega) (by omega)⟩, rfl⟩
  have hk1 : PrimTy.uint.inRange (k.1 + 1) = true := hj ▸ j.2
  have hj1 : PrimTy.uint.inRange (j.1 + 1) = true :=
    CloseS.inRange_uint_of (by omega) (by omega)
  have hkj : ⟨k.1 + 1, hk1⟩ = j := Subtype.ext hj.symm
  refine ⟨j, by omega, ?_⟩
  simp only [close_rw_s] at he hk ⊢
  rw [some_uintOf _ hk1, hkj] at hk
  exact ⟨he.1.trans (congrArg (Option.bind · _) hk.1),
    he.2.trans ((congrArg (Option.bind · _) hk.2).trans
      ((some_uintOf _ hk1).trans (congrArg some hkj)))⟩

/-- Before the 254th state `inc`'s `requires` holds. -/
theorem counted_holds {σ : State Overflow []} {n : Nat} (h : Counted σ n) (hn : n < 254) :
    holds σ cdlIn![]{ x < 255 ∧ y < 255 } := by
  obtain ⟨k, hkn, hk⟩ := h
  refine (counted_requires σ k hk).2 ?_
  simp only [close_rw_s]
  exact decide_eq_true (by omega)

/-- One call returns from the `n`-th state to the next one, while `n < 254`. -/
theorem inc_step {σ : State Overflow []} {n : Nat} (h : Counted σ n) (hn : n < 254) :
    ∃ o, Stmt.run σ incStmt = .ok o ∧ Counted o.st (n + 1) := by
  have hr := inc_total.normal σ (counted_holds h hn)
  have hro := inc_reverting σ
  revert hr hro
  show _ → _ → ∃ o, TRun.callFrom _ _ _ σ _ = .ok o ∧ _
  unfold TRun.callFrom
  show Modality.diamond.afterRunTR _ (Except.map _ (Prog.run σ (call_part% 2 incCall))) → _ →
    ∃ o, (Prog.run σ (call_part% 2 incCall) >>= _) = .ok o ∧ _
  cases Prog.run σ (call_part% 2 incCall) with
  | error e =>
    intro hr hro
    cases hro e rfl
    exact nomatch hr.1
  | ok o => exact fun hr _ => ⟨_, rfl, counted_succ h hn hr.1.1⟩

/-- …and reverts from the 254th. -/
theorem inc_stops {σ : State Overflow []} (h : Counted σ 254) :
    ∃ e, Stmt.run σ incStmt = .error e := by
  obtain ⟨k, hkn, hk⟩ := h
  obtain ⟨e, he, -⟩ := inc_total.revert.call_reverts "inc" (args := call_part% 0 incCall)
    (σ := σ) rfl fun hq => by
      have := (counted_requires σ k hk).1 hq
      simp only [close_rw_s] at this
      exact absurd (of_decide_eq_true this) (by omega)
  exact ⟨e, he⟩

/-- `n` more calls return from the `m`-th state iff they stay within 254. -/
theorem incs_return_from (n : Nat) : ∀ {m : Nat} {σ : State Overflow []}, Counted σ m → m ≤ 254 →
    ((∃ o, Prog.run σ (incs n) = .ok o) ↔ m + n ≤ 254) := by
  induction n with
  | zero => exact fun _ hm => ⟨fun _ => hm, fun _ => ⟨_, rfl⟩⟩
  | succ n ih =>
    intro m σ h hm
    by_cases hn : m < 254
    · obtain ⟨o, ho, hc⟩ := inc_step h hn
      have hi := ih hc hn
      rw [show m + (n + 1) = m + 1 + n by omega, ← hi, incs, Prog.run_cons_ok ho]
      cases Prog.run o.st (incs n) with
      | ok o' => exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
      | error e => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
    · obtain rfl : m = 254 := by omega
      obtain ⟨e, he⟩ := inc_stops h
      rw [incs, Taclets.LoopRun.run_cons_error he]
      exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => by omega⟩

/-- **From `x == 1`, `y == 0` exactly 254 calls of `inc` can return.** -/
theorem incs_return_iff {σ : State Overflow []} (h : holds σ cdlIn![]{ x == 1 ∧ y == 0 })
    (n : Nat) : (∃ o, Prog.run σ (incs n) = .ok o) ↔ n ≤ 254 := by
  have hc : Counted σ 0 := ⟨⟨0, by decide⟩, rfl, h⟩
  simpa using incs_return_from n hc (by decide)

/-- `x += 1;` from the initial storage reaches `x == 1`, `y == 0`. -/
theorem to_start : ⊨ᶠ dl!{ (x == 0 ∧ y == 0) → ⟨ x += 1; ⟩ (x == 1 ∧ y == 0) } := by
  sol_symex; sol_close

/-- Some state has `x == 1`, `y == 0`, so `incs_return_iff` is not vacuous. -/
theorem start_exists : ∃ σ : State Overflow [], holds σ cdlIn![]{ x == 1 ∧ y == 0 } :=
  Benchmarks.AlwaysReverts.exists_of_diamond rfl (State.init Overflow) (to_start _ ⟨rfl, rfl⟩)

end OverflowSpec

-- Every specification, use and control rests on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``OldExpr.increment_total, ``OldExpr.changeOwnerCorrect_total,
      ``OldExpr.changeOwnerIncorrect_total, ``OldExpr.counter_alone_returns,
      ``OldExpr.increment_reverts, ``OldExpr.counter2_overflow, ``OverflowSpec.inc_total,
      ``OverflowSpec.set_total, ``OverflowSpec.inv_bound, ``OverflowSpec.inc_returns_inv,
      ``OverflowSpec.inc_keeps_inv, ``OverflowSpec.set_breaks_inv,
      ``OverflowSpec.incs_return_iff, ``OverflowSpec.start_exists] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.NarrowCounters
