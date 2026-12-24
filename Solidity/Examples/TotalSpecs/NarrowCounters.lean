import Solidity.Examples.Benchmark.SolcVerify.OldExpr
import Solidity.Examples.Benchmark.SolcVerify.OverflowSpec
import Solidity.Examples.TotalSpecs.OZNonces
import Solidity.Examples.TotalSpecs.Ownable2Step

/-!
# Total specifications of counters of narrow and signed types

The functions of the solc-verify ports `OldExpr` (an `int256` and a `uint40` counter) and
`OverflowSpec` (two `uint8` counters).  `T x++;` at a narrow `T` elaborates to the
increment and `require(x <= max);`, so each bound is the type's.  A call returns
exactly where `requires` holds (at the diamond, exhaustion aside) and reverts elsewhere.

`OldExpr`:
* `increment_total`: `requires counter < 2^255 - 1 && counter2 < 2^40 - 1`, the owner kept.
* `changeOwnerCorrect_total`, `changeOwnerIncorrect_total`: the caller is the owner; `true`.
* `counter2_overflow`: the control, `counter2` at its maximum and `counter` at `0`.

`OverflowSpec`, with its invariant `x == y + 1`:
* `inc_total`: `requires x < 255 && y < 255`; `inv_bound`: the invariant leaves only `x < 255`.
* `inc_returns_inv`, `inc_keeps_inv`: `inc` keeps the invariant.
* `set_total`: `requires true`; `set_breaks_inv`: the invariant fails after `set`, from every state.
* `incs_return_iff`: from `x == 1`, `y == 0`, `n` calls of `inc` in a row return iff `n ≤ 254`.
-/

namespace Solidity.Examples.TotalSpecs.NarrowCounters

open scoped Scoped
open OZNonces (call_revertOnly cons_revertOnly)
open Ownable2Step (revertSpec_ofGuard halt_cons halt_nil)

/-- `l++;` halts only by a revert (`Prog.revOnly` leaves it out). -/
theorem incDec_revertOnly {C : Contract} {Γ : Ctx} {p : PrimTy} (op : IncDec)
    {hp} (l : OpLoc C Γ p) (σ : State C Γ) :
    (Stmt.run σ (.incDec op hp l)).RevertOnly :=
  (OpLoc.bumpT_revertOnly σ op l).bind fun _ => TRes.RevertOnly.ok _

/-! ## A self-call `try` that returns

The frame of `try this.f()` runs its own copy of `f`'s body, whose checks revert with
`Panic(0x11)`'s data, so a total specification of `f();` does not speak of it. -/

/-- A sequence ends if both parts do. -/
theorem seq_ends {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {f : TStep C Γ Γ₁} {g : TStep C Γ₁ Γ₂}
    (hf : ∀ σ, (f σ).Ends) (hg : ∀ σ, (g σ).Ends) (σ : State C Γ) : (TRun.seq f g σ).Ends := by
  have h := hf σ
  unfold TRun.seq
  revert h
  cases f σ with
  | ok o => exact fun _ => (hg o.st).map _
  | error e => exact fun h => ⟨fun h' => h.1 (by cases h'; rfl), fun h' => h.2 (by cases h'; rfl)⟩

/-- A branch ends if both arms do. -/
theorem ite_ends {C : Contract} {Γ Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁)
    {f : TStep C Γ Γ₁} (h₂ : Ext Γ Γ₂) {g : TStep C Γ Γ₂} (hf : ∀ σ, (f σ).Ends)
    (hg : ∀ σ, (g σ).Ends) (σ : State C Γ) : (TRun.ite c h₁ f h₂ g σ).Ends := by
  refine (Val.evalT_ends σ c).bind fun v => ?_
  split
  · exact (hf σ).bind fun _ => TRes.Ends.ok _
  · exact (hg σ).bind fun _ => TRes.Ends.ok _

/-- A self-call `try` whose callee ends and whose clauses are empty returns. -/
theorem tryCall_returns {C : Contract} {Γ ps Γf κ : Ctx} (call : ExtCall C Γ) (code : CodeBinder κ)
    (sargs : Args C Γ ps) (hs : Ext ps Γf) (sbody : TStep C ps Γf) (σ : State C Γ)
    (h₀ : (call.addr.evalT σ).1 ≠ 0) (hself : (call.addr.evalT σ).1 = σ.tx.selfAddress.1)
    (hb : ∀ τ, (sbody τ).Ends) :
    ∃ o, TRun.tryCall (Γ₁ := Γ) call .nil .refl TRun.nil .refl TRun.nil code
      .refl TRun.nil .refl TRun.nil sargs hs sbody true σ = .ok o := by
  have hc : (TRun.call sargs (.rets Binders.nil.toRet) hs sbody σ).Ends := by
    rw [TRun.call_eq]
    exact (Args.evalT_revertOnly σ sargs).ends.bind fun _ => (hb _).bind fun _ => TRes.Ends.ok _
  unfold TRun.tryCall
  rw [if_neg h₀, if_pos (by simpa using hself)]
  revert hc
  cases TRun.call sargs (.rets Binders.nil.toRet) hs sbody σ with
  | ok o => exact fun _ => ⟨_, rfl⟩
  | error e =>
    intro hc
    cases e with
    | revert => exact ⟨_, rfl⟩
    | panic => exact ⟨_, rfl⟩
    | diverge => exact absurd rfl hc.1
    | exhausted => exact absurd rfl hc.2
    | revertWith d =>
      dsimp only
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩

namespace OldExpr

open Solidity.Examples.Benchmark.SolcVerify.OldExpr
local instance : InContract := ⟨OldExpr⟩

def incrementCall : Fml OldExpr [] := dl!{ [ increment(); ] true }
def correctCall : Fml OldExpr [] := dl!{ [ changeOwnerCorrect(n); ] true }
def incorrectCall : Fml OldExpr [] := dl!{ [ changeOwnerIncorrect(n); ] true }

/-- `increment`'s body halts only by a revert. -/
theorem increment_revertOnly (σ : State OldExpr []) :
    (Prog.run σ (call_part% 2 incrementCall)).RevertOnly :=
  cons_revertOnly (incDec_revertOnly _ _) (cons_revertOnly (incDec_revertOnly _ _)
    fun σ => Prog.run_revertOnly _ rfl σ) σ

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
  refine ⟨FunContract.ofValid' (args := call_part% 0 incrementCall) ?_,
    revertSpec_ofGuard (args := call_part% 0 incrementCall) _ ?_ increment_revertOnly
      fun _ _ h => h⟩ <;> (sol_symex; sol_close)

/-- `requires msg.sender == owner; ensures owner == newOwner; assignable owner;`, a revert
otherwise, of `function changeOwnerCorrect(address newOwner) { require(msg.sender ==
owner); owner = newOwner; }`. -/
theorem changeOwnerCorrect_total :
    TotalSpec (call_part% 1 correctCall) (call_part% 2 correctCall)
      cdlIn![uint se1]{ msg.sender == owner }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = se1 }
      cdlIn![uint se1, old, oldNet]{ find(storage, counter) = find(old, counter) ∧
        find(storage, counter2) = find(old, counter2) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 correctCall) ?_,
    revertSpec_ofGuard (args := call_part% 0 correctCall) (.cons _ .nil) ?_
      (fun σ => Prog.run_revertOnly _ rfl σ) (halt_cons halt_nil)⟩ <;> (sol_symex; sol_close)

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

/-- `counter2 += 2^40 - 1;` from the initial storage reaches the control's state. -/
theorem to_max : ⊨ᶠ dl!{ (counter == 0 ∧ counter2 == 0) →
    ⟨ counter2 += 1099511627775; ⟩ (counter == 0 ∧ counter2 == 1099511627775) } := by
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
  have hr := call_revertOnly "increment" (call_part% 0 incrementCall)
    (call_part% 1 incrementCall) increment_revertOnly σ e he
  exact hr ▸ he

/-- `try this.increment() { } catch { }` returns, from any contract address but `0`. -/
theorem try_increment_returns (σ : State OldExpr []) (hs : σ.tx.selfAddress.1 ≠ 0) :
    ∃ o, Prog.run σ tryIncrement = .ok o := by
  have hc (c : Val OldExpr [] .bool) (b : List UInt8) (σ) :=
    ite_ends c .refl .refl (f := TRun.nil) (g := TRun.seq (TRun.revertData [.bytes b]) TRun.nil)
      (fun _ => TRes.Ends.ok _) (seq_ends (fun σ => by
        show TRes.Ends (.error (THalt.ofData _))
        unfold THalt.ofData
        split <;> exact ⟨nofun, nofun⟩) fun _ => TRes.Ends.ok _) σ
  have hi {p : PrimTy} (l : OpLoc OldExpr [] p) (σ) : (TRun.incDec .postInc l σ).Ends :=
    (OpLoc.bumpT_ends σ _ l).bind fun _ => TRes.Ends.ok _
  obtain ⟨o, ho⟩ := tryCall_returns (C := OldExpr)
    ⟨.env .selfAddress rfl, "increment", [], .call, .unknown⟩ .none .nil .refl _ σ hs rfl
    (seq_ends (hc _ _) (seq_ends (hi _) (seq_ends (hc _ _) (seq_ends (hi _)
      (seq_ends (hc _ _) fun _ => TRes.Ends.ok _)))))
  exact ⟨_, Prog.run_cons_ok (P := .nil) ho⟩

/-- After the `try` from the control's state both counters are the old ones. -/
theorem try_increment_keeps : ⊨ᶠ dl!{ (counter == 0 ∧ counter2 == 1099511627775) →
    [ try this.increment() { } catch { }; ] (counter == 0 ∧ counter2 == 1099511627775) } := by
  sol_symex; sol_close

/-- **Control**: a state where `counter2` overflows and `counter` does not
(`counter++;` alone meets its diamond): `increment();` reverts, and a caller that catches the revert
goes on with the old `counter`. -/
theorem counter2_overflow : ∃ σ : State OldExpr [],
    holds σ cdlIn![]{ counter == 0 ∧ counter2 == 1099511627775 } ∧
      holds σ dl!{ ⟨ counter++; ⟩ (counter == 1 ∧ counter2 == 1099511627775) } ∧
      Stmt.run σ incrementStmt = .error .revert ∧
      ∃ o, Prog.run σ tryIncrement = .ok o ∧
        holds o.st cdlIn![]{ counter == 0 ∧ counter2 == 1099511627775 } := by
  obtain ⟨τ, hτ⟩ := Benchmarks.AlwaysReverts.exists_of_diamond rfl (State.init OldExpr)
    (to_max _ ⟨rfl, rfl⟩)
  let σ : State OldExpr [] := { τ with tx := { selfAddress := ⟨7, by decide⟩ } }
  have hσ : holds σ cdlIn![]{ counter == 0 ∧ counter2 == 1099511627775 } := hτ
  obtain ⟨o, ho⟩ := try_increment_returns σ (show (7 : Int) ≠ 0 by decide)
  have hk : Modality.box.afterRunTR _ (((Prog.run σ tryIncrement).map (·.st)).bind _) :=
    (holds_modal_iff ..).1 (try_increment_keeps σ hσ)
  rw [ho] at hk
  exact ⟨σ, hσ, counter_alone_returns σ hσ, increment_reverts σ (max_not_requires σ hσ), o, ho,
    hk.1⟩

end OldExpr

namespace OverflowSpec

open Solidity.Examples.Benchmark.SolcVerify.OverflowSpec
local instance : InContract := ⟨Overflow⟩

def incCall : Fml Overflow [] := dl!{ [ inc(); ] true }
def setCall : Fml Overflow [] := dl!{ [ set(); ] true }

/-- `inc`'s body halts only by a revert. -/
theorem inc_revertOnly (σ : State Overflow []) :
    (Prog.run σ (call_part% 2 incCall)).RevertOnly :=
  cons_revertOnly (incDec_revertOnly _ _) (cons_revertOnly (fun σ => Stmt.run_revertOnly _ rfl σ)
    (cons_revertOnly (incDec_revertOnly _ _) fun σ => Prog.run_revertOnly _ rfl σ)) σ

/-- `requires x < 255 && y < 255; ensures x == \old(x) + 1 && y == \old(y) + 1;`, a revert
otherwise, of `function inc() { x++; y++; }`. -/
theorem inc_total :
    TotalSpec (call_part% 1 incCall) (call_part% 2 incCall)
      cdlIn![]{ x < 255 ∧ y < 255 }
      cdlIn![old, oldNet]{ find(storage, x) = find(old, x) + 1 ∧
        find(storage, y) = find(old, y) + 1 }
      cdlIn![old, oldNet]{ true } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 incCall) ?_,
    revertSpec_ofGuard (args := call_part% 0 incCall) _ ?_ inc_revertOnly fun _ _ h => h⟩ <;>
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
theorem some_uintOf (m : Int) (h : PrimTy.uint.inRange m = true) : (if 0 ≤ m ∧
    m < 115792089237316195423570985008687907853269984665640564039457584007913129639936 then
    some (CloseS.uintOf m) else none) = some ⟨m, h⟩ :=
  (if_pos (CloseS.uintRange ⟨m, h⟩)).trans (congrArg some (dif_pos h))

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
  have hro := inc_revertOnly σ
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
