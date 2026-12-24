import Solidity.Examples.Benchmark.SolcVerify.Simple
import Solidity.Examples.TotalSpecs.OZNonces

/-!
# Total specifications of solc-verify's paired counters

The contract is `Examples/Benchmark/SolcVerify/Simple.lean`, its invariant `x == y`.  The
specifications (`add_total`, `add_incorrect_total`, `add_incorrect_2_total`) do not assume the
invariant: each function returns exactly where its `requires` holds, and reverts elsewhere.
Under the invariant either bound of `add` is enough (`add_one_bound`).

`add_incorrect_2` calls `add` where `x == y` fails for every amount other than 0 (`add_entry`),
and keeps `x == y` as a whole (`add_incorrect_2_keeps`).  `add_incorrect` breaks it exactly for
`0 < amount <= x` with `x + amount` in range (`add_incorrect_breaks_iff`).

`TotalSpec.ofValid'` does not take the body of `add_incorrect_2`: `Prog.revOnly` is `false` at
an internal call (`add_incorrect_2_not_revOnly`).  Its revert half goes through `OZNonces.call_revertOnly` instead.
-/

namespace Solidity.Examples.TotalSpecs.PairedCounters

open Solidity.Examples.Benchmark.SolcVerify
open OZNonces (call_revertOnly cons_revertOnly)
open scoped Scoped
local instance : InContract := ⟨Simple.Simple⟩

def addCall : Fml Simple.Simple [] := dl!{ [ add(a); ] true }
def incorrectCall : Fml Simple.Simple [] := dl!{ [ add_incorrect(a); ] true }
def incorrect2Call : Fml Simple.Simple [] := dl!{ [ add_incorrect_2(a); ] true }

/-! ## Runs of a body from its contracts -/

/-- What a contract without returns says of a run of the body that ends in `o`. -/
theorem contract_ok {C : Contract} {ps Γf : Ctx} {body : Prog C ps Γf} {req : Fml C ps}
    {ens : Fml C (Olds ++ ps)} {m : Modality}
    (h : FunContract (rs := []) (CallRet.none (Γ := [])) body req ens m)
    {σ : State C ps} (hq : holds σ req) {o} (ho : Prog.run σ body = .ok o) :
    holds ((o.st.drop body.ext).withOlds [] σ.net σ.storage) ens := by
  have hc := h σ hq
  change m.afterRunTR _ ((Prog.run σ body).map _) at hc
  rw [ho] at hc
  exact hc.1

/-- At the diamond, a body that halts only by a revert ends. -/
theorem contract_returns {C : Contract} {ps Γf : Ctx} {body : Prog C ps Γf} {req : Fml C ps}
    {ens : Fml C (Olds ++ ps)}
    (h : FunContract (rs := []) (CallRet.none (Γ := [])) body req ens .diamond)
    (hb : body.revOnly = true) {σ : State C ps} (hq : holds σ req) :
    ∃ o, Prog.run σ body = .ok o := by
  have hc := h σ hq
  change Modality.diamond.afterRunTR _ ((Prog.run σ body).map _) at hc
  have hr := Prog.run_revertOnly body hb σ
  revert hc hr
  cases Prog.run σ body with
  | ok o => exact fun _ _ => ⟨o, rfl⟩
  | error e => intro hc hr; cases hr e rfl; cases hc.1

/-! ## `add`, without and with the invariant -/

/-- `requires x + amount <= type(uint).max && y + amount <= type(uint).max;
ensures x == \old(x) + amount && y == \old(y) + amount;`, a revert otherwise, of
`function add(uint amount) { x += amount; y += amount; }`, for a call in any context `Γ`. -/
theorem add_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 addCall)
      cdlIn![uint se1]{
        x + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          y + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, x) = find(old, x) + se1 ∧ find(storage, y) = find(old, y) + se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  let args : Args Simple.Simple Γ [.val .uint] :=
    .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 rfl))
  refine TotalSpec.ofValid' (args := args) ?_ ?_ <;> (sol_symex; sol_close)

/-- Under `x == y` each of the two bounds of `add_total` gives the other. -/
theorem add_one_bound :
    ⊨ᶠ dl!{ ∀ uint a; (x == y → ((x + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 → y + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧ (y + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 → x + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935))) } := by
  sol_symex; sol_close

/-- `x == y && x + a <= type(uint).max → ⟨ add(a); ⟩ x == y`: the bound of `x` is enough. -/
theorem add_returns_x :
    ⊨ᶠ dl!{ ∀ uint a; ((x == y ∧ x + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) → ⟨ add(a); ⟩ x == y) } := by
  total_contract .nonpayable add_total
  all_goals (sol_symex; sol_close)

/-- `x == y && y + a <= type(uint).max → ⟨ add(a); ⟩ x == y`: so is the bound of `y`. -/
theorem add_returns_y :
    ⊨ᶠ dl!{ ∀ uint a; ((x == y ∧ y + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) → ⟨ add(a); ⟩ x == y) } := by
  total_contract .nonpayable add_total
  all_goals (sol_symex; sol_close)

/-- `x == y → [ add(a); ] x == y`: `add` keeps the invariant, whatever the amount. -/
theorem add_keeps : ⊨ᶠ dl!{ ∀ uint a; (x == y → [ add(a); ] x == y) } := by
  total_contract .nonpayable add_total
  all_goals (sol_symex; sol_close)

/-! ## `add_incorrect` -/

/-- `requires x + amount <= type(uint).max && amount <= y;
ensures x == \old(x) + amount && y == \old(y) - amount;`, a revert otherwise, of
`function add_incorrect(uint amount) { x += amount; y -= amount; }`. -/
theorem add_incorrect_total :
    TotalSpec (call_part% 1 incorrectCall) (call_part% 2 incorrectCall)
      cdlIn![uint se1]{
        x + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          se1 <= y }
      cdlIn![uint se1, old, oldNet]{
        find(storage, x) = find(old, x) + se1 ∧ find(storage, y) = find(old, y) - se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  refine TotalSpec.ofValid' (args := call_part% 0 incorrectCall) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## `add_incorrect_2`, by the specification of `add` -/

/-- The normal half for `x`: past `x += amount`, the call of `add` by `add_total`. -/
theorem add_incorrect_2_normal_x :
    FunContract (call_part% 1 incorrect2Call) (call_part% 2 incorrect2Call)
      cdlIn![uint se1]{
        x + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          y + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, old, oldNet]{ find(storage, x) = find(old, x) + 2 * se1 } .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 incorrect2Call) ?_
  sol_step
  sol_step
  total_contract .nonpayable add_total
  all_goals (sol_symex; sol_close)

/-- The normal half for `y`: past `x += amount`, the call of `add` by `add_total`. -/
theorem add_incorrect_2_normal_y :
    FunContract (call_part% 1 incorrect2Call) (call_part% 2 incorrect2Call)
      cdlIn![uint se1]{
        x + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          y + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, old, oldNet]{ find(storage, y) = find(old, y) + 2 * se1 } .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 incorrect2Call) ?_
  sol_step
  sol_step
  total_contract .nonpayable add_total
  all_goals (sol_symex; sol_close)

/-- Where `x + 2 * amount` does not fit, no run returns, the call of `add` by `add_total`. -/
theorem add_incorrect_2_overflow_x :
    FunContract (call_part% 1 incorrect2Call) (call_part% 2 incorrect2Call)
      (.not cdlIn![uint se1]{
        x + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 })
      .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 incorrect2Call) ?_
  sol_step
  sol_step
  total_contract .nonpayable add_total
  all_goals (sol_symex; sol_close)

/-- Where `y + 2 * amount` does not fit, no run returns; here `add` is inlined, since
`sol_close` does not close the leaf that `add_total` leaves. -/
theorem add_incorrect_2_overflow_y :
    FunContract (call_part% 1 incorrect2Call) (call_part% 2 incorrect2Call)
      (.not cdlIn![uint se1]{
        y + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 })
      .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 incorrect2Call) ?_
  sol_symex; sol_close

/-- `Prog.revOnly` reads no calls, so `TotalSpec.ofValid'` does not take this body… -/
theorem add_incorrect_2_not_revOnly : Prog.revOnly (call_part% 2 incorrect2Call) = false := rfl

/-- …which still halts only by a revert. -/
theorem add_incorrect_2_revertOnly (σ : State Simple.Simple [.val .uint]) :
    (Prog.run σ (call_part% 2 incorrect2Call)).RevertOnly :=
  cons_revertOnly (Stmt.run_revertOnly _ rfl)
    (cons_revertOnly (call_revertOnly _ _ _ (Prog.run_revertOnly _ rfl))
      (Prog.run_revertOnly _ rfl)) σ

/-- `requires x + 2 * amount <= type(uint).max && y + 2 * amount <= type(uint).max;
ensures x == \old(x) + 2 * amount && y == \old(y) + 2 * amount;`, a revert otherwise, of
`function add_incorrect_2(uint amount) { x += amount; add(amount); y += amount; }`. -/
theorem add_incorrect_2_total :
    TotalSpec (call_part% 1 incorrect2Call) (call_part% 2 incorrect2Call)
      cdlIn![uint se1]{
        x + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          y + 2 * se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, x) = find(old, x) + 2 * se1 ∧ find(storage, y) = find(old, y) + 2 * se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  constructor
  · intro σ hq
    have hx := add_incorrect_2_normal_x σ hq
    have hy := add_incorrect_2_normal_y σ hq
    revert hx hy
    cases Prog.run (CallRet.enterT (call_part% 1 incorrect2Call) σ).st (call_part% 2 incorrect2Call) with
    | ok o => exact fun hx hy => ⟨⟨⟨hx.1, hy.1⟩, trivial⟩, nofun⟩
    | error e => exact fun hx _ => hx
  · intro σ hn
    have hr := add_incorrect_2_revertOnly σ
    cases ho : Prog.run σ (call_part% 2 incorrect2Call) with
    | error e => exact ⟨e, ho, .inl (hr e ho)⟩
    | ok o =>
      refine absurd ⟨?_, ?_⟩ hn <;> refine Classical.byContradiction fun h => ?_
      · exact contract_ok add_incorrect_2_overflow_x h ho trivial
      · exact contract_ok add_incorrect_2_overflow_y h ho trivial

/-- **Control**: `2 * amount` in that `requires` does not wrap: it fails at `amount == 2**255`,
where the product modulo `2**256` is 0. -/
theorem twice_not_wrapped : ⊨ᶠ dl!{ ∀ uint a;
    (a == 57896044618658097711785492504343953926634992332820282019728792003956564819968 →
      ¬ (x + 2 * a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935)) } := by
  sol_symex; sol_close

/-- `x == y → [ add_incorrect_2(a); ] x == y`: the whole call keeps the invariant. -/
theorem add_incorrect_2_keeps : ⊨ᶠ dl!{ ∀ uint a; (x == y → [ add_incorrect_2(a); ] x == y) } := by
  total_contract .nonpayable add_incorrect_2_total
  all_goals (sol_symex; sol_close)

/-- …and it returns where `x + 2 * a` fits. -/
theorem add_incorrect_2_returns : ⊨ᶠ dl!{ ∀ uint a;
    ((x == y ∧ x + 2 * a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) →
      ⟨ add_incorrect_2(a); ⟩ x == y) } := by
  total_contract .nonpayable add_incorrect_2_total
  all_goals (sol_symex; sol_close)

/-! ## In the middle of `add_incorrect_2` -/

/-- `x += amount;`, the first statement of `add_incorrect_2`. -/
def addX : Stmt Simple.Simple [.val .uint] [.val .uint] :=
  .opAssign .add rfl rfl (.root "x" rfl) (.simple (.local .here))

/-- The argument of the call `add(amount);`. -/
def addArg : Args Simple.Simple [.val .uint] [.val .uint] :=
  .snoc .nil .uint (.fresh "se" 2) (.simple (.local .here))

/-- `add_incorrect_2` is `x += amount; add(amount); …`. -/
theorem body_eq : ∃ rest, (call_part% 2 incorrect2Call) =
    .cons addX (.cons (.call "add" addArg .none (call_part% 2 addCall)) rest) := ⟨_, rfl⟩

/-- `x == y && amount != 0`, then `x += amount;`: `x == y` fails. -/
theorem entry_ne :
    FunContract (call_part% 1 incorrect2Call) (.cons addX .nil)
      cdlIn![uint se1]{ x == y ∧ se1 != 0 }
      (.not cdlIn![uint se1, old, oldNet]{ x == y }) .box := by
  refine FunContract.ofValid' (args := call_part% 0 incorrect2Call) ?_
  sol_symex; sol_close

/-- `x == y && amount == 0`, then `x += amount;`: `x == y` holds. -/
theorem entry_zero :
    FunContract (call_part% 1 incorrect2Call) (.cons addX .nil)
      cdlIn![uint se1]{ x == y ∧ se1 == 0 } cdlIn![uint se1, old, oldNet]{ x == y } .box := by
  refine FunContract.ofValid' (args := call_part% 0 incorrect2Call) ?_
  sol_symex; sol_close

/-- `x += amount;` returns where `x + amount` fits. -/
theorem entry_reached :
    FunContract (call_part% 1 incorrect2Call) (.cons addX .nil)
      cdlIn![uint se1]{ x + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 } cdlIn![uint se1, old, oldNet]{ true } .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 incorrect2Call) ?_
  sol_symex; sol_close

/-- **At the entry of `add` in `add_incorrect_2`**, called where `x == y`: in the frame the call
enters (`o`, after `x += amount;`, with the argument's value `b`), `x == y` holds exactly if
the amount is 0. -/
theorem add_entry (σ : State Simple.Simple [.val .uint]) (hi : holds σ cdlIn![uint se1]{ x == y })
    {o} (h : Prog.run σ (.cons addX .nil) = .ok o) {b} (hb : addArg.evalT o.st = .ok b) :
    holds (o.st.withEnv b) cdlIn![uint se1]{ x == y } ↔ holds σ cdlIn![uint se1]{ se1 == 0 } := by
  cases hb
  constructor
  · exact fun hx => Classical.byContradiction fun hn => contract_ok entry_ne ⟨hi, hn⟩ h hx
  · exact fun hz => contract_ok entry_zero ⟨hi, hz⟩ h

/-- …and `add` is entered wherever `x + amount` fits, so `add_entry` is not vacuous. -/
theorem add_entered (σ : State Simple.Simple [.val .uint])
    (hx : holds σ cdlIn![uint se1]{ x + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }) :
    ∃ o b, Prog.run σ (.cons addX .nil) = .ok o ∧ addArg.evalT o.st = .ok b :=
  (contract_returns entry_reached rfl hx).imp fun _ h => ⟨_, h, rfl⟩

/-! ## Control: `add_incorrect` breaks the invariant -/

/-- `x == y → ⟨ add_incorrect(a); ⟩ x != y` for `a != 0 && a <= x && x + a <= type(uint).max`,
by `add_incorrect_total`. -/
theorem add_incorrect_breaks : ⊨ᶠ dl!{ ∀ uint a;
    ((x == y ∧ (a != 0 ∧ a <= x ∧ x + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935)) → ⟨ add_incorrect(a); ⟩ x != y) } := by
  total_contract .nonpayable add_incorrect_total
  all_goals (sol_symex; sol_close)

/-- For every other amount a run that returns keeps `x == y`. -/
theorem add_incorrect_keeps : ⊨ᶠ dl!{ ∀ uint a;
    ((x == y ∧ ¬(a != 0 ∧ a <= x ∧ x + a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935)) → [ add_incorrect(a); ] x == y) } := by
  total_contract .nonpayable add_incorrect_total
  all_goals (sol_symex; sol_close)

/-- `add_incorrect_breaks` as a contract of the body. -/
theorem breaks_contract :
    FunContract (call_part% 1 incorrectCall) (call_part% 2 incorrectCall)
      cdlIn![uint se1]{ x == y ∧ (se1 != 0 ∧ se1 <= x ∧ x + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      (.not cdlIn![uint se1, old, oldNet]{ x == y }) .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 incorrectCall) ?_
  sol_symex; sol_close

/-- `add_incorrect_keeps` as a contract of the body. -/
theorem keeps_contract :
    FunContract (call_part% 1 incorrectCall) (call_part% 2 incorrectCall)
      cdlIn![uint se1]{ x == y ∧ ¬(se1 != 0 ∧ se1 <= x ∧ x + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      cdlIn![uint se1, old, oldNet]{ x == y } .box := by
  refine FunContract.ofValid' (args := call_part% 0 incorrectCall) ?_
  sol_symex; sol_close

/-- **Exactly the amounts for which `add_incorrect` breaks the invariant**: from `x == y` its body
returns with `x != y` if and only if `amount != 0 && amount <= x && x + amount <=
type(uint).max`. -/
theorem add_incorrect_breaks_iff (σ : State Simple.Simple [.val .uint])
    (hi : holds σ cdlIn![uint se1]{ x == y }) :
    (∃ o, Prog.run σ (call_part% 2 incorrectCall) = .ok o ∧
      ¬ holds o.st cdlIn![uint se1]{ x == y }) ↔
    holds σ cdlIn![uint se1]{ se1 != 0 ∧ se1 <= x ∧ x + se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 } := by
  constructor
  · rintro ⟨o, ho, hn⟩
    exact Classical.byContradiction fun hb => hn (contract_ok keeps_contract ⟨hi, hb⟩ ho)
  · intro hb
    obtain ⟨o, ho⟩ := contract_returns breaks_contract rfl ⟨hi, hb⟩
    exact ⟨o, ho, contract_ok breaks_contract ⟨hi, hb⟩ ho⟩

/-- Such a call exists: `y = 1; x = 1; add_incorrect(1);` returns with `x != y`. -/
theorem add_incorrect_break_witness :
    ⊨ᶠ dl!{ ⟨ y = 1; x = 1; add_incorrect(1); ⟩ x != y } := by
  sol_symex; sol_close

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_total

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_one_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_one_bound

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_returns_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_returns_x

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_returns_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_returns_y

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_keeps

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_total

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_2_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_2_total

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_2_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_2_keeps

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_2_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_2_returns

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_entry

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_entered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_entered

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_breaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_breaks

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_keeps

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_breaks_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_breaks_iff

/-- info: 'Solidity.Examples.TotalSpecs.PairedCounters.add_incorrect_break_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms add_incorrect_break_witness

end Solidity.Examples.TotalSpecs.PairedCounters
