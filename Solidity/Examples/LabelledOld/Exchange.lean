import Solidity.Calculus.LabelledOld.Sound
import Solidity.Calculus.Closers
import Solidity.Examples.LabelledOld.Programs
import Solidity.Examples.TotalSpecs.OZNonces
import Solidity.Tools.Run

/-!
# Two variables exchanged, with a claim at the halfway point

* `program`: the exchange through a local, `label half` between its writes.  Its claims relate
  `half` to the entry and the end to both (`correct`); every run ends (`total`).
* `twice`: the exchange run twice restores both variables (`twice_correct`, `twice_total`).
  A label in scope is not declared again (`sameLabel_refused`), so the runs have the labels
  `first` and `second`, and one claim reads both.
* `sums`: the exchange without a local, by checked `+` and `-`.  Its claims hold of every run
  that ends (`sums_correct`); where `a + b` is a `uint` the run ends (`sums_total`), and from
  `full`, where it is not, the run reverts (`sums_reverts`).
* `forgets`: without the local the claim is false, from `apart` (`forgets_incorrect`).
-/

namespace Solidity.Examples.LabelledOld.Exchange

open Solidity.LabelledOld
open Solidity.Examples.TotalSpecs.OZNonces (cons_revertOnly)

/-- `contract Two { uint a; uint b; }` -/
def Two : Contract := contract!{ uint a; uint b; }

local instance : InContract := ⟨Two⟩

/-! ## Two labels in one claim, and runs that end -/

section Kit

variable {C : Contract} {Γ Γ' : Ctx}

/-- The first label's snapshots and the locals, past the second's. -/
def firstPair : Thin (Olds ++ Γ) (Olds ++ (Olds ++ Γ)) := .keep (.keep (.drop (.drop .refl)))

/-- The second label's snapshots and the locals, past the first's. -/
def secondPair : Thin (Olds ++ Γ) (Olds ++ (Olds ++ Γ)) := .drop (.drop .refl)

/-- `φ` since `L` and `ψ` since `M`, one claim reading both labels. -/
def both (L : Label) (φ : TwoState C Γ) (M : Label) (ψ : TwoState C Γ) : Claim C Γ :=
  ⟨[L, M], .and (φ.wkD firstPair) (ψ.wkD secondPair)⟩

/-- `both` says what its two parts say, where they are first-order. -/
theorem both_holds {L M : Label} {φ ψ : TwoState C Γ} (hφ : (φ.wkFO firstPair).isSome)
    (hψ : (ψ.wkFO secondPair).isSome) (s : Config C Γ) :
    (both L φ M ψ).Holds s ↔ (φ.since L).Holds s ∧ (ψ.since M).Holds s := by
  obtain ⟨φ', hφ⟩ := Option.isSome_iff_exists.1 hφ
  obtain ⟨ψ', hψ⟩ := Option.isSome_iff_exists.1 hψ
  unfold Claim.Holds both TwoState.since Fml.wkD
  simp only [recall, hφ, hψ, Option.getD_some]
  cases s.2 L with
  | none => simp only [Option.bind_none, reduceCtorEq, false_and, exists_false]
  | some x =>
    cases s.2 M with
    | none => simp only [Option.bind_none, Option.map_none, Option.bind_some, reduceCtorEq,
        false_and, exists_false, and_false]
    | some y =>
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
      exact and_congr (holds_wkFO _ _ hφ _) (holds_wkFO _ _ hψ _)

/-- `l = r;` halts only by a revert. -/
theorem assign_revertOnly {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- `p x = e;` halts only by a revert. -/
theorem declLocal_revertOnly {p : PrimTy} (x : Var) (e : Val C Γ p) (σ : State C Γ) :
    (Stmt.run σ (.declLocal p x (some e))).RevertOnly :=
  (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _

/-- A correct program that halts only by a revert, and by the diamond does not revert, ends
where its postcondition holds.  (A diamond alone also allows `THalt.exhausted`.) -/
theorem total_of_correct {req : Fml C Γ} {P : Labelled C Γ Γ'} {ens : Claim C Γ'}
    (h : Correct req P ens) {σ : State C Γ} (hσ : holds σ req)
    (hd : holds σ (.modal .diamond P.erase .nil .tt)) (hr : (Prog.run σ P.erase).RevertOnly) :
    ∃ t, P.run (σ, History.entry σ) = .ok t ∧ ens.Holds t := by
  have hm := (holds_modal_iff σ P.erase .nil .tt).1 hd
  have he := P.run_erase (σ, History.entry σ)
  have hp := (h σ hσ).2
  have hs : (Prog.runSt σ P.erase).RevertOnly := hr.map' _
  revert he hp
  cases P.run (σ, History.entry σ) with
  | ok t => exact fun _ hp => ⟨t, rfl, hp.1⟩
  | error e =>
    intro he _
    have he : Prog.runSt σ P.erase = .error e := he.symm
    cases hs e he
    rw [he] at hm
    exact nomatch hm.1

end Kit

/-! ## The exchange through a local -/

/-- `a == \old(b) && b == \old(b)` -/
def bothOldB : Claim Two [.val .uint] :=
  TwoState.since (cdlIn![uint t, old, oldNet]{
    find(storage, a) = find(old, b) ∧ find(storage, b) = find(old, b) }) .entry

/-- `a == \old(b) && b == \old(a) && a == \old@half(a)` -/
def ensures : Claim Two [.val .uint] :=
  both .entry (cdlIn![uint t, old, oldNet]{
      find(storage, a) = find(old, b) ∧ find(storage, b) = find(old, a) })
    (.named "half") (cdlIn![uint t, old, oldNet]{ find(storage, a) = find(old, a) })

/-- `ensures` is its part since the entry and its part since `half`. -/
example (s : Config Two [.val .uint]) : ensures.Holds s ↔
    (TwoState.since (cdlIn![uint t, old, oldNet]{
      find(storage, a) = find(old, b) ∧ find(storage, b) = find(old, a) }) .entry).Holds s ∧
    (TwoState.since (cdlIn![uint t, old, oldNet]{
      find(storage, a) = find(old, a) }) (.named "half")).Holds s := both_holds rfl rfl s

/-- ```solidity
uint t = a; a = b;
label half;
assert a == \old(b) && b == \old(b);
b = t;
``` -/
def program : Labelled Two [] [.val .uint] :=
  .code (sol{ uint t = a; a = b; }) <| .label "half" <| .assert bothOldB <|
    .code (programOf cdlIn![uint t]{ [ b = t; ] true }).2 .nil

/-- The formula the rules leave of `program`. -/
def obligation : Fml Two [] :=
  match program.obligation .tt ensures with
  | .ok φ => φ
  | .error _ => .ff

/-- The strategy proves it. -/
theorem obligation_valid : Fml.Valid obligation := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- Every run of `program` does what its claims say, at `half` and at the end. -/
theorem correct : Correct .tt program ensures :=
  program.correct_of_obligation rfl obligation_valid

/-- Without its marks `program` is this Solidity. -/
theorem erase_program : program.erase = sol{ uint t = a; a = b; b = t; } := rfl

/-- `⟨ uint t = a; a = b; b = t; ⟩ true`, as the strategy proves it. -/
theorem program_ends :
    Fml.Valid (cdlIn![]{ ⟨ uint t = a; a = b; b = t; ⟩ true } : Fml Two []) := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- `program` ends from every state, the variables exchanged. -/
theorem total (σ : State Two []) :
    ∃ t, program.run (σ, History.entry σ) = .ok t ∧ ensures.Holds t :=
  total_of_correct correct trivial (program_ends σ) <|
    (cons_revertOnly (declLocal_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      Prog.run_revertOnly .nil rfl) σ

/-! ## Twice -/

/-- The second run, its label `L`: `uint u = a; a = b; label L; b = u;` -/
def again (L : Name) (Q : Labelled Two [.val .uint, .val .uint] [.val .uint, .val .uint]) :
    Labelled Two [.val .uint] [.val .uint, .val .uint] :=
  .code (programOf cdlIn![uint t]{ [ uint u = a; a = b; ] true }).2 <| .label L <|
    .code (programOf cdlIn![uint t, uint u]{ [ b = u; ] true }).2 Q

/-- `b == \old@first(a) && a == \old@second(a)`: `b` is what the first run left in `a`
halfway, `a` what the second did. -/
def kept : Claim Two [.val .uint, .val .uint] :=
  both (.named "first")
    (cdlIn![uint t, uint u, old, oldNet]{ find(storage, b) = find(old, a) })
    (.named "second")
    (cdlIn![uint t, uint u, old, oldNet]{ find(storage, a) = find(old, a) })

/-- `kept` is its part since `first` and its part since `second`. -/
example (s : Config Two [.val .uint, .val .uint]) : kept.Holds s ↔
    (TwoState.since (cdlIn![uint t, uint u, old, oldNet]{
      find(storage, b) = find(old, a) }) (.named "first")).Holds s ∧
    (TwoState.since (cdlIn![uint t, uint u, old, oldNet]{
      find(storage, a) = find(old, a) }) (.named "second")).Holds s := both_holds rfl rfl s

/-- `a == \old(a) && b == \old(b)` -/
def restored : Claim Two [.val .uint, .val .uint] :=
  TwoState.since (cdlIn![uint t, uint u, old, oldNet]{
    find(storage, a) = find(old, a) ∧ find(storage, b) = find(old, b) }) .entry

/-- ```solidity
uint t = a; a = b; label first; b = t;
uint u = a; a = b; label second; b = u;
assert b == \old@first(a) && a == \old@second(a);
``` -/
def twice : Labelled Two [] [.val .uint, .val .uint] :=
  .code (sol{ uint t = a; a = b; }) <| .label "first" <|
    .code (programOf cdlIn![uint t]{ [ b = t; ] true }).2 <| again "second" (.assert kept .nil)

/-- The formula the rules leave of `twice`. -/
def twiceObligation : Fml Two [] :=
  match twice.obligation .tt restored with
  | .ok φ => φ
  | .error _ => .ff

/-- The strategy proves it. -/
theorem twiceObligation_valid : Fml.Valid twiceObligation := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- Two exchanges restore the entry's values, each label its own run's. -/
theorem twice_correct : Correct .tt twice restored :=
  twice.correct_of_obligation rfl twiceObligation_valid

/-- `⟨ … ⟩ true` of the two exchanges, as the strategy proves it. -/
theorem twice_ends : Fml.Valid (cdlIn![]{
    ⟨ uint t = a; a = b; b = t; uint u = a; a = b; b = u; ⟩ true } : Fml Two []) := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- `twice` ends from every state, both variables as they were. -/
theorem twice_total (σ : State Two []) :
    ∃ t, twice.run (σ, History.entry σ) = .ok t ∧ restored.Holds t :=
  total_of_correct twice_correct trivial (twice_ends σ) <|
    (cons_revertOnly (declLocal_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (declLocal_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      Prog.run_revertOnly .nil rfl) σ

/-- The two runs with one label, `half`. -/
def sameLabel : Labelled Two [] [.val .uint, .val .uint] :=
  .code (sol{ uint t = a; a = b; }) <| .label "half" <|
    .code (programOf cdlIn![uint t]{ [ b = t; ] true }).2 <| again "half" .nil

/-- The first run's `half` is still in scope: the second is refused. -/
theorem sameLabel_refused : sameLabel.obligation .tt restored = .error (.redeclared "half") := rfl

/-! ## Without a local, by checked arithmetic -/

/-- `a == \old(a) + \old(b) && b == \old(a)` -/
def summed : Claim Two [] :=
  TwoState.since (cdlIn![old, oldNet]{
    find(storage, a) = find(old, a) + find(old, b) ∧ find(storage, b) = find(old, a) }) .entry

/-- `a == \old(b) && b == \old(a)` -/
def swapped : TwoState Two [] :=
  cdlIn![old, oldNet]{ find(storage, a) = find(old, b) ∧ find(storage, b) = find(old, a) }

/-- `a == \old(b) && b == \old(a) && b == \old@half(b)` -/
def sumsEnsures : Claim Two [] :=
  both .entry swapped (.named "half")
    (cdlIn![old, oldNet]{ find(storage, b) = find(old, b) })

/-- `sumsEnsures` is `swapped` since the entry and its part since `half`. -/
example (s : Config Two []) : sumsEnsures.Holds s ↔ (swapped.since .entry).Holds s ∧
    (TwoState.since (cdlIn![old, oldNet]{
      find(storage, b) = find(old, b) }) (.named "half")).Holds s := both_holds rfl rfl s

/-- ```solidity
a = a + b; b = a - b;
label half;
assert a == \old(a) + \old(b) && b == \old(a);
a = a - b;
``` -/
def sums : Labelled Two [] [] :=
  .code (sol{ a = a + b; b = a - b; }) <| .label "half" <| .assert summed <|
    .code (sol{ a = a - b; }) .nil

/-- The formula the rules leave of `sums`. -/
def sumsObligation : Fml Two [] :=
  match sums.obligation .tt sumsEnsures with
  | .ok φ => φ
  | .error _ => .ff

/-- The strategy proves it. -/
theorem sumsObligation_valid : Fml.Valid sumsObligation := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- Every run of `sums` that ends has exchanged the variables; a run may revert. -/
theorem sums_correct : Correct .tt sums sumsEnsures :=
  sums.correct_of_obligation rfl sumsObligation_valid

/-- The overflow condition, `a + b <= 2**256 - 1`, the sum unbounded. -/
def noOverflow : Fml Two [] := cdlIn![]{ find(storage, a) + find(storage, b) <=
  115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- `a + b <= 2**256 - 1 → ⟨ a = a + b; b = a - b; a = a - b; ⟩ true` -/
theorem sums_ends : Fml.Valid (.imp noOverflow
    cdlIn![]{ ⟨ a = a + b; b = a - b; a = a - b; ⟩ true }) := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- Under the overflow condition `sums` ends, the variables exchanged. -/
theorem sums_total (σ : State Two []) (h : holds σ noOverflow) :
    ∃ t, sums.run (σ, History.entry σ) = .ok t ∧ sumsEnsures.Holds t :=
  total_of_correct sums_correct trivial (sums_ends σ h) <|
    (cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      Prog.run_revertOnly .nil rfl) σ

/-- `a == 2**256 - 1 && b == 1` (`full_values`) -/
def full : State Two [] := match Prog.runT (State.init Two) (sol{
    a = 115792089237316195423570985008687907853269984665640564039457584007913129639935;
    b = 1; }) with
  | .ok σ => σ
  | .error _ => State.init Two

/-- What `full` holds. -/
theorem full_values : holds full cdlIn![]{ find(storage, a) =
    115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
      find(storage, b) = 1 } :=
  ⟨(holds_eq _ _ _).2 (by decide +kernel), (holds_eq _ _ _).2 (by decide +kernel)⟩

/-- `full` fails the overflow condition. -/
theorem full_overflows : ¬ holds full noOverflow := by
  intro h
  exact absurd ((holds_eq _ _ _).1 h) (by decide +kernel)

/-- Without the condition `sums` may revert: it does from `full`. -/
theorem sums_reverts : sums.run (full, History.entry full) = .error .revert := by
  have hr : Prog.runSt full sums.erase = .error .revert := by
    have : (Prog.run full sums.erase).halt? = some .revert := by decide +kernel
    unfold Prog.runSt
    revert this
    cases Prog.run full sums.erase with
    | ok => intro h; cases h
    | error e => intro h; cases h; rfl
  have he := sums.run_erase (full, History.entry full)
  rw [show Prog.runSt (full, History.entry full).1 sums.erase = _ from hr] at he
  revert he
  cases sums.run (full, History.entry full) with
  | ok => intro h; cases h
  | error e => intro h; cases h; rfl

/-! ## The local forgotten -/

/-- `a = b; label half; b = a;` -/
def forgets : Labelled Two [] [] :=
  .code (sol{ a = b; }) <| .label "half" <| .code (sol{ b = a; }) .nil

/-- `a == 0 && b == 1` -/
def apart : State Two [] := match Prog.runT (State.init Two) (sol{ b = 1; }) with
  | .ok σ => σ
  | .error _ => State.init Two

/-- `a == 0 && b == 1` -/
def isApart : Fml Two [] := cdlIn![]{ find(storage, a) = 0 ∧ find(storage, b) = 1 }

/-- `!(a == \old(b) && b == \old(a))` -/
def notSwapped : Claim Two [] := TwoState.since (.not swapped) .entry

/-- The formula the rules leave of `forgets` where `a == 0 && b == 1`. -/
def forgetsObligation : Fml Two [] :=
  match forgets.obligation isApart notSwapped with
  | .ok φ => φ
  | .error _ => .ff

/-- The strategy proves it. -/
theorem forgetsObligation_valid : Fml.Valid forgetsObligation := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- `⟨ a = b; b = a; ⟩ true`, as the strategy proves it. -/
theorem forgets_ends : Fml.Valid (cdlIn![]{ ⟨ a = b; b = a; ⟩ true } : Fml Two []) := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- `apart` is the state its docstring says. -/
theorem apart_isApart : holds apart isApart :=
  ⟨(holds_eq _ _ _).2 (by decide +kernel), (holds_eq _ _ _).2 (by decide +kernel)⟩

/-- From `apart`, `forgets` ends and the variables are not exchanged. -/
theorem forgets_fails : ∃ t, forgets.run (apart, History.entry apart) = .ok t ∧
    ¬ (swapped.since .entry).Holds t := by
  obtain ⟨t, ht, τ, hτ, hn⟩ := total_of_correct (forgets.correct_of_obligation
    (req := isApart) (ens := notSwapped) rfl forgetsObligation_valid) apart_isApart (forgets_ends _)
    ((cons_revertOnly (assign_revertOnly _ _) <|
      cons_revertOnly (assign_revertOnly _ _) <|
      Prog.run_revertOnly .nil rfl) _)
  refine ⟨t, ht, fun ⟨τ', hτ', h⟩ => ?_⟩
  cases Option.some.inj (hτ.symm.trans hτ')
  exact hn h

/-- The exchange claim is false of the program that forgets the local. -/
theorem forgets_incorrect : ¬ Correct .tt forgets (swapped.since .entry) := fun h => by
  obtain ⟨t, ht, hn⟩ := forgets_fails
  have := (h apart trivial).2
  rw [ht] at this
  exact hn this.1

/-- info: 'Solidity.Examples.LabelledOld.Exchange.both_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both_holds
/-- info: 'Solidity.Examples.LabelledOld.Exchange.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms correct
/-- info: 'Solidity.Examples.LabelledOld.Exchange.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total
/-- info: 'Solidity.Examples.LabelledOld.Exchange.twice_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twice_correct
/-- info: 'Solidity.Examples.LabelledOld.Exchange.twice_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twice_total
/-- info: 'Solidity.Examples.LabelledOld.Exchange.sameLabel_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms sameLabel_refused
/-- info: 'Solidity.Examples.LabelledOld.Exchange.sums_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sums_correct
/-- info: 'Solidity.Examples.LabelledOld.Exchange.sums_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sums_total
/-- info: 'Solidity.Examples.LabelledOld.Exchange.full_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_overflows
/-- info: 'Solidity.Examples.LabelledOld.Exchange.full_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_values
/-- info: 'Solidity.Examples.LabelledOld.Exchange.sums_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sums_reverts
/-- info: 'Solidity.Examples.LabelledOld.Exchange.forgets_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forgets_fails
/-- info: 'Solidity.Examples.LabelledOld.Exchange.forgets_incorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forgets_incorrect

end Solidity.Examples.LabelledOld.Exchange
