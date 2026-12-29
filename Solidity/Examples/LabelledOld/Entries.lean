import Solidity.Calculus.LabelledOld.Inductive
import Solidity.Calculus.Closers
import Solidity.Examples.LabelledOld.Programs

/-!
# Mapping entries compared with their value at a label

A fee is taken from `bal[a]`, `charged` is set, and an amount moves from
`bal[a]` to `bal[b]`.  The claims at the end read an entry of the mapping now,
at `charged` and at `entry`.

* `a != b`: `program_correct`.  Any `a`, `b` and every other key: `others_correct`.
* `a == b`: `settled_correct` is what holds; `aliased_paid_fails` and
  `aliased_kept_fails` refute two of the three claims, so `aliased_moved_fails`.
* The label set before the fee: `early_feeTaken_fails`.
* Overflow: the run ends (`ends`, `ends_aliased`) where `bal[a]` covers the fee
  and the amount and, for `a != b`, `bal[b]` has room for the amount; and only
  there (`room_needed`, `room_needed_aliased`).

Subtraction in a claim has no value below zero and a read always has one, so
`bal[a] == y - z` also says `z <= y`.
-/

namespace Solidity.Examples.LabelledOld.Entries

open Solidity.LabelledOld

/-- Balances, and the fee a transfer costs. -/
def Vault : Contract := contract!{ mapping(uint => uint) bal; uint fee; }

local instance : InContract := ⟨Vault⟩

/-- The parameters `uint a, uint b, uint amount`. -/
abbrev Params : Ctx := [.val .uint, .val .uint, .val .uint]

/-- `bal[a] -= fee;` -/
def takeFee : Prog Vault Params Params :=
  (programOf cdlIn![uint a, uint b, uint amount]{ [ bal[a] -= fee; ] true }).2

/-- `bal[a] -= amount; bal[b] += amount;` -/
def move : Prog Vault Params Params :=
  (programOf cdlIn![uint a, uint b, uint amount]{ [ bal[a] -= amount; bal[b] += amount; ] true }).2

/-- ```solidity
bal[a] -= fee;
label charged;
bal[a] -= amount; bal[b] += amount;
``` -/
def program : Labelled Vault Params Params :=
  .code takeFee <| .label "charged" <| .code move .nil

/-- The label too soon: `label charged; bal[a] -= fee; bal[a] -= amount; bal[b] += amount;` -/
def early : Labelled Vault Params Params :=
  .label "charged" <| .code takeFee <| .code move .nil

/-! ## The claims -/

/-- A formula of the state now, at `charged` and at `entry`. -/
abbrev Since := Fml Vault (Olds ++ (Olds ++ Params))

/-- The claim at the labels `charged` and `entry`. -/
def claim (φ : Since) : Claim Vault Params := ⟨[.named "charged", .entry], φ⟩

open Lean Elab Term in
/-- `cdlIn!` over `Since`: `find(charged, p)` reads `p` at the label,
`find(old, p)` at the entry. -/
local elab "since!{ " φ:dl_fml " }" : term => do
  let raw ← liftMacroM (expandFml {} φ)
  elabAgainstQ (← `(Vault)) fun q => `((elabFmlAtC Vault
    [("a", .val .uint), ("b", .val .uint), ("amount", .val .uint), ("old", .old), ("oldNet", .oldNet),
      ("charged", .old), ("chargedNet", .oldNet)] $raw).map (Fml.quote $q))

/-- `\old@charged(bal[a]) == \old(bal[a]) - \old(fee)` -/
def feeTaken : Since := since!{ find(charged, bal[a]) = find(old, bal[a]) - find(old, fee) }

/-- `bal[a] == \old@charged(bal[a]) - amount` -/
def paid : Since := since!{ find(storage, bal[a]) = find(charged, bal[a]) - amount }

/-- `\old@charged(bal[b]) == \old(bal[b])` -/
def kept : Since := since!{ find(charged, bal[b]) = find(old, bal[b]) }

/-- The three together. -/
def moved : Claim Vault Params := claim (.and feeTaken (.and paid kept))

/-- Every other entry is the same at `entry`, at `charged` and now. -/
def others : Claim Vault Params := claim since!{ ∀ uint k; (¬ k = a ∧ ¬ k = b) →
  (find(charged, bal[k]) = find(old, bal[k]) ∧ find(storage, bal[k]) = find(charged, bal[k])) }

/-- What `a == b` leaves: the fee is gone, and the amount came back. -/
def settled : Claim Vault Params := claim (.and feeTaken since!{
  find(storage, bal[a]) = find(charged, bal[a]) })

/-- `a != b` -/
def distinct : Fml Vault Params := cdlIn![uint a, uint b, uint amount]{ ¬ a = b }

/-- `a == b` -/
def aliased : Fml Vault Params := cdlIn![uint a, uint b, uint amount]{ a = b }

/-! ## The obligations, proved -/

/-- The formula the rules leave. -/
def obligation (req : Fml Vault Params) (ens : Claim Vault Params) : Fml Vault Params :=
  match program.obligation req ens with
  | .ok φ => φ
  | .error _ => .ff

/-- `program` is correct where its obligation is proved, whatever the parameters. -/
theorem correct_of {req : Fml Vault Params} {ens : Claim Vault Params}
    (h : program.obligation req ens = .ok (obligation req ens))
    (hp : Proves Vault .all [] (anyState Params) (obligation req ens)) : Correct req program ens :=
  program.correct_of_obligation h (holds_anyState hp.sound)

/-- `a != b`: the fee, the amount and the entry of `b`. -/
theorem program_correct : Correct distinct program moved :=
  correct_of rfl (by sol_prove)

/-- Every other entry is as it was, `a == b` or not.  The rules take the
quantified claim: it has an obligation. -/
theorem others_correct : Correct .tt program others :=
  correct_of rfl (by sol_prove)

/-- `a == b`: the entry ends as it was at the label. -/
theorem settled_correct : Correct aliased program settled :=
  correct_of rfl (by sol_prove)

/-! ## Overflow -/

/-- For `a != b`: `bal[a]` covers the fee and then the amount, and `bal[b]` has room for it. -/
def room : Fml Vault Params := cdlIn![uint a, uint b, uint amount]{
  fee <= bal[a] ∧ amount <= bal[a] - fee ∧ ¬ a = b ∧
    bal[b] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount }

/-- For `a == b`: `bal[a]` covers both; the amount comes back to where it was. -/
def roomAliased : Fml Vault Params := cdlIn![uint a, uint b, uint amount]{
  fee <= bal[a] ∧ amount <= bal[a] - fee ∧ a = b }

/-- The arithmetic bounds of `room` on the values at `entry`.  It does not say `a != b`, which
`room_needed` has as its precondition. -/
def roomAtEntry : Claim Vault Params := TwoState.since (cdlIn![uint a, uint b, uint amount, old, oldNet]{
  find(old, fee) <= find(old, bal[a]) ∧ amount <= find(old, bal[a]) - find(old, fee) ∧
    find(old, bal[b]) <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount }) .entry

/-- An operator assignment ends or reverts: it exhausts nothing. -/
theorem opAssign_ends {Γ : Ctx} (σ : State Vault Γ) {p : PrimTy} (op : BinOp) (hp hr) (l : OpLoc Vault Γ p)
    (r : Val Vault Γ p) : (Stmt.runSt σ (.opAssign op hp hr l r)).Ends :=
  ((Val.evalT_ends σ r).bind fun v => OpLoc.storeT_ends σ op l v).map _

/-- The program ends where the total modality of it without its marks is proved. -/
theorem ends_of {req : Fml Vault Params}
    (hp : Proves Vault .all [] (anyState Params) (.imp req (.modal .diamond program.erase .nil .tt)))
    (σ : State Vault Params) (hσ : holds σ req) :
    ∃ t, program.run (σ, History.entry σ) = .ok t := by
  have hq : (Prog.runSt σ program.erase).Ends := by
    show (Prog.runSt σ (.cons (.opAssign ..) (.cons (.opAssign ..) (.cons (.opAssign ..) .nil)))).Ends
    simp only [Prog.runSt_cons]
    exact (opAssign_ends ..).bind fun _ => (opAssign_ends ..).bind fun _ => (opAssign_ends ..).bind fun _ => .ok _
  have he := Labelled.run_erase program (σ, History.entry σ)
  have hm := ((holds_modal_iff σ program.erase .nil .tt).1 (holds_anyState hp.sound σ hσ)).1
  cases hr : program.run (σ, History.entry σ) with
  | ok t => exact ⟨t, rfl⟩
  | error e =>
    rw [hr] at he
    rw [← he] at hm hq
    exact absurd (congrArg Except.error (hm : e = .exhausted)) hq.2

/-- With `room`, the program ends: no subtraction or addition reverts. -/
theorem ends (σ : State Vault Params) (h : holds σ room) :
    ∃ t, program.run (σ, History.entry σ) = .ok t :=
  ends_of (by sol_prove; sol_leaf; sol_close) σ h

/-- The same for `a == b`, with no condition on the addition. -/
theorem ends_aliased (σ : State Vault Params) (h : holds σ roomAliased) :
    ∃ t, program.run (σ, History.entry σ) = .ok t :=
  ends_of (by sol_prove; sol_leaf; sol_close) σ h

/-- Given `a != b`, the bounds of `room` held at the entry of every run that ends. -/
theorem room_needed : Correct distinct program roomAtEntry :=
  correct_of rfl (by sol_prove; sol_leaf; sol_close)

/-- The arithmetic bounds of `roomAliased` on the values at `entry`.  It does not say `a == b`,
which `room_needed_aliased` has as its precondition. -/
def roomAliasedAtEntry : Claim Vault Params := TwoState.since (cdlIn![uint a, uint b, uint amount, old, oldNet]{
  find(old, fee) <= find(old, bal[a]) ∧ amount <= find(old, bal[a]) - find(old, fee) }) .entry

/-- Given `a == b`, the bounds of `roomAliased` held at the entry of every run that ends. -/
theorem room_needed_aliased : Correct aliased program roomAliasedAtEntry :=
  correct_of rfl (by sol_prove; sol_leaf; sol_close)

/-! ## The claims that fail -/

/-- An equation false where the run from `σ` ends refutes the claim. -/
theorem refuted {req : Fml Vault Params} {P : Labelled Vault Params Params}
    {x y : Tm Vault (Olds ++ (Olds ++ Params)) (.val .uint)} (σ : State Vault Params) (hσ : holds σ req)
    (he : ((P.run (σ, .entry σ)).toOption.bind fun t => (recall t.2 t.1 [.named "charged", .entry]).map
      fun τ => decide (x.denote τ = y.denote τ)) = some false) : ¬ Correct req P (claim (.eq x y)) := by
  intro h
  have h := (h σ hσ).2
  cases hr : P.run (σ, .entry σ) with
  | error => rw [hr] at he; cases he
  | ok t =>
    rw [hr] at h he
    obtain ⟨⟨τ, hτ, hx⟩, -⟩ := h
    change (recall t.2 t.1 [.named "charged", .entry]).map _ = _ at he
    change recall t.2 t.1 [.named "charged", .entry] = _ at hτ
    rw [hτ] at he
    exact of_decide_eq_false (Option.some.inj he) hx

/-- `fee == 1`, `bal[1] == 10`, every other entry `0`, and the arguments `a`, `b` and `amount`. -/
noncomputable def start (a b amount : Nat) : State Vault Params :=
  let σ := match Prog.runSt (State.init Vault) (sol{ fee = 1; bal[1] = 10; } : Prog Vault [] []) with
    | .ok σ => σ
    | .error _ => State.init Vault
  ((σ.push (t := .val .uint) (uintOfNat a)).push (t := .val .uint) (uintOfNat b)).push
    (t := .val .uint) (uintOfNat amount)

/-- `a == b == 1`, `amount == 2`: now `bal[1] == 9`, as at `charged`, and not `7`. -/
theorem aliased_paid_fails : ¬ Correct aliased program (claim paid) :=
  refuted (start 1 1 2) rfl (by decide +kernel)

/-- `a == b == 1`: `bal[1] == 9` at `charged` and `10` at the entry. -/
theorem aliased_kept_fails : ¬ Correct aliased program (claim kept) :=
  refuted (start 1 1 2) rfl (by decide +kernel)

/-- So `program_correct` needs `a != b`. -/
theorem aliased_moved_fails : ¬ Correct aliased program moved := fun h =>
  aliased_kept_fails fun σ hσ => ⟨(h σ hσ).1, by
    have h := (h σ hσ).2
    revert h
    cases program.run (σ, History.entry σ) with
    | error => exact id
    | ok => exact fun ⟨⟨τ, hτ, hx⟩, hn⟩ => ⟨⟨τ, hτ, hx.2.2⟩, hn⟩⟩

/-- **The control.**  With the label before the fee, `bal[1] == 10` at both
labels: `a == 1`, `b == 2`, `amount == 2`. -/
theorem early_feeTaken_fails : ¬ Correct distinct early (claim feeTaken) :=
  refuted (start 1 2 2) (by intro h; exact absurd h (by show ¬ (_ = _); decide +kernel)) (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.LabelledOld.Entries.program_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_correct
/-- info: 'Solidity.Examples.LabelledOld.Entries.others_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms others_correct
/-- info: 'Solidity.Examples.LabelledOld.Entries.settled_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms settled_correct
/-- info: 'Solidity.Examples.LabelledOld.Entries.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends
/-- info: 'Solidity.Examples.LabelledOld.Entries.ends_aliased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_aliased
/-- info: 'Solidity.Examples.LabelledOld.Entries.room_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room_needed
/-- info: 'Solidity.Examples.LabelledOld.Entries.room_needed_aliased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room_needed_aliased
/-- info: 'Solidity.Examples.LabelledOld.Entries.aliased_paid_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aliased_paid_fails
/-- info: 'Solidity.Examples.LabelledOld.Entries.aliased_kept_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aliased_kept_fails
/-- info: 'Solidity.Examples.LabelledOld.Entries.aliased_moved_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aliased_moved_fails
/-- info: 'Solidity.Examples.LabelledOld.Entries.early_feeTaken_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms early_feeTaken_fails

end Solidity.Examples.LabelledOld.Entries
