import Solidity.Calculus.ExactRun
import Solidity.Calculus.LabelledOld.Entry
import Solidity.Calculus.LabelledOld.Inductive
import Solidity.Calculus.Closers
import Solidity.Examples.LabelledOld.Programs

/-!
# Two labels, and a claim about each phase

`first = first + credit;` up to the label `mid`, then `amount` moved from `first` to
`second` up to the label `done`.  The claim `phases` relates `mid` to the entry and
the end to `mid`; it says too that `second` is at `mid` what it was at the entry, without
which the contract would not follow.  The contract `pots_contract`, proved from it, speaks of the entry
and the exit alone.

**Overflow.**  The program ends exactly where `needs` holds (`ends_iff`): neither
addition overflows, and `amount` is there to take.  The claims and the contract are of
partial correctness, so they need no precondition.  The `+` of a claim is checked too,
and two sums that both overflow are equal: `total_exact` is the sum over the integers.

**Controls.**  The claim with its labels exchanged is refuted from the state `start`
(`exchanged_not_correct`), and a program that sets `mid` in one branch only has no
obligation (`oneBranch_refused`).
-/

namespace Solidity.Examples.LabelledOld.Phases

open Solidity.LabelledOld

/-- `uint first; uint second;` -/
def Pots : Contract := contract!{ uint first; uint second; }

local instance : InContract := ⟨Pots⟩

/-- `uint credit, uint amount`, the last on top. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

open Lean Elab Term in
/-- A formula of the parameters, the state at an outer label (`old`) and at an inner
one (`oldMid`): `cdlIn!` has names for one pair of snapshots. -/
local elab "cdlMid!{ " φ:dl_fml " }" : term => do
  let raw ← liftMacroM (expandFml {} φ)
  elabAgainstQ (← `(Pots)) fun q => `((elabFmlAtC Pots
    [("credit", .val .uint), ("amount", .val .uint), ("old", .old), ("oldNet", .oldNet),
      ("oldMid", .old), ("oldMidNet", .oldNet)] $raw).map (Fml.quote $q))

/-! ## The program and its claims -/

/-- `first = first + credit;` -/
def credited : Prog Pots Params Params :=
  (programOf cdlIn![uint credit, uint amount]{ [ first = first + credit; ] true }).2

/-- `first = first - amount; second = second + amount;` -/
def moved : Prog Pots Params Params :=
  (programOf cdlIn![uint credit, uint amount]{
    [ first = first - amount; second = second + amount; ] true }).2

/-- ```solidity
first = first + credit;
label mid;
first = first - amount;
second = second + amount;
label done;
``` -/
def program : Labelled Pots Params Params :=
  .code credited <| .label "mid" <| .code moved <| .label "done" .nil

/-- Without its marks. -/
example : program.erase = (programOf cdlIn![uint credit, uint amount]{
    [ first = first + credit; first = first - amount; second = second + amount; ] true }).2 := rfl

/-- `\old@mid(first) == \old(first) + credit && \old@mid(second) == \old(second)`, and
`first + second == \old@mid(first) + \old@mid(second)`. -/
def phasesBody : TwoState Pots (Olds ++ Params) := cdlMid!{
  (find(oldMid, first) = find(old, first) + credit ∧ find(oldMid, second) = find(old, second)) ∧
    find(storage, first) + find(storage, second) = find(oldMid, first) + find(oldMid, second) }

/-- The claim about each phase, the inner state read at `L` and the outer at `M`. -/
def phasesAt (L M : Label) : Claim Pots Params := ⟨[L, M], phasesBody⟩

/-- The first phase since the entry, the second since `mid`. -/
abbrev phases : Claim Pots Params := phasesAt (.named "mid") .entry

/-- What each phase writes: `phases` with the second phase's assignments for its sum. -/
def movesBody : TwoState Pots (Olds ++ Params) := cdlMid!{
  (find(oldMid, first) = find(old, first) + credit ∧ find(oldMid, second) = find(old, second)) ∧
    find(storage, first) = find(oldMid, first) - amount ∧
      find(storage, second) = find(oldMid, second) + amount }

/-- `movesBody` since `mid` and the entry. -/
def moves : Claim Pots Params := ⟨[.named "mid", .entry], movesBody⟩

/-! ## Checked arithmetic -/

/-- An integer in range is the one value it is read back as. -/
theorem some_ofInt {z : PrimTy.uint.Denote} {n : Int} :
    some z = PrimTy.ofInt? .uint n ↔ z.1 = n := by
  show some z = (if h : PrimTy.uint.inRange n = true then some ⟨n, h⟩ else none) ↔ _
  split
  · rw [Option.some.injEq]; exact Subtype.ext_iff
  · next hn => simp only [reduceCtorEq, false_iff]; exact fun h => hn (h ▸ z.2)

/-- A checked sum that returns is the integers'. -/
theorem add_some {x y z : PrimTy.uint.Denote} :
    some z = binopT .add rfl x (some y) ↔ z.1 = x.1 + y.1 := some_ofInt

/-- A checked difference that returns is the integers'. -/
theorem sub_some {x y z : PrimTy.uint.Denote} :
    some z = binopT .sub rfl x (some y) ↔ z.1 = x.1 - y.1 := some_ofInt

/-- Checked sums of one integer value are one, halting or not. -/
theorem add_congr {x y x' y' : PrimTy.uint.Denote} (h : x.1 + y.1 = x'.1 + y'.1) :
    binopT .add rfl x (some y) = binopT .add rfl x' (some y') :=
  congrArg (PrimTy.ofInt? .uint) h

/-- What a state variable holds in a storage. -/
def held (n : Name) (h : Pots.rootType n = some (.prim .uint)) (st : Storage Pots) :
    PrimTy.uint.Denote :=
  (Storage.obs st).word (Op0.denote (State.init Pots) (.root n h))

/-- `first` in a storage. -/
abbrev first := held "first" rfl
/-- `second` in a storage. -/
abbrev second := held "second" rfl
/-- The parameter `credit`. -/
abbrev credit (σ : State Pots Params) : PrimTy.uint.Denote := TEnv.get (.there .here) σ.env
/-- The parameter `amount`. -/
abbrev amount (σ : State Pots Params) : PrimTy.uint.Denote := TEnv.get .here σ.env

/-- An amount moved leaves the sum. -/
theorem phases_of_moves (σ : State Pots (Olds ++ (Olds ++ Params))) (h : holds σ movesBody) :
    holds σ phasesBody := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₂ := sub_some.1 h₂
  have h₃ := add_some.1 h₃
  exact ⟨h₁, add_congr (by omega)⟩

/-! ## The proof -/

/-- The formula the rules leave of `program`, for a claim at its end. -/
def obligation (A : Claim Pots Params) : Fml Pots Params :=
  match program.obligation .tt A with
  | .ok φ => φ
  | .error _ => .ff

/-- The strategy closes the obligation of the assignments. -/
theorem moves_valid : ∀ σ, holds σ (obligation moves) := by
  refine holds_anyState (Proves.sound (R := .all) ?_)
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- The obligation of `phases`, from the one of the assignments under its updates. -/
theorem obligation_valid : ∀ σ, holds σ (obligation phases) := by
  intro σ h
  refine holds_upd_mono (modalMono (holds_upd_mono (modalMono (holds_upd_mono ?_)))) σ (moves_valid σ h)
  exact fun τ hτ => phases_of_moves (τ.withEnv τ.env.2.2) hτ

/-- **Every run does what the claim about each phase says.** -/
theorem correct : Correct .tt program phases :=
  program.correct_of_obligation (φ := obligation phases) rfl obligation_valid

/-! ## The contract -/

/-- `first + second == \old(first) + credit + \old(second)` -/
def grown : TwoState Pots Params := cdlIn![uint credit, uint amount, old, oldNet]{
  find(storage, first) + find(storage, second) = find(old, first) + credit + find(old, second) }

/-- What a claim at two labels reads. -/
theorem holds_two {Γ : Ctx} {L M : Label} {φ : Fml Pots (Olds ++ (Olds ++ Γ))} {t : Config Pots Γ}
    (h : (Claim.mk [L, M] φ).Holds t) : ∃ s u, t.2 L = some s ∧ t.2 M = some u ∧
      holds (t.1.withEnv (TEnv.olds s.2 s.1 (TEnv.olds u.2 u.1 t.1.env))) φ := by
  obtain ⟨τ, hτ, h⟩ := h
  simp only [recall, Option.map_some, Option.bind_eq_some_iff] at hτ
  obtain ⟨s, hs, hτ⟩ := hτ
  cases hu : t.2 M with
  | none => simp [hu] at hτ
  | some u =>
    simp only [hu, Option.bind_some, Option.map_some, Option.some.injEq] at hτ
    exact ⟨s, u, hs, rfl, hτ ▸ h⟩

/-- The two phases give the whole. -/
theorem grown_of_phases (t : Config Pots Params) (h : phases.Holds t) :
    (grown.since .entry).Holds t := by
  obtain ⟨s, u, -, hu, ⟨h₁, h₂⟩, h₃⟩ := holds_two h
  refine ⟨t.1.withEnv (TEnv.olds u.2 u.1 t.1.env), ?_, ?_⟩
  · simp only [TwoState.since, recall, hu, Option.bind_some, Option.map_some]
  · have h₁ : some (first s.1) = binopT .add rfl (first u.1) (some (credit t.1)) := h₁
    have h₂ : some (second s.1) = some (second u.1) := h₂
    show binopT .add rfl (first t.1.storage) (some (second t.1.storage)) =
      (binopT .add rfl (first u.1) (some (credit t.1))).bind fun x =>
        binopT .add rfl x (some (second u.1))
    rw [← h₁, ← h₂]
    exact h₃

/-- **The contract of the program without its marks**: the credit is all it adds. -/
theorem pots_contract :
    FunContract (CallRet.none (Γ := [])) program.erase .tt grown .box :=
  funContract_of_correct (req' := .tt) rfl correct (fun _ h => h) grown_of_phases

/-! ## The runs that end -/

/-- A run writes no parameter. -/
theorem params_kept {σ : State Pots Params} {t : Config Pots Params}
    (h : program.run (σ, History.entry σ) = .ok t) :
    credit t.1 = credit σ ∧ amount t.1 = amount σ := by
  have he := program.run_erase (σ, History.entry σ)
  rw [h] at he
  obtain ⟨o, ho, hs⟩ := tmap_ok_inv he.symm
  have hf := (Prog.run_frame (μ := .nonpayable) _ rfl 0 ho).2
  change o.st = t.1 at hs
  rw [← hs]
  exact ⟨eq_of_heq (hf _ (.there .here) (Nat.zero_le _) (by decide)),
    eq_of_heq (hf _ .here (Nat.zero_le _) (by decide))⟩

/-- **The phases of a run that ends, over the integers.** -/
theorem phases_exact {σ : State Pots Params} {t : Config Pots Params}
    (h : program.run (σ, History.entry σ) = .ok t) :
    ∃ mid, t.2 (.named "mid") = some mid ∧
      (first mid.1).1 = (first σ.storage).1 + (credit σ).1 ∧
      (second mid.1).1 = (second σ.storage).1 ∧
      (first t.1.storage).1 = (first mid.1).1 - (amount σ).1 ∧
      (second t.1.storage).1 = (second mid.1).1 + (amount σ).1 := by
  have hm := (program.correct_of_obligation (φ := obligation moves) (ens := moves) rfl
    moves_valid σ trivial).2
  rw [h] at hm
  obtain ⟨s, u, hs, hu, ⟨h₁, h₂⟩, h₃, h₄⟩ := holds_two hm.1
  cases (program.run_entry _ t h).symm.trans hu
  rw [← (params_kept h).1, ← (params_kept h).2]
  exact ⟨s, hs, add_some.1 h₁, congrArg Subtype.val (Option.some.inj h₂), sub_some.1 h₃,
    add_some.1 h₄⟩

/-- The credit is all a run adds, over the integers: also where the sum is no `uint`. -/
theorem total_exact {σ : State Pots Params} {t : Config Pots Params}
    (h : program.run (σ, History.entry σ) = .ok t) :
    (first t.1.storage).1 + (second t.1.storage).1 =
      (first σ.storage).1 + (credit σ).1 + (second σ.storage).1 := by
  obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := phases_exact h
  omega

/-- Neither addition overflows, and `amount` is there to take. -/
def needs : Fml Pots Params := cdlIn![uint credit, uint amount]{
  amount <= first + credit ∧
    second + amount <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- What `mid` leaves of `needs`. -/
def needsAtMid : Fml Pots Params := cdlIn![uint credit, uint amount]{
  amount <= first ∧
    second + amount <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- From `needs` the credit does not revert, and leaves `needsAtMid`. -/
theorem credited_valid : ∀ σ, holds σ (.imp needs (.modal .diamond credited .nil needsAtMid)) := by
  refine holds_anyState (Proves.sound (R := .all) ?_)
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- From `needsAtMid` the move does not revert. -/
theorem moved_valid : ∀ σ, holds σ (.imp needsAtMid (.modal .diamond moved .nil .tt)) := by
  refine holds_anyState (Proves.sound (R := .all) ?_)
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- An assignment ends or reverts: it is not `exhausted`, which the diamond accepts. -/
theorem assign_ends (l : Loc Pots Params (.prim .uint)) (r : Src Pots Params (.prim .uint))
    (σ : State Pots Params) : (Stmt.runSt σ (.assign l r)).Ends :=
  ((ExactStatement.assign l r).ends σ).map _

/-- What the diamond says of a program that is not `exhausted`. -/
theorem runs_of_diamond {P : Prog Pots Params Params} {φ : Fml Pots Params} {σ : State Pots Params}
    (hP : (Prog.runSt σ P).Ends) (h : holds σ (.modal .diamond P .nil φ)) :
    ∃ τ, Prog.runSt σ P = .ok τ ∧ holds τ φ := by
  have h := (holds_modal_iff σ P .nil φ).1 h
  cases hp : Prog.runSt σ P with
  | ok τ => rw [hp] at h; exact ⟨τ, rfl, h.1⟩
  | error e => rw [hp] at h hP; exact absurd (congrArg Except.error h.1) hP.2

/-- **The program ends exactly where `needs` holds.** -/
theorem ends_iff (σ : State Pots Params) :
    (∃ t, program.run (σ, History.entry σ) = .ok t) ↔ holds σ needs := by
  have le_max (x : PrimTy.uint.Denote) : 0 ≤ x.1 ∧ x.1 < 2 ^ 256 := by
    simpa [PrimTy.inRange] using x.2
  constructor
  · intro ⟨t, h⟩
    obtain ⟨mid, _, h₁, h₂, h₃, h₄⟩ := phases_exact h
    refine ⟨?_, ?_⟩
    · show binopT .le rfl (amount σ) (binopT .add rfl (first σ.storage) (some (credit σ))) = some true
      rw [← add_some.2 h₁, binopT_some]
      refine congrArg some (decide_eq_true ?_)
      have := le_max (first t.1.storage)
      omega
    · show (binopT .add rfl (second σ.storage) (some (amount σ))).bind
        (fun x => binopT .le rfl x (some (uintOfNat
          115792089237316195423570985008687907853269984665640564039457584007913129639935))) = some true
      rw [← add_some.2 (h₂ ▸ h₄), Option.bind_some, binopT_some]
      refine congrArg some (decide_eq_true ?_)
      have hM : (uintOfNat 115792089237316195423570985008687907853269984665640564039457584007913129639935).1 =
          115792089237316195423570985008687907853269984665640564039457584007913129639935 := by decide +kernel
      have := (le_max (second t.1.storage)).2
      rw [hM]
      omega
  · intro h
    obtain ⟨τ, hτ, h⟩ := runs_of_diamond (P := credited) (by
      show (Prog.runSt σ (.cons _ .nil)).Ends
      rw [Prog.runSt_cons]
      exact (assign_ends _ _ σ).bind fun _ => .ok _) (credited_valid σ h)
    obtain ⟨υ, hυ, -⟩ := runs_of_diamond (P := moved) (by
      show (Prog.runSt τ (.cons _ (.cons _ .nil))).Ends
      rw [Prog.runSt_cons]
      refine (assign_ends _ _ τ).bind fun ρ => ?_
      rw [Prog.runSt_cons]
      exact (assign_ends _ _ ρ).bind fun _ => .ok _) (moved_valid τ h)
    refine ⟨(υ, ((History.entry σ).capture (.named "mid") τ).capture (.named "done") υ), ?_⟩
    show (Prog.runSt σ credited).bind _ = _
    rw [hτ]
    show (Prog.runSt τ moved).bind _ = _
    rw [hυ]
    rfl

/-! ## Controls -/

/-- `first == 0`, `second == 0`, `credit == 2`, `amount == 1`. -/
def start : State Pots Params :=
  ((State.init Pots).push (t := .val .uint) (uintOfNat 2)).push (t := .val .uint) (uintOfNat 1)

/-- The run from `start` ends, `done` captured there. -/
theorem start_ends : ∃ t, program.run (start, History.entry start) = .ok t ∧
    t.2 (.named "done") = some (t.1.storage, t.1.net) := ⟨_, rfl, rfl⟩

/-- **The labels of the claim exchanged**, `mid` for the entry: false from `start`,
where `first` is `0` at the entry and `2` at `mid`. -/
theorem swapped_refuted : ¬ Meets program (phasesAt .entry (.named "mid"))
    (start, History.entry start) := by
  intro hc
  obtain ⟨t, ht, -⟩ := start_ends
  obtain ⟨mid, hm, h, -⟩ := phases_exact ht
  have hc := hc.2
  rw [ht] at hc
  obtain ⟨s, u, hs, hu, ⟨h₁, -⟩, -⟩ := holds_two hc.1
  cases (program.run_entry _ t ht).symm.trans hs
  cases hm.symm.trans hu
  have h₁ := add_some.1 h₁
  change (first start.storage).1 = (first mid.1).1 + (credit t.1).1 at h₁
  rw [(params_kept ht).1] at h₁
  have : (credit start).1 = 2 := rfl
  omega

/-- **The labels of the program exchanged**, `done` for `mid`: false from `start`,
where `first` is `1` at `done`. -/
theorem done_refuted : ¬ Meets program (phasesAt (.named "done") .entry)
    (start, History.entry start) := by
  intro hc
  obtain ⟨t, ht, hd⟩ := start_ends
  obtain ⟨mid, -, h, -, h', -⟩ := phases_exact ht
  have hc := hc.2
  rw [ht] at hc
  obtain ⟨s, u, hs, hu, ⟨h₁, -⟩, -⟩ := holds_two hc.1
  cases hd.symm.trans hs
  cases (program.run_entry _ t ht).symm.trans hu
  have h₁ := add_some.1 h₁
  change (first t.1.storage).1 = (first start.storage).1 + (credit t.1).1 at h₁
  rw [(params_kept ht).1] at h₁
  have : (amount start).1 = 1 := rfl
  omega

/-- Neither exchanged claim is one the program is correct for. -/
theorem exchanged_not_correct : ¬ Correct .tt program (phasesAt .entry (.named "mid")) ∧
    ¬ Correct .tt program (phasesAt (.named "done") .entry) :=
  ⟨fun h => swapped_refuted (h start trivial), fun h => done_refuted (h start trivial)⟩

/-- `if (amount <= first) { label mid; } first = first - amount; second = second + amount; label done;`,
after the credit. -/
def oneBranch : Labelled Pots Params Params :=
  .code credited <|
    .ite (.binop .le rfl rfl (.simple (.local .here)) (.read (.root "first" rfl)))
      (.label "mid" .nil) .nil <|
    .code moved <| .label "done" .nil

/-- Refused: the other branch has no `mid`. -/
theorem oneBranch_refused :
    oneBranch.obligation .tt phases = .error (.outOfScope (.named "mid")) := rfl

/-- info: 'Solidity.Examples.LabelledOld.Phases.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms correct

/-- info: 'Solidity.Examples.LabelledOld.Phases.pots_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pots_contract

/-- info: 'Solidity.Examples.LabelledOld.Phases.ends_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_iff

/-- info: 'Solidity.Examples.LabelledOld.Phases.total_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total_exact

/-- info: 'Solidity.Examples.LabelledOld.Phases.exchanged_not_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exchanged_not_correct

/-- info: 'Solidity.Examples.LabelledOld.Phases.oneBranch_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms oneBranch_refused

end Solidity.Examples.LabelledOld.Phases
