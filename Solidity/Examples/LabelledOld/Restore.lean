import Solidity.Calculus.LabelledOld.Entry
import Solidity.Calculus.LabelledOld.Inductive
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalSpec.Basic
import Solidity.Examples.LabelledOld.Programs

/-!
# A variable changed for a while and then restored

The program sets `fee` to 0, adds to `total` and writes the saved fee back.  The
label `free` stands where the fee is 0, so the claims relate three states: the
entry, `free` and the exit (`correct`).  The contract read off them speaks of
the entry and the exit alone, and `fee` is in its frame though the program
writes it twice (`contract`, `frames_fee`).

**Overflow.**  `correct` and `contract` are partial and ask for nothing: a run
that overflows reverts.  The program ends exactly where `total + amount` does
not overflow (`ends_iff`), reverts elsewhere (`overflow_reverts`), and under
that condition the contract holds at the diamond (`contract_total`).

**Controls**, refuted from `fee == 5`: without the write back the fee at the exit need not be the
entry's (`forgetful_wrong`), and with the label before `fee = 0` the fee at the
label need not be 0 (`early_wrong`); the other three claims hold of each
(`forgetful_rest`, `early_rest`).
-/

namespace Solidity.Examples.LabelledOld.Restore

open Solidity.LabelledOld

/-- A till: the fee it charges and the total it collected. -/
def Till : Contract := contract!{ uint fee; uint total; }

local instance : InContract := ⟨Till⟩

/-- The parameter `amount`. -/
abbrev Params : Ctx := [.val .uint]

/-- The locals at the exit: `saved`, then `amount`. -/
abbrev Locals : Ctx := [.val .uint, .val .uint]

/-! ## The program -/

/-- `uint saved = fee;` -/
def save : Prog Till Params Locals :=
  (programOf cdlIn![uint amount]{ [ uint saved = fee; ] true }).2

/-- `fee = 0;` -/
def clear : Prog Till Locals Locals :=
  (programOf cdlIn![uint amount, uint saved]{ [ fee = 0; ] true }).2

/-- `total = total + amount;` -/
def add : Prog Till Locals Locals :=
  (programOf cdlIn![uint amount, uint saved]{ [ total = total + amount; ] true }).2

/-- `fee = saved;` -/
def restore : Prog Till Locals Locals :=
  (programOf cdlIn![uint amount, uint saved]{ [ fee = saved; ] true }).2

/-- ```solidity
uint saved = fee;
fee = 0;
label free;
total = total + amount;
fee = saved;
``` -/
def program : Labelled Till Params Locals :=
  .code save <| .code clear <| .label "free" <| .code add <| .code restore .nil

/-- Without its label the program is this Solidity, with two writes to `fee`. -/
theorem erase_program : program.erase = (programOf cdlIn![uint amount]{
    [ uint saved = fee; fee = 0; total = total + amount; fee = saved; ] true }).2 := rfl

/-! ## The claims

Each is read at the exit, over the states at `free` and at the entry.  The
notation has one name for a snapshot, `old`, so the reads are written as terms. -/

/-- The labels the claims read. -/
abbrev labels : List Label := [.named "free", .entry]

/-- `x` in the current state. -/
def now {Γ : Ctx} (x : Name) (h : Till.rootType x = some (.prim .uint) := by rfl) :
    Tm Till Γ (.val .uint) := .app2 .find (.app0 .storage) (.app0 (.root x h))

/-- `\old@free(x)` -/
def atFree (x : Name) (h : Till.rootType x = some (.prim .uint) := by rfl) :
    Tm Till (Snaps labels Locals) (.val .uint) :=
  .app2 .find (.pvS (.there .here)) (.app0 (.root x h))

/-- `\old(x)` -/
def atEntry (x : Name) (h : Till.rootType x = some (.prim .uint) := by rfl) :
    Tm Till (Snaps labels Locals) (.val .uint) :=
  .app2 .find (.pvS (.there (.there (.there .here)))) (.app0 (.root x h))

/-- The parameter `amount`, under `saved` and the four snapshots. -/
def amount : Tm Till (Snaps labels Locals) (.val .uint) :=
  .pvV (.there (.there (.there (.there (.there .here)))))

/-- `\old@free(fee) == 0` -/
def feeFreed : Fml Till (Snaps labels Locals) :=
  .eq (atFree "fee") (.app0 (.lit (PrimTy.dflt .uint)))

/-- `fee == \old(fee)` -/
def feeRestored : Fml Till (Snaps labels Locals) := .eq (now "fee") (atEntry "fee")

/-- `total == \old@free(total) + amount` -/
def totalAdded : Fml Till (Snaps labels Locals) :=
  .eq (now "total") (.app2 (.binop .add rfl) (atFree "total") amount)

/-- `\old@free(total) == \old(total)` -/
def totalKept : Fml Till (Snaps labels Locals) := .eq (atFree "total") (atEntry "total")

/-- The four claims together. -/
def claims : Claim Till Locals :=
  ⟨labels, .and feeFreed (.and feeRestored (.and totalAdded totalKept))⟩

/-- The formula the rules leave of `program`. -/
def obligation : Fml Till Params :=
  match program.obligation .tt claims with
  | .ok φ => φ
  | .error _ => .ff

/-- The obligation holds in every state. -/
theorem obligation_holds (σ : State Till Params) : holds σ obligation := by
  refine holds_anyState (Proves.sound (R := .all) ?_) σ
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- **Every run of the program that ends meets the four claims.** -/
theorem correct : Correct .tt program claims :=
  program.correct_of_obligation rfl obligation_holds

/-! ## Overflow -/

/-- `total + amount` does not overflow: `amount <= type(uint).max - total`. -/
def fits : Fml Till Params := cdlIn![uint amount]{
  amount <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - total }

/-- Where the sum fits the program ends, as the diamond reads it. -/
theorem ends_of_fits (σ : State Till Params) :
    holds σ (.imp fits (.modal .diamond program.erase .nil .tt)) := by
  refine holds_anyState (Proves.sound (R := .all) ?_) σ
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- Where the sum overflows no run ends. -/
theorem no_end_of_overflow (σ : State Till Params) :
    holds σ (.imp (.not fits) (.modal .box program.erase .nil .ff)) := by
  refine holds_anyState (Proves.sound (R := .all) ?_) σ
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-! ## The contract between the entry and the exit -/

/-- `fee == \old(fee) && total == \old(total) + amount`: no label is named. -/
def ensures : Fml Till (Olds ++ Params) := cdlIn![uint amount, old, oldNet]{
  find(storage, fee) = find(old, fee) ∧ find(storage, total) = find(old, total) + amount }

/-- What the claims say of the three states says `ensures` of the entry and the exit. -/
theorem ensures_of_claims (t : Config Till Locals) (h : claims.Holds t) :
    (TwoState.since (Γ := Params) ensures .entry).Holds (Labelled.dropC program.ext t) := by
  obtain ⟨τ, hτ, hc⟩ := h
  obtain ⟨σ, H⟩ := t
  cases hf : H (.named "free") with
  | none => simp only [claims, recall, hf, Option.bind_none, reduceCtorEq] at hτ
  | some f =>
    cases he : H .entry with
    | none => simp only [claims, recall, hf, he, Option.bind_none, Option.bind_some,
        Option.map_none, reduceCtorEq] at hτ
    | some e =>
      simp only [claims, recall, hf, he, Option.bind_some, Option.map_some,
        Option.some.injEq] at hτ
      subst hτ
      obtain ⟨-, hfee, hadd, hkept⟩ := hc
      have hr : recall H (σ.drop program.ext) [.entry] =
          some ((σ.drop program.ext).withEnv (TEnv.olds e.2 e.1 (σ.drop program.ext).env)) := by
        simp only [recall, he, Option.bind_some, Option.map_some]
      refine ⟨_, hr, hfee, hadd.trans ?_⟩
      change Tm.denote _ _ = Tm.denote _ _ at hkept
      simp only [Tm.denote, Tm.eval] at hkept ⊢
      rw [hkept]
      rfl

/-- **The contract speaks of the entry and the exit alone**, and has `fee` as it was. -/
theorem contract : FunContract (CallRet.none (Γ := [])) program.erase .tt ensures .box :=
  funContract_of_correct (req' := .tt) rfl correct (fun _ h => h) ensures_of_claims

/-- **`fee` is framed, though the program writes it twice** (`erase_program`): read off
`contract`, for every run that ends. -/
theorem frames_fee (σ : State Till Params) (τ : State Till Locals)
    (h : Prog.runSt σ program.erase = .ok τ) : (now "fee").denote τ = (now "fee").denote σ := by
  have hc := contract σ trivial
  unfold Prog.runSt at h
  change Modality.box.afterRunTR _ ((Prog.run σ program.erase).map _) at hc
  revert h hc
  cases Prog.run σ program.erase with
  | error e => exact fun h => (by cases h)
  | ok o => exact fun h hc => (by cases h; exact hc.1.1)

/-- **Where the sum fits, the contract holds at the diamond**; `ends_iff` says the body ends. -/
theorem contract_total :
    FunContract (CallRet.none (Γ := [])) program.erase fits ensures .diamond := by
  intro σ hσ
  have hc := contract σ trivial
  have hd := (holds_modal_iff σ _ .nil .tt).1 (ends_of_fits σ hσ)
  unfold Prog.runSt at hd
  change Modality.box.afterRunTR _ ((Prog.run σ program.erase).map _) at hc
  change Modality.diamond.afterRunTR _ ((Prog.run σ program.erase).map _)
  revert hd hc
  cases Prog.run σ program.erase with
  | error e => exact fun hd _ => ⟨hd.1, fun h => hd.2 (by cases h; rfl)⟩
  | ok o => exact fun _ hc => hc

/-- A run halts only by a revert. -/
theorem revert_only (σ : State Till Params) : (Prog.runSt σ program.erase).RevertOnly := by
  have hs : ∀ {Γ Γ' : Ctx} (s : Stmt Till Γ Γ') (P : Prog Till Γ' Locals),
      (∀ σ, (Stmt.run σ s).RevertOnly) → (∀ σ, (Prog.runSt σ P).RevertOnly) →
      ∀ σ, (Prog.runSt σ (.cons s P)).RevertOnly := fun s P hs hP σ => by
    rw [Prog.runSt_cons]
    exact ((hs σ).map' _).bind hP
  have ha : ∀ {Γ : Ctx} (l : Loc Till Γ (.prim .uint)) (r : Src Till Γ (.prim .uint))
      (σ : State Till Γ),
      (Stmt.run σ (.assign l r)).RevertOnly := fun l r σ =>
    (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
      (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _
  have hd : ∀ {Γ : Ctx} (x : Var) (v : Val Till Γ .uint) (σ : State Till Γ),
      (Stmt.run σ (.declLocal .uint x (some v))).RevertOnly := fun _ v σ =>
    (Val.evalT_revertOnly σ v).bind fun _ => TRes.RevertOnly.ok _
  exact hs _ _ (hd _ _) (hs _ _ (ha _ _) <| hs _ _ (ha _ _) <| hs _ _ (ha _ _) fun σ => by
    show (Prog.runSt σ .nil).RevertOnly
    rw [Prog.runSt_nil]
    exact TRes.RevertOnly.ok _) σ

/-- **The program ends exactly where `total + amount` does not overflow.** -/
theorem ends_iff (σ : State Till Params) :
    (∃ τ, Prog.runSt σ program.erase = .ok τ) ↔ holds σ fits := by
  constructor
  · rintro ⟨τ, h⟩
    refine Classical.byContradiction fun hn => ?_
    have hb := holds_code (no_end_of_overflow σ hn)
    rw [h] at hb
    exact hb.1 trivial
  · intro h
    have hd := (holds_modal_iff σ _ .nil .tt).1 (ends_of_fits σ h)
    have hr := revert_only σ
    revert hd hr
    cases Prog.runSt σ program.erase with
    | error e => exact fun hd hr => nomatch (hr e rfl).symm.trans hd.1
    | ok τ => exact fun _ _ => ⟨τ, rfl⟩

/-- Where the sum overflows the program reverts. -/
theorem overflow_reverts (σ : State Till Params) (h : ¬ holds σ fits) :
    Prog.runSt σ program.erase = .error .revert := by
  cases hr : Prog.runSt σ program.erase with
  | ok τ => exact absurd ((ends_iff σ).1 ⟨τ, hr⟩) h
  | error e => rw [revert_only σ e hr]

/-! ## Controls -/

/-- `fee == 5`, `total == 3`, `amount == 2`. -/
noncomputable def start : State Till Params :=
  match Prog.runSt (State.init Till) (sol{ fee = 5; total = 3; uint amount = 2; }) with
  | .ok σ => σ
  | .error _ => (State.init Till).push (t := .val .uint) (PrimTy.dflt .uint)

/-- What `a` reads where the run of `P` from `start` ends. -/
noncomputable def reads (P : Labelled Till Params Locals)
    (a : Tm Till (Snaps labels Locals) (.val .uint)) :
    Option Int :=
  match P.run (start, History.entry start) with
  | .ok t => (recall t.2 t.1 labels).bind fun τ => (a.denote τ).map (·.val)
  | .error _ => none

/-- A correct program reads equal values at `start` where it claims an equation. -/
theorem reads_eq {P : Labelled Till Params Locals}
    {a b : Tm Till (Snaps labels Locals) (.val .uint)}
    (h : Correct .tt P ⟨labels, .eq a b⟩) : reads P a = reads P b := by
  have hp := (h start trivial).2
  unfold reads
  revert hp
  cases P.run (start, History.entry start) with
  | error => exact fun _ => rfl
  | ok t =>
    rintro ⟨⟨τ, hτ, hab⟩, -⟩
    show Option.bind (recall t.2 t.1 labels) _ = Option.bind (recall t.2 t.1 labels) _
    rw [show recall t.2 t.1 labels = some τ from hτ]
    exact congrArg (Option.map (·.val)) hab

/-- The program at `start`: the fee is 5, 0 at the label, and 5 again; the total goes
from 3 to 5. -/
theorem program_reads :
    reads program (atEntry "fee") = some 5 ∧ reads program (atFree "fee") = some 0 ∧
    reads program (now "fee") = some 5 ∧ reads program (atEntry "total") = some 3 ∧
    reads program (atFree "total") = some 3 ∧ reads program (now "total") = some 5 := by
  decide +kernel

/-- `uint saved = fee; fee = 0; label free; total = total + amount;`: no write back. -/
def forgetful : Labelled Till Params Locals :=
  .code save <| .code clear <| .label "free" <| .code add .nil

/-- From `fee == 5` the fee at the exit is 0. -/
theorem forgetful_reads :
    reads forgetful (now "fee") = some 0 ∧ reads forgetful (atEntry "fee") = some 5 := by
  decide +kernel

/-- **Without the write back `fee == \old(fee)` fails**, at `start`. -/
theorem forgetful_wrong : ¬ Correct .tt forgetful ⟨labels, feeRestored⟩ := fun h => by
  have := reads_eq h
  rw [forgetful_reads.1, forgetful_reads.2] at this
  cases this

/-- The formula the rules leave of `forgetful` and the other three claims. -/
def forgetfulObligation : Fml Till Params :=
  match forgetful.obligation .tt ⟨labels, .and feeFreed (.and totalAdded totalKept)⟩ with
  | .ok φ => φ
  | .error _ => .ff

/-- The other three claims hold without the write back. -/
theorem forgetful_rest :
    Correct .tt forgetful ⟨labels, .and feeFreed (.and totalAdded totalKept)⟩ := by
  refine forgetful.correct_of_obligation (φ := forgetfulObligation) rfl
    (holds_anyState (Proves.sound (R := .all) ?_))
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- `uint saved = fee; label free; fee = 0; total = total + amount; fee = saved;`: the
label stands before the fee is 0. -/
def early : Labelled Till Params Locals :=
  .code save <| .label "free" <| .code clear <| .code add <| .code restore .nil

/-- From `fee == 5` the fee at the label is 5. -/
theorem early_reads : reads early (atFree "fee") = some 5 ∧
    reads early (.app0 (.lit (PrimTy.dflt .uint))) = some 0 := by
  decide +kernel

/-- **With the label too early `\old@free(fee) == 0` fails**, at `start`. -/
theorem early_wrong : ¬ Correct .tt early ⟨labels, feeFreed⟩ := fun h => by
  have := reads_eq h
  rw [early_reads.1, early_reads.2] at this
  cases this

/-- The formula the rules leave of `early` and the other three claims. -/
def earlyObligation : Fml Till Params :=
  match early.obligation .tt ⟨labels, .and feeRestored (.and totalAdded totalKept)⟩ with
  | .ok φ => φ
  | .error _ => .ff

/-- The other three claims hold with the label too early. -/
theorem early_rest :
    Correct .tt early ⟨labels, .and feeRestored (.and totalAdded totalKept)⟩ := by
  refine early.correct_of_obligation (φ := earlyObligation) rfl
    (holds_anyState (Proves.sound (R := .all) ?_))
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- `early` is the Solidity of `program`: only the label moved. -/
theorem early_erase : early.erase = program.erase := rfl

/-! ## Axioms -/

/--
info: 'Solidity.Examples.LabelledOld.Restore.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms correct

/--
info: 'Solidity.Examples.LabelledOld.Restore.contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contract

/--
info: 'Solidity.Examples.LabelledOld.Restore.frames_fee' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frames_fee

/--
info: 'Solidity.Examples.LabelledOld.Restore.contract_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contract_total

/--
info: 'Solidity.Examples.LabelledOld.Restore.ends_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ends_iff

/--
info: 'Solidity.Examples.LabelledOld.Restore.overflow_reverts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overflow_reverts

/--
info: 'Solidity.Examples.LabelledOld.Restore.program_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms program_reads

/--
info: 'Solidity.Examples.LabelledOld.Restore.forgetful_wrong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms forgetful_wrong

/--
info: 'Solidity.Examples.LabelledOld.Restore.forgetful_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms forgetful_rest

/--
info: 'Solidity.Examples.LabelledOld.Restore.early_wrong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms early_wrong

/--
info: 'Solidity.Examples.LabelledOld.Restore.early_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms early_rest

end Solidity.Examples.LabelledOld.Restore
