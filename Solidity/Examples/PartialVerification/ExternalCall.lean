import Solidity.Frontend.SolcJson.HavocSound
import Solidity.Syntax.Contract

/-!
# What survives a call to an undeclared contract

```solidity
interface IQuote { function quote() external returns (uint); }

contract Vault {
    uint paid;
    function pay(uint amount) public {
        uint saved = amount; uint got;
        got = IQuote(msg.sender).quote();   // the hole
        paid = saved;
    }
}
```

The contract behind `IQuote` is not declared, so its call is a hole
(`HProg.hole`) with an external call's footprint (`Footprint.call`): it may
halt, or leave any storage, any balances and any `got`; the other locals and
the transaction stay. Three bodies, over every outcome of the abstraction:

* `saveFirst`, above: if it returns, `paid` is the argument (`saveFirst_pays`).
* `storeFirst` stores before the hole: for any chosen value, some returning
  outcome leaves it in `paid` (`storeFirst_overwritten`), so the claim fails
  (`storeFirst_not_pays`).
* `checkAgain` stores before the hole and requires `paid == saved` after it:
  the claim holds again (`checkAgain_pays`).

The two proved claims transfer to every conforming reading of the hole by
`Solidity.Goals.partialVerificationSound` (`saveFirst_reading`,
`saveFirst_fill`, `checkAgain_reading`, `checkAgain_fill`).

A failed claim about the abstraction does not refute the contract: the outcome
that breaks it is one the footprint allows, not one the callee is known to
produce. With a callee that does nothing, `storeFirst` keeps the claim
(`storeFirst_noop`). The bodies are written by hand: no import mode prints them.
-/

namespace Solidity.Examples.PartialVerification.ExternalCall

open Solidity Solidity.Frontend.Havoc

/-- `contract Vault { uint paid; }` -/
def Vault : Contract := contract!{ uint paid; }

/-- The parameter `amount`. -/
abbrev Params : Ctx := [.val .uint]

/-- The locals after the declarations, last first: `got`, `saved`, `amount`. -/
abbrev Locals : Ctx := [.val .uint, .val .uint, .val .uint]

/-- `saved` -/
abbrev saved : Idx Locals (.val .uint) := .there .here

/-- The location of `paid`. -/
abbrev paidAt : SRef Vault (.prim .uint) := .ofRoot "paid" rfl

/-- The storage whose `paid` is `w`. -/
def paidStore (w : PrimTy.uint.Denote) : Storage Vault := .cons (.prim w) .nil

/-! ## The bodies -/

/-- `uint saved = amount; uint got;` -/
def declare : Prog Vault Params Locals :=
  .cons (.declLocal .uint (.user "saved") (some (.simple (.local .here))))
    (.cons (.declLocal .uint (.user "got") none) .nil)

/-- `paid = saved;` -/
def store : Prog Vault Locals Locals :=
  .cons (.assign (.root "paid" rfl) (.val (.simple (.local saved)))) .nil

/-- `require(paid == saved);` -/
def check : Prog Vault Locals Locals :=
  .cons (.require (.binop .eqB rfl rfl (.read (.root "paid" rfl)) (.simple (.local saved)))) .nil

/-- What `got = IQuote(msg.sender).quote();` may write: storage, balances and
`got`. A `uint` result allocates no memory. -/
abbrev quoteFootprint : Footprint Locals := .call false [⟨.val .uint, .here⟩]

/-- `got = IQuote(msg.sender).quote();`, abstracted. -/
def quote : HProg Vault Locals Locals := .hole .external quoteFootprint

/-- `uint saved = amount; uint got; got = IQuote(msg.sender).quote(); paid = saved;` -/
def saveFirst : HProg Vault Params Locals := .seq (.prog declare) (.seq quote (.prog store))

/-- `uint saved = amount; uint got; paid = saved; got = IQuote(msg.sender).quote();` -/
def storeFirst : HProg Vault Params Locals := .seq (.prog declare) (.seq (.prog store) quote)

/-- `uint saved = amount; uint got; paid = saved; got = IQuote(msg.sender).quote();
require(paid == saved);` -/
def checkAgain : HProg Vault Params Locals :=
  .seq (.prog declare) (.seq (.prog store) (.seq quote (.prog check)))

/-- The claim, of each outcome: if the body returns, `paid` is the argument
and the transaction fields are unchanged. -/
def Pays (σ : State Vault Params) : TRes (Out Vault σ.H Locals) → Prop
  | .error _ => True
  | .ok o => o.st.storage.find paidAt = some (.prim (TEnv.get .here σ.env)) ∧ o.st.tx = σ.tx

/-! ## The runs of the supported pieces -/

/-- The state after `uint saved = amount; uint got;`. -/
abbrev declared (σ : State Vault Params) : State Vault Locals :=
  (σ.push (t := .val .uint) (TEnv.get .here σ.env)).push (t := .val .uint) (PrimTy.dflt .uint)

/-- `uint saved = amount; uint got;` returns with both locals pushed. -/
theorem declare_run (σ : State Vault Params) :
    declare.runR σ = .ok ⟨declared σ, List.prefix_refl _⟩ := rfl

/-- `paid = saved;` returns with `paid` equal to `saved`. -/
theorem store_run (σ : State Vault Locals) :
    store.runR σ = .ok ⟨σ.withStorage (paidStore (TEnv.get saved σ.env)), List.prefix_refl _⟩ := by
  obtain ⟨st, H, hp, e, nt, sb, tx⟩ := σ
  cases st with
  | cons v rest => cases rest; rfl

/-- `require(paid == saved);` reverts unless `paid` is `saved`. -/
theorem check_run (σ : State Vault Locals) (w : PrimTy.uint.Denote) :
    check.runR (σ.withStorage (paidStore w)) =
      if w = TEnv.get saved σ.env then .ok ⟨σ.withStorage (paidStore w), List.prefix_refl _⟩
      else .error .revert := by
  have hr : check.runR (σ.withStorage (paidStore w)) =
      TRun.seq (fun τ => if boolT (decide (w.val = (TEnv.get saved σ.env).val)) then
        .ok ⟨τ, List.prefix_refl _⟩ else .error .revert) TRun.nil
        (σ.withStorage (paidStore w)) := rfl
  rw [hr]
  by_cases hw : w = TEnv.get saved σ.env
  · simp [TRun.seq, TRun.nil, hw, Except.map]
  · simp [TRun.seq, hw, mt Subtype.ext hw]

/-- It returns only in the state it read, with `paid` equal to `saved`. -/
theorem check_ok {σ : State Vault Locals} {o : Out Vault σ.H Locals} (h : check.runR σ = .ok o) :
    o.st = σ ∧ σ.storage.find paidAt = some (.prim (TEnv.get saved σ.env)) := by
  obtain ⟨st, H, hp, e, nt, sb, tx⟩ := σ
  cases st with
  | cons v rest =>
    cases rest; cases v with
    | prim x =>
      have h := (check_run ⟨paidStore x, H, hp, e, nt, sb, tx⟩ x).symm.trans h
      split at h
      · next hx => cases h; exact ⟨rfl, congrArg (some <| SVal.prim ·) hx⟩
      · cases h

/-- After the call `saved` and the transaction are what they were. -/
theorem quote_keeps {σ : State Vault Locals} {o : Out Vault σ.H Locals}
    (h : quoteFootprint.Leaves σ o) :
    TEnv.get saved o.st.env = TEnv.get saved σ.env ∧ o.st.tx = σ.tx :=
  ⟨h.2.2.2.2 _ saved (by simp [Footprint.call]), h.1⟩

/-- What a sequence's outcomes satisfy: every halt, and what follows the
first part from each state it returns in. -/
theorem seq_post {I : Interp Vault} {Γ Γ₁ Γ₂ : Ctx} {p : HProg Vault Γ Γ₁} {q : HProg Vault Γ₁ Γ₂}
    {σ : State Vault Γ} {Q : TRes (Out Vault σ.H Γ₂) → Prop} (he : ∀ e, Q (.error e))
    (hok : ∀ o, p.Runs I σ (.ok o) → ∀ r, q.Runs I o.st r →
      Q (r.map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩))
    {r : TRes (Out Vault σ.H Γ₂)} (h : (HProg.seq p q).Runs I σ r) : Q r := by
  cases h with
  | seqOk h₁ h₂ => exact hok _ h₁ _ h₂
  | seqErr => exact he _

/-- The outcome of a supported piece, given its run. -/
theorem prog_ok {I : Interp Vault} {Γ Γ₁ : Ctx} {P : Prog Vault Γ Γ₁} {σ : State Vault Γ}
    {o o' : Out Vault σ.H Γ₁} (hP : P.runR σ = .ok o') (h : (HProg.prog P).Runs I σ (.ok o)) :
    o = o' := by
  injection ((runs_prog_iff I P σ _).1 h).trans hP

/-! ## The claim over every outcome of the abstraction -/

/-- `saveFirst` pays: whatever the call does, `paid` is written after it from
a local the call cannot reach. -/
theorem saveFirst_pays (σ : State Vault Params) (r : TRes (Out Vault σ.H Locals))
    (h : saveFirst.Runs havoc σ r) : Pays σ r := by
  refine seq_post (fun _ => trivial) (fun o h₁ r h => ?_) h
  cases prog_ok (declare_run σ) h₁
  refine seq_post (Q := fun r => Pays σ (r.map _)) (fun _ => trivial) (fun o h₂ r h => ?_) h
  cases h₂ with
  | hole hq =>
    have hk := quote_keeps hq
    cases ((runs_prog_iff _ _ _ _).1 h).trans (store_run _)
    exact ⟨congrArg (some <| SVal.prim ·) hk.1, hk.2⟩

/-- `checkAgain` pays: a call that changed `paid` does not get past the check. -/
theorem checkAgain_pays (σ : State Vault Params) (r : TRes (Out Vault σ.H Locals))
    (h : checkAgain.Runs havoc σ r) : Pays σ r := by
  refine seq_post (fun _ => trivial) (fun o h₁ r h => ?_) h
  cases prog_ok (declare_run σ) h₁
  refine seq_post (Q := fun r => Pays σ (r.map _)) (fun _ => trivial) (fun o h₂ r h => ?_) h
  cases prog_ok (store_run _) h₂
  refine seq_post (Q := fun r => Pays σ ((r.map _).map _)) (fun _ => trivial)
    (fun o h₃ r h => ?_) h
  cases h₃ with
  | hole hq =>
    have hk := quote_keeps hq
    cases r with
    | error => trivial
    | ok o' =>
      obtain ⟨hst, hp⟩ := check_ok ((runs_prog_iff _ _ _ _).1 h).symm
      change o'.st.storage.find paidAt = _ ∧ o'.st.tx = _
      rw [hst]
      exact ⟨hp.trans (congrArg (some <| SVal.prim ·) hk.1), hk.2⟩

/-! ## The callback clause: a resumption that changes storage -/

/-- Every resumption of a callback, any storage, ledger and own balance, is an
outcome of the hole: the goal's callback clause. -/
theorem quote_resumes (σ : State Vault Locals) (st : Storage Vault) (nt : Ledger)
    (sb : PrimTy.uint.Denote) :
    quote.Runs havoc σ (.ok ⟨σ.havoc st nt sb, List.prefix_refl _⟩) :=
  .hole (partialVerificationSound_proof.2.2.2.1 Vault Locals false _ σ st nt sb)

/-- One of them changes storage: a call entered with `paid == v` may resume
with `paid == w`, for any other `w`. -/
theorem quote_changes_storage (σ : State Vault Locals) {v w : PrimTy.uint.Denote}
    (hv : σ.storage.find paidAt = some (.prim v)) (hw : w ≠ v) :
    ∃ o : Out Vault σ.H Locals, quote.Runs havoc σ (.ok o) ∧
      o.st.storage.find paidAt = some (.prim w) ∧ o.st.storage ≠ σ.storage :=
  ⟨_, quote_resumes σ (paidStore w) σ.net σ.selfBalance, rfl, fun h => hw (by
    have hf : some (SVal.prim w) = some (SVal.prim v) := (congrArg (·.find paidAt) h).trans hv
    injection hf with hf; injection hf)⟩

/-! ## The claim fails for `storeFirst` -/

/-- The outcome of `storeFirst` whose call resumes with `paid == w`. -/
def overwritten (σ : State Vault Params) (w : PrimTy.uint.Denote) : Out Vault σ.H Locals :=
  ⟨(declared σ).withStorage (paidStore w), List.prefix_refl _⟩

/-- `storeFirst` may return with any value in `paid`. -/
theorem storeFirst_overwritten (σ : State Vault Params) (w : PrimTy.uint.Denote) :
    storeFirst.Runs havoc σ (.ok (overwritten σ w)) ∧
      (overwritten σ w).st.storage.find paidAt = some (.prim w) := by
  have h₂ := (runs_prog_iff havoc store (declared σ) _).2 (store_run _).symm
  exact ⟨.seqOk (.prog declare σ) (.seqOk h₂ (quote_resumes _ (paidStore w) _ _)), rfl⟩

/-- The claim about `storeFirst` is false of the abstraction, from every state:
the outcome `overwritten σ w` breaks it for each `w` but the argument. Its
transaction is unchanged, so what fails is `paid`. -/
theorem storeFirst_not_pays (σ : State Vault Params) {w : PrimTy.uint.Denote}
    (hw : w ≠ TEnv.get .here σ.env) :
    storeFirst.Runs havoc σ (.ok (overwritten σ w)) ∧ (overwritten σ w).st.tx = σ.tx ∧
      ¬ Pays σ (.ok (overwritten σ w)) :=
  ⟨(storeFirst_overwritten σ w).1, rfl, fun h => hw (by
    have hf : some (SVal.prim w) = some (SVal.prim _) := h.1
    injection hf with hf; injection hf)⟩

/-- `pay(1)` on a new contract. -/
def payOne : State Vault Params :=
  (State.init Vault).push (t := .val .uint) (PrimTy.ofLit .uint 1 rfl)

/-- `pay(1)` of `storeFirst` may leave `paid == 0`, so not every outcome of
the abstraction pays. -/
theorem storeFirst_refuted : ¬ ∀ r, storeFirst.Runs havoc payOne r → Pays payOne r := fun h =>
  have hn := storeFirst_not_pays payOne (w := PrimTy.ofLit .uint 0 rfl) (by decide)
  hn.2.2 (h _ hn.1)

/-! ## Transfer to every conforming reading -/

/-- A body that pays over every outcome of the abstraction pays under every
conforming reading of its holes: the goal's first clause. -/
theorem pays_reading {p : HProg Vault Params Locals} (hp : ∀ σ r, p.Runs havoc σ r → Pays σ r)
    {I : Interp Vault} (hI : I.Conforms) : ∀ σ r, p.Runs I σ r → Pays σ r :=
  fun σ r h => hp σ r (partialVerificationSound_proof.1 _ I hI _ _ _ σ r h)

/-- So does its typed run, the holes filled by any conforming steps: the
goal's second clause. -/
theorem pays_fill {p : HProg Vault Params Locals} (hp : ∀ σ r, p.Runs havoc σ r → Pays σ r)
    {f : Filler Vault} (hf : f.Conforms) : ∀ σ, Pays σ (p.fill f σ) :=
  fun σ => partialVerificationSound_proof.2.1 _ f hf _ _ _ σ (Pays σ) (hp σ)

/-- `saveFirst` pays whatever the call really does within its footprint. -/
theorem saveFirst_reading {I : Interp Vault} (hI : I.Conforms) :
    ∀ σ r, saveFirst.Runs I σ r → Pays σ r := pays_reading saveFirst_pays hI

/-- The typed run of `saveFirst`, the call filled by any conforming step, pays. -/
theorem saveFirst_fill {f : Filler Vault} (hf : f.Conforms) :
    ∀ σ, Pays σ (saveFirst.fill f σ) := pays_fill saveFirst_pays hf

/-- `checkAgain` pays whatever the call really does within its footprint. -/
theorem checkAgain_reading {I : Interp Vault} (hI : I.Conforms) :
    ∀ σ r, checkAgain.Runs I σ r → Pays σ r := pays_reading checkAgain_pays hI

/-- The typed run of `checkAgain`, the call filled by any conforming step, pays. -/
theorem checkAgain_fill {f : Filler Vault} (hf : f.Conforms) :
    ∀ σ, Pays σ (checkAgain.fill f σ) := pays_fill checkAgain_pays hf

/-! ## The claims are not vacuous, and the failed one refutes no contract -/

/-- A callee that does nothing. -/
def noop : Filler Vault := fun _ _ σ => .ok ⟨σ, List.prefix_refl _⟩

/-- Doing nothing stays within every footprint. -/
theorem noop_conforms : noop.Conforms := fun _ fp σ => fp.leaves_self σ

/-- With a callee that does nothing the three bodies return the state whose
`paid` is the argument: so the claims about `saveFirst` and `checkAgain` are
not vacuous, and `storeFirst`, whose claim fails for the abstraction, pays. -/
theorem storeFirst_noop (σ : State Vault Params) :
    saveFirst.fill noop σ = .ok (overwritten σ (TEnv.get .here σ.env)) ∧
    checkAgain.fill noop σ = .ok (overwritten σ (TEnv.get .here σ.env)) ∧
    storeFirst.fill noop σ = .ok (overwritten σ (TEnv.get .here σ.env)) ∧
    Pays σ (storeFirst.fill noop σ) := by
  have hs := store_run (declared σ)
  have hc := (check_run (declared σ) (TEnv.get .here σ.env)).trans (if_pos rfl)
  have h : storeFirst.fill noop σ = .ok (overwritten σ (TEnv.get .here σ.env)) := by
    simp only [storeFirst, quote, HProg.fill, TRun.seq, declare_run, hs]; rfl
  refine ⟨?_, ?_, h, h ▸ ⟨rfl, rfl⟩⟩
  · simp only [saveFirst, quote, noop, HProg.fill, TRun.seq, declare_run, hs]; rfl
  · simp only [checkAgain, quote, noop, HProg.fill, TRun.seq, declare_run, hs]
    erw [hc]; rfl

/-! ## Axioms -/

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.saveFirst_pays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms saveFirst_pays

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.checkAgain_pays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkAgain_pays

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.storeFirst_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms storeFirst_refuted

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.quote_changes_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quote_changes_storage

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.saveFirst_reading' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms saveFirst_reading

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.saveFirst_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms saveFirst_fill

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.checkAgain_reading' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkAgain_reading

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.checkAgain_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkAgain_fill

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.storeFirst_noop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms storeFirst_noop

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.storeFirst_overwritten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms storeFirst_overwritten

/--
info: 'Solidity.Examples.PartialVerification.ExternalCall.storeFirst_not_pays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms storeFirst_not_pays

end Solidity.Examples.PartialVerification.ExternalCall
