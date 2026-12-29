import Solidity.Examples.SumInvariants.Vault
import Solidity.Semantics.ContractWorld

/-!
# FixedRateVault: the shares are covered by the vault's Ether

`Vault.lean` proves the storage invariant `solvent` (`sum(shares) == totalSupply` and
`totalAssets == totalSupply`) and, call by call, facts about `covered` (`totalAssets` is at most
`address(this).balance`). Here the two are one invariant of the whole state, `Backed`, kept by
`deposit` and `withdraw`, also when the payee of `withdraw` may call back. Under it, in the reading
without callbacks, a withdrawal within the caller's shares succeeds if the payee accepts the
payment (`holder_paid`).

* **Why an inequality.** Ether can arrive without a deposit (a forced transfer, for example), and
  then no counter moves. So `covered` cannot be an equation.
* **When `msg.value` is credited.** On entry, before the body: `ContractWorld.World.enter` builds
  the frame with the balance already raised (`enter_credit`), and the body never credits it
  (`Vault.deposit_ran`). `deposit_backed` has the credit as a hypothesis on the entered state;
  `deposit_enter` gets it from `World.enter`.
* **A caller equal to the vault.** `World.enter` moves no Ether on a self-call, but `msg.value` is
  still what the caller passed, so `deposit` would count assets that did not arrive
  (`self_deposit_uncovered`). Hence the premise `Credited` of `deposit_enter`: the caller is not the
  vault, or the value is zero. No function of this contract makes such a call. `withdraw_enter` has
  no such premise: `withdraw` books no `msg.value`, so a missing credit does no harm. Nor does a
  withdrawal by the vault itself: a payment to itself (`State.pay`) leaves the balance.
* **Callbacks.** `Prog.run` lets no callee run during `transfer`. In the reading `ExecP J`
  (`Semantics/Callback.lean`) the payee may change storage and balance; what it keeps is the
  hypothesis `callee : CalleeKeepsBacked J` of `withdraw_callback`. It is assumed, not derived from
  the vault's entry points, and `callback_needs_premise` shows a callee without it.
-/
namespace Solidity.Examples.SumInvariants.FixedRateVault
open MappingSum Vault PaymentConditions
open Accounting (checked)
open Benchmark.Defi.FixedRateVault (FixedRateVault)
attribute [local irreducible] bsum

/-- The invariant of the whole state: the storage invariant, and the assets on the books are at
most the vault's own balance. -/
def Backed {Γ : Ctx} (σ : State FixedRateVault Γ) : Prop := solvent σ.storage ∧ covered σ

/-- The new vault, whatever its balance. -/
theorem initial_backed {Γ : Ctx} {σ : State FixedRateVault Γ}
    (h : σ.storage = Storage.init FixedRateVault) : Backed σ := by
  unfold Backed covered; rw [h, initial_read _ rfl]; exact ⟨initial, PrimTy.uint_nonneg _⟩

/-- `deposit` with the entry's credit explicit: `before` covered the assets on the books, and the
entry raised it by `msg.value`. -/
theorem deposit_backed {σ : State FixedRateVault [.old]} {o} {before : Word}
    (hi : solvent σ.storage) (hc : readWord σ.storage assets ≤ before.val)
    (credit : σ.selfBalance.val = before.val + σ.tx.msgValue.val)
    (hr : Prog.run σ sumCall[FixedRateVault]{ deposit } = .ok o) : Backed o.st :=
  ⟨deposit_keeps σ o hi hr, (deposit_covered hr).2 (by omega)⟩

/-- Every successful `withdraw`, for any caller. -/
theorem withdraw_backed {σ : Entry} {o} (h : Backed σ)
    (hr : Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) : Backed o.st :=
  ⟨withdraw_keeps σ o h.1 hr, withdraw_covered hr h.2⟩

section Entry
open ContractWorld
variable {K : Type} {contracts : K → Contract}

/-- The premise under which an entry raises the balance by `msg.value`: the caller is not the
contract itself, or it sends nothing. -/
def Credited (ctx : Context) (self : Address) : Prop := ctx.sender ≠ self ∨ ctx.value.val = 0

/-- The credit on entry: `msg.value`, or nothing on a self-call. -/
theorem enter_credit {w : ContractWorld.World contracts} {k : K} {self : Address} {ctx : Context}
    {st : Storage (contracts k)} {payable : Bool} {σ : State (contracts k) []}
    (h : w.enter self ctx st payable = .ok σ) :
    σ.storage = st ∧ σ.tx = ctx.tx w self ∧
      σ.selfBalance.val = (w.funds self).val + if ctx.sender = self then 0 else ctx.value.val := by
  unfold ContractWorld.World.enter at h
  split at h; · cases h
  split at h; · cases h
  obtain ⟨b, hb, h⟩ := tbind_ok_inv h; cases h
  exact ⟨rfl, rfl, checked (TRes.ofOpt_ok hb)⟩

variable {w : ContractWorld.World fun _ : Unit => FixedRateVault} {self : Address} {ctx : Context}
  {st : Storage FixedRateVault} {σ : State FixedRateVault []} {payable : Bool}

/-- A `deposit` entered from a world in which the vault's funds cover its assets. `Credited` is
used for the credit alone, and it is needed: `self_deposit_uncovered`. -/
theorem deposit_enter (credited : Credited ctx self) (hi : solvent st)
    (hc : readWord st assets ≤ (w.funds self).val)
    (he : w.enter (k := ()) self ctx st payable = .ok σ) (env : TEnv FixedRateVault σ.H [.old]) {o}
    (hr : Prog.run (σ.withEnv env) sumCall[FixedRateVault]{ deposit } = .ok o) : Backed o.st := by
  obtain ⟨rfl, ht, hb⟩ := enter_credit he
  refine deposit_backed (before := w.funds self) hi hc ?_ hr
  change σ.selfBalance.val = _ + σ.tx.msgValue.val
  rw [hb, ht]; change _ = _ + ctx.value.val
  rcases credited with h | h
  · rw [if_neg h]
  · rw [h]; split <;> rfl

/-- A `withdraw` entered from such a world, for any caller. -/
theorem withdraw_enter (hi : solvent st) (hc : readWord st assets ≤ (w.funds self).val)
    (he : w.enter (k := ()) self ctx st payable = .ok σ)
    (env : TEnv FixedRateVault σ.H [.old, .val .uint]) {o}
    (hr : Prog.run (σ.withEnv env) sumCall[FixedRateVault]{ withdraw } = .ok o) : Backed o.st := by
  obtain ⟨rfl, _, hb⟩ := enter_credit he; have := PrimTy.uint_nonneg ctx.value
  refine withdraw_backed ⟨hi, ?_⟩ hr
  change readWord σ.storage assets ≤ σ.selfBalance.val; rw [hb]; split <;> omega
end Entry

/-- **A holder can be paid.** An amount within the caller's shares is within both counters
and the balance, and `withdraw` succeeds if the payee takes the payment. Each counter subtraction in
the storage where it runs is `Vault.later_subtractions`. -/
theorem holder_paid {σ : Entry} (h : Backed σ)
    (ha : (amount σ).val ≤ readWord σ.storage (shares.cell σ.tx.msgSender)) :
    (amount σ).val ≤ readWord σ.storage assets ∧ (amount σ).val ≤ readWord σ.storage supply ∧
      (amount σ).val ≤ σ.selfBalance.val ∧
      (RecipientAccepts σ σ.tx.msgSender (amount σ) →
        ∃ o, Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) := by
  have h₁ := shares_le h.1 σ.tx.msgSender; have h₂ := h.1.2; have h₃ := h.2; unfold covered at h₃
  have hb : (amount σ).val ≤ σ.selfBalance.val := by omega
  exact ⟨by omega, by omega, hb, fun ok => (withdraw_succeeds h.1).2 ⟨ha, (canPay_iff ..).2 ⟨hb, ok⟩⟩⟩

/-! ## Callbacks during the payment -/

/-- **The premise on the callback**: `J` is exactly `Backed`. `→` is what the payee guarantees of
storage and balance when it returns control; `←` makes `Backed` owed where control leaves. -/
def CalleeKeepsBacked (J : StateInv FixedRateVault) : Prop := ∀ g, J.holds g ↔ Backed g

/-- Every callback run of `withdraw` that commits ends `Backed`, and none hands over control
otherwise. `callee` is used at the `transfer` only: `←` for the state in which control leaves, with
the shares burned and the payment booked, and `→` for the state in which it returns. -/
theorem withdraw_callback {J : StateInv FixedRateVault} (callee : CalleeKeepsBacked J) {σ : Entry}
    (h : Backed σ) : AfterC J σ sumCall[FixedRateVault]{ withdraw } Backed := by
  refine withdraw_runs (K := Backed) fun s hb hp =>
    ⟨(callee _).2 ⟨hb.keeps h.1, ?_⟩, fun _ _ _ hj => (callee _).1 hj⟩
  have hf := ((canPay_iff ..).1 hp).1; have hc := h.2; have ha := hb.assets
  have hu := word_bounds σ.selfBalance; have := PrimTy.uint_nonneg (amount σ)
  unfold Semantics.uintBound at hu; unfold covered at hc
  change readWord s assets ≤ (if σ.tx.msgSender.val = σ.tx.selfAddress.val then σ.selfBalance
    else uintOfNat (σ.selfBalance.val - (amount σ).val).toNat).val
  split
  · omega
  · rw [uintOfNat_val (by omega)]; omega

/-- `deposit` hands control to nobody, so `Prog.run` is its only callback run (`ExecP.eq_run`). -/
example : Prog.callsBack true sumCall[FixedRateVault]{ deposit } = false := rfl

/-! ## Controls -/

/-- The storage invariant is needed in `holder_paid`: the state of `Vault.withdraw_needs_solvent` is
`covered`, the caller has the shares, the balance covers the payment and the payee takes it, but
`withdraw` reverts. -/
theorem holder_unpaid : ∃ σ : Entry, ¬ solvent σ.storage ∧ covered σ ∧
    (amount σ).val ≤ readWord σ.storage (shares.cell σ.tx.msgSender) ∧
    (amount σ).val ≤ σ.selfBalance.val ∧ RecipientAccepts σ σ.tx.msgSender (amount σ) ∧
    Prog.run σ sumCall[FixedRateVault]{ withdraw } = .error .revert := by
  obtain ⟨hs, hp, _, hr⟩ := withdraw_needs_solvent.2.2 ⟨0, rfl⟩ (.head _)
  obtain ⟨hf, ok⟩ := (canPay_iff ..).1 hp
  exact ⟨leaving (short ⟨0, rfl⟩), fun h => withdraw_needs_solvent.1.1 h.1,
    by unfold covered; decide +kernel, hs, hf, ok, hr⟩

private def one : Word := ⟨1, by decide⟩
private def two : Word := ⟨2, by decide⟩
private def vault : ContractWorld.Address := ⟨two, by decide +kernel⟩
/-- Account 1 deposits 1 into the new vault; the entry has credited it. -/
private def first : State FixedRateVault [.old] :=
  { State.init FixedRateVault with
    selfBalance := one, env := (Storage.init _, ()), tx := { msgSender := one, msgValue := one } }
/-- The storage that deposit leaves. -/
private def deposited : Storage FixedRateVault :=
  match Prog.run first sumCall[FixedRateVault]{ deposit } with
  | .ok o => o.st.storage
  | .error _ => Storage.init _
/-- The vault, holding 1, calls its own `deposit` with value 1: the entry leaves the balance. -/
private def again : State FixedRateVault [.old] :=
  { State.init FixedRateVault with
    storage := deposited, selfBalance := one, env := (deposited, ())
    tx := { msgSender := two, selfAddress := two, msgValue := one } }

/-- `Credited` is needed in `deposit_enter`. After an ordinary deposit of 1 the vault holds 1 and is
backed; a self-call of `deposit` with value 1 succeeds, moves no Ether, and puts 2 on the books. -/
theorem self_deposit_uncovered : ∃ (w : ContractWorld.World fun _ : Unit => FixedRateVault)
    (self : ContractWorld.Address) (ctx : ContractWorld.Context) (st : Storage FixedRateVault)
    (σ : State FixedRateVault []) (env : TEnv FixedRateVault σ.H [.old]) (o : _),
    ctx.sender = self ∧ solvent st ∧ readWord st assets ≤ (w.funds self).val ∧
      w.enter (k := ()) self ctx st true = .ok σ ∧
      Prog.run (σ.withEnv env) sumCall[FixedRateVault]{ deposit } = .ok o ∧ ¬ covered o.st := by
  have ok₁ : (Prog.run first sumCall[FixedRateVault]{ deposit }).isOk = true := by decide +kernel
  have ok₂ : (Prog.run again sumCall[FixedRateVault]{ deposit }).isOk = true := by decide +kernel
  have hd : solvent deposited ∧ readWord deposited assets = 1 := by
    unfold deposited
    cases h : Prog.run first sumCall[FixedRateVault]{ deposit } with
    | error => rw [h] at ok₁; cases ok₁
    | ok a => exact ⟨deposit_keeps _ _ initial h, by
      rw [(deposit_ran h).1.assets]; exact congrArg (· + 1) (initial_read assets rfl)⟩
  cases h : Prog.run again sumCall[FixedRateVault]{ deposit } with
  | error => rw [h] at ok₂; cases ok₂
  | ok o =>
    refine ⟨.empty _ fun _ => one, vault, { sender := vault, mode := .ordinary one }, deposited,
      again.withEnv (), again.env, o, rfl, hd.1, ?_, rfl, h, ?_⟩
    · rw [hd.2]; decide
    · rw [deposit_covered h]; change ¬ readWord deposited assets + 1 ≤ 1; rw [hd.2]; decide

/-- `callee` is needed in `withdraw_callback`: account 7 withdraws 0 from the new vault, and a
payee free to change storage leaves a share and supply on the books without assets. -/
theorem callback_needs_premise : ∃ (J : StateInv FixedRateVault) (σ : Entry), J.pay = true ∧
    Backed σ ∧ Reaches J σ sumCall[FixedRateVault]{ withdraw } fun u => ¬ solvent u.storage := by
  refine ⟨⟨fun _ => True, true⟩, { State.init FixedRateVault with
    env := (Storage.init _, ⟨0, rfl⟩, ()), tx := { msgSender := ⟨7, rfl⟩ } }, rfl,
    initial_backed rfl, .inline rfl ?_⟩
  iterate 3
    refine .after (R := fun _ => True) rfl (fun _ _ => trivial) (by decide +kernel) fun _ => ?_
  refine .cons (.transferResume (st := short one) (nt := []) (sb := one) rfl
    ((PaymentWitness.transfer_run _ _ _).trans (if_pos (by decide +kernel))) trivial trivial)
    (.nil fun v hv => .nil fun hi => ?_)
  rw [hv] at hi; exact withdraw_needs_solvent.2.1.2 hi.2

/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.initial_backed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial_backed
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.deposit_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_backed
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_backed
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.deposit_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_enter
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_enter
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.holder_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms holder_paid
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_callback
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.holder_unpaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms holder_unpaid
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.self_deposit_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms self_deposit_uncovered
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.callback_needs_premise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callback_needs_premise
end Solidity.Examples.SumInvariants.FixedRateVault
