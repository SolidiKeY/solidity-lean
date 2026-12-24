import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.Defi.WrappedEther
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.TotalSpecs.Support

/-!
# Solmate's WETH: total specifications of `deposit` and `withdraw`

The port `Benchmark/Defi/WrappedEther.lean` checks one update of each function and leaves the
companion update unchecked, so its `ensures` clauses fail on a typed store where that update wraps. Here each function gets what it does on **every** store, and the port's clauses
under one named hypothesis.

* `deposit_run`, `withdraw_run`: the run of each body as an equation, the end state or a revert.
* `deposit_returns_iff`, `withdraw_returns_iff`: when a body returns, with no other hypothesis.
  `withdraw` needs the balance, the contract's funds and a recipient that accepts.
* `deposit_effect`, `withdraw_effect`: what every returning run leaves: the checked word exactly,
  the unchecked word modulo `2^256`, and every other balance as it was.
* `deposit_exact`, `withdraw_exact`: the port's equations as integers where
  `SenderWithinSupply` holds; `withdraw_other` and `withdraw_self` are the ledger
  equations, for another caller and for the contract paying itself; they need no bound.
* `deposit_total`, `withdraw_total`: the same as total specifications (`TotalSpec`), with the
  wrapping `+%` and `-%` in `ensures`; `deposit_port`, `withdraw_port`: the port's clauses and the
  frame, as diamond contracts, under the bound. A diamond accepts a run out of fuel; that these
  runs return is `deposit_returns_iff` and `withdraw_returns_iff`. `wrapReturns` and `unwrapBox` are callers that use
  the total specifications.

`SenderWithinSupply` is a hypothesis of `deposit_exact` and `withdraw_exact`; `deposit_port`,
`withdraw_port` and `wrapReturns` write it as `balanceOf[msg.sender] <= totalSupply`. It is not added
to the port's clauses, which stay refuted. The transfer is the model's (`State.canPay`, `State.pay`): the
recipient runs no code.
-/

namespace Solidity.Examples.TotalSpecs.WrappedEther

open MappingSum SumInvariants Solidity.Examples.Benchmark.Defi.WrappedEther
open PaymentConditions (RecipientAccepts canPay_iff)
open scoped Scoped
local instance : InContract := ⟨WrappedEther⟩
attribute [local semireducible] Path.append Path.index

/-! ## Single writes, for any contract -/

section General
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {s : Storage C}
  {p q : SRef C (.prim .uint)} {x : Int}
/-- The word `x` wraps to. -/
def wrap (x : Int) : Word := ⟨x % Semantics.uintBound, decide_eq_true
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩⟩
/-- An integer in range is its own word. -/
theorem ofInt_wrap (h : 0 ≤ x ∧ x < Semantics.uintBound) : PrimTy.uint.ofInt? x = some (wrap x) :=
  (dif_pos (decide_eq_true h)).trans
    (congrArg some (Subtype.ext (Int.emod_eq_of_lt h.1 h.2).symm))
/-- `s` with the word that `x` wraps to at `p`. -/
def put (s : Storage C) (p : SRef C (.prim .uint)) (x : Int) : Storage C :=
  (s.save p (.prim (wrap x))).getD s
/-- The write of `put` succeeds at a defined word. -/
theorem save_put (hf : (s.find p).isSome = true) (x : Int) :
    s.save p (.prim (wrap x)) = some (put s p x) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
    ((Decide.Storage.save_isSome s p (.prim (wrap x))).trans hf)
  unfold put; rw [ht]; rfl
/-- The written word, wrapped. -/
theorem read_put (hf : (s.find p).isSome = true) :
    readWord (put s p x) p = x % Semantics.uintBound := read_save (save_put hf x)
/-- Every word on another path is kept. -/
theorem read_put_ne (hf : (s.find p).isSome = true) (hd : Theory.diverges p.labels q.labels = true) :
    readWord (put s p x) q = readWord s q := read_frame hd (save_put hf x)
/-- A checked `op=` commits exactly when the integer result `x` is a word, and otherwise reverts. -/
theorem opStore_eq (hf : (σ.storage.find p).isSome = true) {op : BinOp} {a : Word}
    (hx : BinOp.arithInt op (readWord σ.storage p) a.val = some x) :
    opStoreT σ op p a = if 0 ≤ x ∧ x < Semantics.uintBound
      then .ok ⟨σ.withStorage (put σ.storage p x), List.prefix_refl _⟩ else .error .revert := by
  obtain ⟨⟨y⟩, hy⟩ := Option.isSome_iff_exists.1 hf
  have hc : compoundT op .uint y.val a.val = PrimTy.uint.ofInt? x := by
    unfold compoundT; rw [show y.val = readWord σ.storage p by unfold readWord; rw [hy], hx]; rfl
  unfold opStoreT; rw [hy]
  show (TRes.ofOpt (compoundT op .uint y.val a.val) >>= _) = _
  rw [hc]; split
  · next h =>
    rw [ofInt_wrap h]; show (TRes.ofOpt (σ.storage.save p (.prim (wrap x))) >>= _) = _
    rw [save_put hf]; rfl
  · next h => rw [show PrimTy.uint.ofInt? x = none from dif_neg fun h' => h (of_decide_eq_true h')]; rfl
/-- An assignment of a wrapped value always commits. -/
theorem assign_eq (hf : (σ.storage.find p).isSome = true) {l : Loc C Γ (.prim .uint)} {e : Val C Γ .uint}
    (hl : l.resolveT σ = .ok p) (he : e.evalT σ = .ok (wrap x)) :
    TRun.assign l (.val e) σ = .ok ⟨σ.withStorage (put σ.storage p x), List.prefix_refl _⟩ := by
  unfold TRun.assign Src.valueT; dsimp only; rw [he, hl]
  show (TRes.ofOpt (σ.storage.save p (.prim (wrap x))) >>= _) = _
  rw [save_put hf]; rfl
/-- Unchecked `l + a` and `l - a` are the wrapped sum and difference. -/
theorem wrapped_eq (hf : (σ.storage.find p).isSome = true) {l : Loc C Γ (.prim .uint)}
    {a : Simple C Γ .uint} (hl : l.resolveT σ = .ok p) :
    (Val.binop .addW rfl rfl (.read l) (.simple a) : Val C Γ .uint).evalT σ =
      .ok (wrap (readWord σ.storage p + (a.evalT σ).val)) ∧
    (Val.binop .subW rfl rfl (.read l) (.simple a) : Val C Γ .uint).evalT σ =
      .ok (wrap (readWord σ.storage p - (a.evalT σ).val)) := by
  constructor <;> (unfold Val.evalT; rw [FeeOnTransfer.read_ok hl hf]
                   exact congrArg TRes.ofOpt (dif_pos (wrap _).2))
end General

/-! ## The two bodies and their stores -/

/-- A call of `deposit`. -/
def depositCall : Fml WrappedEther [] := dl!{ [ deposit(); ] true }
/-- A call of `withdraw`. -/
def withdrawCall : Fml WrappedEther [] := dl!{ [ withdraw(amount); ] true }
/-- The body of `deposit`. -/ abbrev depositBody := call_part% 2 depositCall
/-- The body of `withdraw`. -/ abbrev withdrawBody := call_part% 2 withdrawCall
/-- The storage of the port. -/ abbrev Store := Storage WrappedEther
/-- `balanceOf[k]`, the place. -/
abbrev cell (k : Word) : SRef WrappedEther (.prim .uint) := (Accounting.balances rfl).cell k
/-- `totalSupply`, the place. -/
abbrev sup : SRef WrappedEther (.prim .uint) := Accounting.supply rfl
/-- `balanceOf[k]`. -/ abbrev balance (s : Store) (k : Word) : Int := readWord s (cell k)
/-- `totalSupply`. -/ abbrev total (s : Store) : Int := readWord s sup
/-- `amount`, the parameter of `withdraw`. -/
abbrev Amount (σ : State WrappedEther [.val .uint]) : Word := TEnv.get .here σ.env

/-- **The supply bound**: `balanceOf[msg.sender] <= totalSupply` on entry. It follows from the sum
invariant `sum(balanceOf) == totalSupply`, since no balance exceeds the sum (`MapSlot.le_sum`). It is a hypothesis of the theorems below, and **not** a premise added to the port's clauses. -/
def SenderWithinSupply {Γ : Ctx} (σ : State WrappedEther Γ) : Prop :=
  balance σ.storage σ.tx.msgSender ≤ total σ.storage

/-- The two writes of `deposit`, each reading the store that it finds. -/
def deposited (s : Store) (k v : Word) : Store :=
  let t := put s sup (total s + v.val)
  put t (cell k) (balance t k + v.val)
/-- The two writes of `withdraw`, each reading the store that it finds. -/
def withdrawn (s : Store) (k a : Word) : Store :=
  let t := put s (cell k) (balance s k - a.val)
  put t sup (total t - a.val)

section Stores
variable (s : Store) {j k v a : Word} (x : Int)
/-- Every balance is defined. -/
theorem cell_some (k : Word) : (s.find (cell k)).isSome = true := (Accounting.balances rfl).total s k
/-- A supply write keeps every balance. -/
theorem balance_put_sup : balance (put s sup x) k = balance s k :=
  read_put_ne rfl (by rw [SRef.labels_eq, SRef.labels_eq]; rfl)
/-- A balance write keeps the supply. -/
theorem total_put_cell : total (put s (cell k) x) = total s :=
  read_put_ne (cell_some s k) (by rw [SRef.labels_eq, SRef.labels_eq]; rfl)
/-- A balance write keeps every other balance. -/
theorem balance_put_ne (h : j ≠ k) : balance (put s (cell k) x) j = balance s j :=
  read_put_ne (cell_some s k) (by
    unfold SRef.labels
    change Theory.diverges [.root _, .key ⟨.uint, k⟩] [.root _, .key ⟨.uint, j⟩] = true
    simp [Theory.diverges, h.symm])
/-- What `deposit` stores: the credit and the supply modulo `2^256`, every other balance kept. -/
theorem deposited_reads :
    balance (deposited s k v) k = (balance s k + v.val) % Semantics.uintBound ∧
    total (deposited s k v) = (total s + v.val) % Semantics.uintBound ∧
    ∀ j, j ≠ k → balance (deposited s k v) j = balance s j := by
  refine ⟨(read_put (cell_some ..)).trans (by rw [balance_put_sup]),
    (total_put_cell ..).trans (read_put rfl), fun j h => ?_⟩
  exact (balance_put_ne _ _ h).trans (balance_put_sup ..)
/-- What `withdraw` stores: the debit and the supply modulo `2^256`, every other balance kept. -/
theorem withdrawn_reads :
    balance (withdrawn s k a) k = (balance s k - a.val) % Semantics.uintBound ∧
    total (withdrawn s k a) = (total s - a.val) % Semantics.uintBound ∧
    ∀ j, j ≠ k → balance (withdrawn s k a) j = balance s j := by
  refine ⟨(balance_put_sup ..).trans (read_put (cell_some ..)),
    (read_put rfl).trans (by rw [total_put_cell]), fun j h => ?_⟩
  exact (balance_put_sup ..).trans (balance_put_ne _ _ h)
end Stores

/-! ## `deposit` at run level -/

section Deposit
variable (σ : State WrappedEther [])
/-- **The run of `deposit`**, on every store: both writes, or a revert. -/
theorem deposit_run :
    Prog.run σ depositBody = if total σ.storage + σ.tx.msgValue.val < Semantics.uintBound
      then .ok ⟨σ.withStorage (deposited σ.storage σ.tx.msgSender σ.tx.msgValue), List.prefix_refl _⟩
      else .error .revert := by
  have h0 := Int.add_nonneg (bounds σ.storage sup).1 (word_bounds σ.tx.msgValue).1
  have e := opStore_eq (σ := σ) (p := sup) (op := .add) (a := σ.tx.msgValue) rfl rfl
  unfold Prog.run; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]
  split
  · next h =>
    refine (TRun.seq_ok (e.trans (if_pos ⟨h0, h⟩))).trans ?_
    exact congrArg (Except.map _) (TRun.seq_ok (assign_eq (cell_some _ _) rfl (wrapped_eq (cell_some _ _) rfl).1))
  · next h => exact TRun.seq_err (e.trans (if_neg fun h' => h h'.2))
/-- **(1) `deposit` returns exactly when `totalSupply + msg.value` fits in a word.** -/
theorem deposit_returns_iff : (∃ o, Prog.run σ depositBody = .ok o) ↔
    total σ.storage + σ.tx.msgValue.val < Semantics.uintBound := by
  rw [deposit_run]; split <;> simp [*]
variable {σ}
/-- **(1), (5) What every returning `deposit` leaves**, with no hypothesis on the store: the
caller's balance wrapped, the supply exact, every other balance kept. -/
theorem deposit_effect {o} (hr : Prog.run σ depositBody = .ok o) :
    balance o.st.storage σ.tx.msgSender =
      (balance σ.storage σ.tx.msgSender + σ.tx.msgValue.val) % Semantics.uintBound ∧
    total o.st.storage = total σ.storage + σ.tx.msgValue.val ∧
    ∀ j, j ≠ σ.tx.msgSender → balance o.st.storage j = balance σ.storage j := by
  rw [deposit_run] at hr; split at hr <;> cases hr
  next h =>
  obtain ⟨hb, hs, hj⟩ := deposited_reads σ.storage (k := σ.tx.msgSender) (v := σ.tx.msgValue)
  exact ⟨hb, hs.trans (Int.emod_eq_of_lt
    (Int.add_nonneg (bounds σ.storage sup).1 (word_bounds σ.tx.msgValue).1) h), hj⟩
/-- **(2) The port's two equations of `deposit`**, as integers, where the supply bound holds. -/
theorem deposit_exact (hs : SenderWithinSupply σ) {o} (hr : Prog.run σ depositBody = .ok o) :
    balance o.st.storage σ.tx.msgSender =
      balance σ.storage σ.tx.msgSender + σ.tx.msgValue.val ∧
    total o.st.storage = total σ.storage + σ.tx.msgValue.val := by
  obtain ⟨hb, ht, _⟩ := deposit_effect hr
  have hf := (deposit_returns_iff σ).1 ⟨o, hr⟩
  exact ⟨hb.trans (Int.emod_eq_of_lt (Int.add_nonneg (bounds σ.storage (cell _)).1
    (word_bounds σ.tx.msgValue).1) (Int.lt_of_le_of_lt (Int.add_le_add_right hs _) hf)), ht⟩
end Deposit

/-! ## `withdraw` at run level -/

section Withdraw
variable (σ : State WrappedEther [.val .uint])
/-- **The run of `withdraw(amount)`**, on every store: both writes and the payment, or a revert. -/
theorem withdraw_run :
    Prog.run σ withdrawBody =
      if (Amount σ).val ≤ balance σ.storage σ.tx.msgSender ∧ σ.canPay σ.tx.msgSender (Amount σ) = true
      then .ok ⟨(σ.withStorage (withdrawn σ.storage σ.tx.msgSender (Amount σ))).pay
        σ.tx.msgSender (Amount σ).val, List.prefix_refl _⟩
      else .error .revert := by
  have h0 := (bounds σ.storage (cell σ.tx.msgSender)).2; have h1 := (word_bounds (Amount σ)).1
  have e := opStore_eq (σ := σ) (p := cell σ.tx.msgSender) (op := .sub) (a := Amount σ)
    (cell_some _ _) rfl
  have pay := PaymentWitness.transfer_run
    (σ.withStorage (withdrawn σ.storage σ.tx.msgSender (Amount σ))) (.env .msgSender rfl) (.local .here)
  unfold Prog.run; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]
  by_cases h : (Amount σ).val ≤ balance σ.storage σ.tx.msgSender
  · refine (TRun.seq_ok (e.trans (if_pos ⟨Int.sub_nonneg.2 h, by omega⟩))).trans ?_
    refine (congrArg (Except.map _) (TRun.seq_ok (assign_eq (p := sup) rfl rfl (wrapped_eq rfl rfl).2))).trans ?_
    by_cases hc : σ.canPay σ.tx.msgSender (Amount σ) = true
    · rw [if_pos ⟨h, hc⟩]
      exact (congrArg (fun r => Except.map _ (Except.map _ r))
        (TRun.seq_ok (P := TRun.nil) (pay.trans (if_pos hc)))).trans rfl
    · rw [if_neg fun h' => hc h'.2]
      exact (congrArg (fun r => Except.map _ (Except.map _ r))
        (TRun.seq_err (P := TRun.nil) (pay.trans (if_neg hc)))).trans rfl
  · rw [if_neg fun h' => h h'.1]
    exact TRun.seq_err (e.trans (if_neg fun h' => h (Int.sub_nonneg.1 h'.1)))
/-- **(3) `withdraw(amount)` returns exactly when** the caller's balance covers `amount`, the
contract holds `amount`, and the recipient does not refuse the payment (`RecipientAccepts`). -/
theorem withdraw_returns_iff : (∃ o, Prog.run σ withdrawBody = .ok o) ↔
    (Amount σ).val ≤ balance σ.storage σ.tx.msgSender ∧ (Amount σ).val ≤ σ.selfBalance.val ∧
      RecipientAccepts σ σ.tx.msgSender (Amount σ) := by
  rw [withdraw_run, ← canPay_iff]; split <;> simp [*]
variable {σ}
/-- **(3), (5) What every returning `withdraw(amount)` leaves**, with no hypothesis on the store:
the caller's balance exact, the supply wrapped, every other balance kept. -/
theorem withdraw_effect {o} (hr : Prog.run σ withdrawBody = .ok o) :
    balance o.st.storage σ.tx.msgSender = balance σ.storage σ.tx.msgSender - (Amount σ).val ∧
    total o.st.storage = (total σ.storage - (Amount σ).val) % Semantics.uintBound ∧
    ∀ j, j ≠ σ.tx.msgSender → balance o.st.storage j = balance σ.storage j := by
  rw [withdraw_run] at hr; split at hr <;> cases hr
  next h =>
  obtain ⟨hb, hs, hj⟩ := withdrawn_reads σ.storage (k := σ.tx.msgSender) (a := Amount σ)
  have h0 : balance σ.storage σ.tx.msgSender < _ := (bounds ..).2
  have h1 := (word_bounds (Amount σ)).1
  exact ⟨hb.trans (Int.emod_eq_of_lt (Int.sub_nonneg.2 h.1) (by omega)), hs, hj⟩
/-- **(4) The port's two storage equations of `withdraw(amount)`**, as integers, where the supply
bound holds. The two ledger equations are `withdraw_other` and `withdraw_self`. -/
theorem withdraw_exact (hs : SenderWithinSupply σ) {o} (hr : Prog.run σ withdrawBody = .ok o) :
    balance o.st.storage σ.tx.msgSender = balance σ.storage σ.tx.msgSender - (Amount σ).val ∧
    total o.st.storage = total σ.storage - (Amount σ).val := by
  obtain ⟨hb, ht, _⟩ := withdraw_effect hr
  have hf := ((withdraw_returns_iff σ).1 ⟨o, hr⟩).1; unfold SenderWithinSupply at hs
  have h0 : total σ.storage < _ := (bounds ..).2; have h1 := (word_bounds (Amount σ)).1
  exact ⟨hb, ht.trans (Int.emod_eq_of_lt (Int.sub_nonneg.2 (Int.le_trans hf hs)) (by omega))⟩
/-- **(4) The ledger equation for another caller**: a returning `withdraw(amount)` pays `amount`. -/
theorem withdraw_other (hne : σ.tx.msgSender ≠ σ.tx.selfAddress) {o}
    (hr : Prog.run σ withdrawBody = .ok o) :
    (Semantics.lookupBy σ.tx.msgSender o.st.net).getD 0 =
      (Semantics.lookupBy σ.tx.msgSender σ.net).getD 0 - (Amount σ).val := by
  rw [withdraw_run] at hr; split at hr <;> cases hr
  have h := fun e => hne (Subtype.ext e)
  unfold State.pay; dsimp only [State.withStorage]
  rw [if_neg h, Semantics.lookupBy_setBy_self, Option.getD_some]
/-- **(4) Self-payment**: where the contract is the caller, a returning `withdraw(amount)` leaves
the ledger and the contract's funds as they were. The burn is `withdraw_effect`. -/
theorem withdraw_self (hself : σ.tx.msgSender = σ.tx.selfAddress) {o}
    (hr : Prog.run σ withdrawBody = .ok o) :
    o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance := by
  rw [withdraw_run] at hr; split at hr <;> cases hr
  exact ⟨if_pos (congrArg Subtype.val hself), if_pos (congrArg Subtype.val hself)⟩
end Withdraw

/-! ## Total specifications -/

/-- **`deposit`, total**: it returns, with the wrapped balance, the exact supply and the frame,
where `totalSupply + msg.value` fits, and otherwise reverts. -/
theorem deposit_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) depositBody
      cdlIn![]{
        totalSupply + msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![old, oldNet]{
        find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) +% msg.value ∧
          find(storage, totalSupply) = find(old, totalSupply) + msg.value }
      cdlIn![old, oldNet]{
        ∀ uint k; (k != msg.sender → find(storage, balanceOf[k]) = find(old, balanceOf[k])) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := Γ)) (by sol_symex; sol_close), fun σ h => ?_⟩
  have hb : FunContract (CallRet.none (Γ := Γ)) depositBody
      (.not cdlIn![]{
        totalSupply + msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 })
      .ff .box :=
    FunContract.ofValid' (args := Args.nil (Γ := Γ)) (by sol_symex; sol_close)
  have hb := hb σ h
  have e : Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st depositBody = _ := deposit_run σ
  rw [e] at hb ⊢; split at hb
  · exact absurd trivial hb.1
  · next hn => exact ⟨.revert, if_neg hn, .inl rfl⟩

/-- **(2), (5) The port's clauses of `deposit`** and the frame, where the supply bound holds too.
The bound is a hypothesis of this theorem, not a premise added to the port's clauses. -/
theorem deposit_port {Γ : Ctx} :
    FunContract (CallRet.none (Γ := Γ)) depositBody
      cdlIn![]{
        totalSupply + msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
          balanceOf[msg.sender] <= totalSupply }
      cdlIn![old, oldNet]{
        find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) + msg.value ∧
          find(storage, totalSupply) = find(old, totalSupply) + msg.value ∧
          (∀ uint k; (k != msg.sender → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) }
      .diamond :=
  FunContract.ofValid' (args := Args.nil (Γ := Γ)) (by sol_symex; sol_close)

/-- `amount <= balanceOf[msg.sender]`, and the payment goes through. No term reads the recipient's
answer; that the transfer returns is the formula `⟨ msg.sender.transfer(amount); ⟩ true`. -/
def withdrawReq : Fml WrappedEther [.val .uint] :=
  cdlIn![uint amount]{ amount <= balanceOf[msg.sender] ∧ ⟨ msg.sender.transfer(amount); ⟩ true }

/-- `balanceOf[msg.sender]`, the term of `withdrawReq`. -/
def senderBalance : Tm WrappedEther [.val .uint] (.val .uint) :=
  .app2 .find (.app0 .storage) (.app2 (.at .map) (.app0 (.root "balanceOf" rfl))
    (.app0 (.env .msgSender)))

/-- `withdrawReq` is the condition of `withdraw_run`. -/
theorem withdrawReq_iff (σ : State WrappedEther [.val .uint]) : holds σ withdrawReq ↔
    (Amount σ).val ≤ balance σ.storage σ.tx.msgSender ∧
      σ.canPay σ.tx.msgSender (Amount σ) = true := by
  refine and_congr ?_ ?_
  · obtain ⟨⟨y⟩, hy⟩ := Option.isSome_iff_exists.1 (cell_some σ.storage σ.tx.msgSender)
    rw [show balance σ.storage σ.tx.msgSender = y.val by unfold balance readWord; rw [hy]]
    have e : senderBalance.eval σ = some y := by
      show ((σ.storage.find (cell σ.tx.msgSender)).bind fun v => some v.view) = _; rw [hy]; rfl
    have e' : Tm.eval σ (.app2 (.binop .le rfl) (.pvV .here) senderBalance) =
        some (decide ((Amount σ).val ≤ y.val) : Bool) := by
      show binopT .le (p := .uint) rfl (Amount σ) (senderBalance.eval σ) = _; rw [e]; rfl
    exact (holds_eq_of_eval (p := .bool) e' rfl).trans decide_eq_true_iff
  · refine (holds_modal_cons_iff σ .diamond _ _ _ _).trans ?_
    unfold Stmt.runSt
    rw [show Stmt.run σ (.transfer _ _) = _ from PaymentWitness.transfer_run ..]; split
    · next h => exact iff_of_true ⟨⟨trivial, nofun⟩, nofun⟩ h
    · next h => exact iff_of_false (fun h' => nomatch h'.1) h

/-- Names the parameter of `withdraw` in the obligations; its value is not used. -/
def withdrawArgs {Γ : Ctx} : Args WrappedEther Γ [.val .uint] :=
  Args.nil.snoc .uint (.user "amount") (.simple (.lit 0 rfl))

/-- A box contract is a diamond contract where the body returns. -/
theorem diamond_of_returns {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req req' : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (hb : FunContract ret body req ens .box) (hq : ∀ σ, holds σ req' → holds σ req)
    (hr : ∀ σ, holds σ req' → ∃ o, Prog.run (ret.enterT σ).st body = .ok o) :
    FunContract ret body req' ens .diamond := by
  intro σ h; obtain ⟨o, ho⟩ := hr σ h
  have := hb σ (hq σ h); rw [ho] at this ⊢; exact this

/-- **`withdraw(amount)`, total**: it returns, with the exact balance, the wrapped supply and the
frame, where `withdrawReq` holds, and otherwise reverts. -/
theorem withdraw_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) withdrawBody withdrawReq
      cdlIn![uint amount, old, oldNet]{
        find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) - amount ∧
          find(storage, totalSupply) = find(old, totalSupply) -% amount }
      cdlIn![uint amount, old, oldNet]{
        ∀ uint k; (k != msg.sender → find(storage, balanceOf[k]) = find(old, balanceOf[k])) } := by
  refine ⟨diamond_of_returns (req := .tt) (FunContract.ofValid' (args := withdrawArgs)
    (by sol_symex; sol_close)) (fun _ _ => trivial) fun σ h => ?_, fun σ h => ?_⟩
  · exact ⟨_, (withdraw_run σ).trans (if_pos ((withdrawReq_iff σ).1 h))⟩
  · exact ⟨.revert, (withdraw_run σ).trans (if_neg fun h' => h ((withdrawReq_iff σ).2 h')), .inl rfl⟩

/-- **(4), (5) The port's four clauses of `withdraw(amount)`** and the frame, where the supply bound
holds too; the bound is a hypothesis of this theorem, not a premise added to the port's clauses.
The third and fourth clauses separate self-payment. -/
theorem withdraw_port {Γ : Ctx} :
    FunContract (CallRet.none (Γ := Γ)) withdrawBody
      (.and withdrawReq cdlIn![uint amount]{ balanceOf[msg.sender] <= totalSupply })
      cdlIn![uint amount, old, oldNet]{
        find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) - amount ∧
          find(storage, totalSupply) = find(old, totalSupply) - amount ∧
          (msg.sender != this → net(msg.sender) = net(oldNet, msg.sender) - amount) ∧
          (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) ∧
          (∀ uint k; (k != msg.sender → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) }
      .diamond :=
  diamond_of_returns (req := cdlIn![uint amount]{ balanceOf[msg.sender] <= totalSupply })
    (FunContract.ofValid' (args := withdrawArgs) (by sol_symex; sol_close))
    (fun _ h => h.2) fun σ h => ⟨_, (withdraw_run σ).trans (if_pos ((withdrawReq_iff σ).1 h.1))⟩

/-! ## Callers -/

/-- A caller of `deposit` at the diamond, by `deposit_total`. -/
theorem wrapReturns : ⊨ᶠ dl!{
    totalSupply + msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
      balanceOf[msg.sender] <= totalSupply ∧ b == balanceOf[msg.sender]
      → ⟨ deposit(); ⟩ balanceOf[msg.sender] == b + msg.value } := by
  total_contract .nonpayable deposit_total
  all_goals (sol_symex; sol_close)
/-- A caller of `withdraw` at the box, by `withdraw_total`: no `requires` is owed. -/
theorem unwrapBox : ⊨ᶠ dl!{
    b == balanceOf[msg.sender] → [ withdraw(amount); ] balanceOf[msg.sender] == b - amount } := by
  total_contract .nonpayable withdraw_total
  all_goals (sol_symex; sol_close)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.deposit_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deposit_run
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.deposit_returns_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deposit_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.deposit_effect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deposit_effect
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.deposit_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deposit_exact
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_run
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_returns_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_effect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_effect
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_exact
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_other' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_other
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_self
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.deposit_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deposit_total
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.deposit_port' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deposit_port
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_total
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.withdraw_port' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_port
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.wrapReturns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrapReturns
/-- info: 'Solidity.Examples.TotalSpecs.WrappedEther.unwrapBox' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unwrapBox

end Solidity.Examples.TotalSpecs.WrappedEther
