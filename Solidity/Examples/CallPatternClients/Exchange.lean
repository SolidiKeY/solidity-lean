import Solidity.Semantics.ExternalTryWitness
import Solidity.Examples.SumInvariants.Vault
import Solidity.Examples.SumInvariants.FeeOnTransfer
/-!
# An exchange that pulls one token and pays another

A client of the call patterns behind `Solidity.Goals.externalCallPatterns`: `exchange(v)` pulls `v`
of `tokenA` from the caller, books it (`bookedA += v`, `bookedB -= v`), and pays `v` of `tokenB`.
The constructor books the stock of `tokenB` to sell; that the contract holds it is assumed
(`before`). `deployed_exchanges` completes a positive exchange from a deployment.

**The run**, without callbacks (`Prog.run`): `exchange_run` has no premise; `exchange_outcome` says
when it returns, by SafeERC20's acceptance, under `standardERC20` for each call (`standard_needed`).
`exchange_step` is the same for a completed transaction (`Lifetime.Step`) that sends no ether, and
`second_failure_undoes` the rollback of booked amounts if the second call fails.

**The tokens.** The ledger (`TokenLedger`) is an assumption about the tokens, not state of the
model. It describes one token and has no address, so the claim is proved for each token with the
other call holding its ledger fixed (`tokenA_covered`, `tokenB_covered`). `tokens_covered` takes a
ledger for each address and the added premise that a call moves only its own token (`OnlyMoves`,
listed as `balanceAccounting`). `TokenMove.Accounting` is false if the contract calls itself.

**Equal addresses.** The proof needs the balance to cover `bookedA + bookedB`, which is kept
(`same_token_covered`). Covering each amount alone is not (`same_token_not_covered`).
**Control.** `exchangeSwallowing` ignores a `false` reply and a revert (`swallowing_returns`): the
caller pays for nothing (`caller_paid_for_nothing`).
-/
namespace Solidity.Examples.CallPatternClients.Exchange
open Solidity.CallPatterns Solidity.MappingSum Solidity.Lifetime
open Semantics (ExtResult)
open SumInvariants.Accounting (checked)
open SumInvariants.FeeOnTransfer (word read_root)

/-- The exchange, and the control that swallows a failure of its second call. -/
def Exchange : Contract := contract!{
  uint immutable tokenA; uint immutable tokenB; uint bookedA; uint bookedB;
  constructor(uint a, uint b, uint stock) { tokenA = a; tokenB = b; bookedB = stock; }
  function exchange(uint v) public {
    try I(tokenA).transferFrom(msg.sender, address(this), v) returns (bool ok) { require(ok); }
      catch { revert(); }
    bookedA += v; bookedB -= v;
    try I(tokenB).transfer (msg.sender, v) returns (bool ok) { require(ok); } catch { revert(); }
  }
  function exchangeSwallowing(uint v) public {
    try I(tokenA).transferFrom(msg.sender, address(this), v) returns (bool ok) { require(ok); }
      catch { revert(); }
    bookedA += v; bookedB -= v;
    try I(tokenB).transfer (msg.sender, v) returns (bool ok) { } catch { }
  }
}
/-- `tokenA`. -/ abbrev tokenA : SRef Exchange (.prim .uint) := .ofRoot "tokenA" rfl
/-- `tokenB`. -/ abbrev tokenB : SRef Exchange (.prim .uint) := .ofRoot "tokenB" rfl
/-- `bookedA`. -/ abbrev bookedA : SRef Exchange (.prim .uint) := .ofRoot "bookedA" rfl
/-- `bookedB`. -/ abbrev bookedB : SRef Exchange (.prim .uint) := .ofRoot "bookedB" rfl
/-- `tokenB`, `tokenA` and `v`. -/ abbrev Frame : Ctx := [.val .uint, .val .uint, .val .uint]
/-- The states `exchange(v)` starts in. -/ abbrev Entry := State Exchange [.val .uint]
/-- The argument `v`. -/ abbrev amount (σ : Entry) : Word := σ.env.1
/-- `tokenA.safeTransferFrom(msg.sender, address(this), v)`. -/
def pull : SafeCall Exchange [.val .uint, .val .uint] :=
  ⟨.local .here, .transferFrom (.env .msgSender rfl) (.env .selfAddress rfl) (.local (.there .here))⟩
/-- `tokenB.safeTransfer(msg.sender, v)`. -/
def pay : SafeCall Exchange Frame :=
  ⟨.local .here, .transfer (.env .msgSender rfl) (.local (.there (.there .here)))⟩
/-- `exchange` up to its second call, then `k`: the pull, both bookings, `tokenB` read. -/
def booking {Δ : Ctx} (k : Prog Exchange Frame Δ) : Prog Exchange [.val .uint] Δ :=
  .cons (.declLocal .uint (.user "a") (some (.read (.root "tokenA" rfl)))) <| .cons pull.stmt <|
  .cons (.opAssign .add rfl rfl (.root "bookedA" rfl) (.simple (.local (.there .here)))) <|
  .cons (.opAssign .sub rfl rfl (.root "bookedB" rfl) (.simple (.local (.there .here)))) <|
  .cons (.declLocal .uint (.user "b") (some (.read (.root "tokenB" rfl)))) k
/-- The state of the first call: `tokenA` read into a local. -/
def atPull (σ : Entry) : State Exchange [.val .uint, .val .uint] :=
  σ.push (t := .val .uint) (word σ.storage tokenA)
/-- The state of the second call, but for the booked storage (`booking_run`). -/
def atPay (σ : Entry) : State Exchange Frame :=
  (atPull σ).push (t := .val .uint) (word σ.storage tokenB)
/-- What a completed exchange of `v` does to the storage. -/
structure Booked (v : Int) (s t : Storage Exchange) : Prop where
  a : readWord t bookedA = readWord s bookedA + v
  b : readWord t bookedB = readWord s bookedB - v
  tokenA : word t tokenA = word s tokenA
  tokenB : word t tokenB = word s tokenB
/-- The first call is accepted, `bookedA` does not overflow, and `bookedB` covers `v`. -/
abbrev Pulls (accepts : Option ExtResult → Bool) (σ : Entry) : Prop :=
  accepts (pull.outcome (atPull σ)) = true ∧
    readWord σ.storage bookedA + (amount σ).val < Semantics.uintBound ∧
    (amount σ).val ≤ readWord σ.storage bookedB
/-- The second call is accepted as well. -/
abbrev Settles (accepts : Option ExtResult → Bool) (σ : Entry) : Prop :=
  Pulls accepts σ ∧ accepts (pay.outcome (atPay σ)) = true
/-! ## The run -/
section
variable {Γ Δ Ξ : Ctx} {s : Stmt Exchange Γ Δ}
/-- The state a run without callbacks ends in, or how it halts. -/
def after (σ : State Exchange Γ) (P : Prog Exchange Γ Δ) : TRes (State Exchange Δ) :=
  (Prog.run σ P).map (·.st)
variable {P : Prog Exchange Δ Ξ} {σ : State Exchange Γ}
/-- A first statement that returns. -/
theorem after_ok {o} (h : s.runR σ = .ok o) : after σ (.cons s P) = after o.st P := by
  show Except.map _ (TRun.seq s.runR P.runR σ) = Except.map _ (P.runR o.st)
  unfold TRun.seq; rw [h]; dsimp only; cases P.runR o.st <;> rfl
/-- A first statement that halts. -/
theorem after_error {e} (h : s.runR σ = .error e) : after σ (.cons s P) = .error e := by
  show Except.map _ (TRun.seq s.runR P.runR σ) = _; unfold TRun.seq; rw [h]; rfl
/-- One statement alone. -/
theorem single_run : Prog.run σ (.cons s .nil) = s.runR σ := by
  show TRun.seq s.runR TRun.nil σ = _; unfold TRun.seq; cases s.runR σ <;> rfl
/-- A block that binds a literal, then runs `P`. -/
theorem block_run {v : Word} {x : Var} {P : Prog Exchange (.val .uint :: Γ) Δ} :
    (Stmt.block (.cons (.declLocal .uint x (some (.simple (.lit v.1 v.2)))) P)).runR σ =
      (Prog.run (σ.push (t := .val .uint) v) P).map
        fun o => ⟨o.st.drop ((Ext.push .refl).trans P.ext), o.ext⟩ := by
  show Except.map _ (Except.map _ (Prog.run (σ.push (t := .val .uint) v) P)) = _
  cases Prog.run (σ.push (t := .val .uint) v) P <;> rfl
/-- A SafeERC20 pattern that is accepted, or not. -/
theorem call_run (c : SafeCall Exchange Γ) (σ) :
    (strictAccepts (c.outcome σ) = true → c.stmt.runR σ = .ok ⟨σ, List.prefix_refl _⟩) ∧
    (¬ strictAccepts (c.outcome σ) = true → c.stmt.runR σ = .error .revert) := by
  rw [SafeCall.run]; exact ⟨fun h => if_pos h, fun h => if_neg h⟩
variable (σ) {n : Name} {h : Exchange.rootType n = some (.prim .uint)}
/-- A state variable's word is what a read of it finds. -/
theorem found : σ.storage.find (.ofRoot n h) = some (.prim (word σ.storage (.ofRoot n h))) := by
  obtain ⟨⟨w⟩, hw⟩ := Option.ne_none_iff_exists'.1
    (Storage.find_ne_none_total σ.storage (.ofRoot n h) rfl)
  rw [hw]; congr; apply Subtype.ext; show _ = readWord _ _; unfold readWord; rw [hw]
/-- A state variable read into a fresh local. -/
theorem read_run {x : Var} : (Stmt.declLocal .uint x (some (.read (.root n h)))).runR σ =
    .ok ⟨σ.push (t := .val .uint) (word σ.storage (.ofRoot n h)), List.prefix_refl _⟩ := by
  show ((TRes.ofOpt (σ.storage.find (.ofRoot n h)) >>= fun v => pure v.view) >>= fun v =>
    pure (⟨σ.push (t := .val .uint) v, List.prefix_refl _⟩ : Out Exchange σ.H _)) = _
  rw [found]; rfl
/-- A checked `n += x` or `n -= x`: the new word written, or a revert out of range. -/
theorem book_run {op : BinOp} {x : Simple Exchange Γ .uint} {r d : Int} {ha hq}
    (hr : readWord σ.storage (.ofRoot n h) = r)
    (hop : BinOp.arithInt op r (x.evalT σ).val = some (r + d)) :
    (¬ (0 ≤ r + d ∧ r + d < Semantics.uintBound) ∧
      (Stmt.opAssign op ha hq (.root n h) (.simple x)).runR σ = .error .revert) ∨
    ∃ (v : Word) (t : Storage Exchange), v.val = r + d ∧
      σ.storage.save (.ofRoot n h) (.prim v) = some t ∧
      (Stmt.opAssign op ha hq (.root n h) (.simple x)).runR σ =
        .ok ⟨σ.withStorage t, List.prefix_refl _⟩ := by
  have c : compoundT op .uint (readWord σ.storage (.ofRoot n h)) (PrimTy.key (x.evalT σ)) =
      PrimTy.uint.ofInt? (r + d) := by
    show (BinOp.arithInt op _ (x.evalT σ).val).bind _ = _; rw [hr, hop]; rfl
  rw [show (Stmt.opAssign op ha hq (.root n h) (.simple x)).runR σ =
    opStoreT σ op (.ofRoot n h) (x.evalT σ) from rfl]
  unfold opStoreT; rw [found]
  change _ ∧ (TRes.ofOpt (compoundT op .uint (readWord σ.storage (.ofRoot n h)) _) >>= _) = _ ∨
    ∃ v t, _ ∧ _ ∧ (TRes.ofOpt (compoundT op .uint (readWord σ.storage (.ofRoot n h)) _) >>= _) = _
  rw [c]
  cases hv : PrimTy.uint.ofInt? (r + d) with
  | none =>
    refine .inl ⟨fun hr => ?_, rfl⟩
    rw [show PrimTy.uint.ofInt? _ = some _ from dif_pos (decide_eq_true hr)] at hv; cases hv
  | some v =>
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1
      (Storage.save_ne_none_total σ.storage (.ofRoot n h) rfl (.prim v))
    exact .inr ⟨v, t, checked hv, ht, by simp only [TRes.ofOpt, bind, Except.bind, ht]; rfl⟩
end
/-- `exchange` up to its second call: it gets there exactly when `Pulls` holds, or reverts. -/
theorem booking_run {Δ : Ctx} (k : Prog Exchange Frame Δ) (σ : Entry) :
    (Pulls strictAccepts σ ∧ ∃ t, Booked (amount σ).val σ.storage t ∧
      after σ (booking k) = after ((atPay σ).withStorage t) k) ∨
    (¬ Pulls strictAccepts σ ∧ after σ (booking k) = .error .revert) := by
  have hv := PrimTy.uint_nonneg (amount σ); have ha := bounds σ.storage bookedA
  unfold booking; rw [after_ok (read_run σ)]
  change _ ∧ (∃ t, _ ∧ after (atPull σ) _ = _) ∨ _ ∧ after (atPull σ) _ = _
  by_cases hp : strictAccepts (pull.outcome (atPull σ)) = true
  case neg => exact .inr ⟨fun h => hp h.1, after_error ((call_run _ _).2 hp)⟩
  rw [after_ok ((call_run _ _).1 hp)]
  rcases book_run (atPull σ) (n := "bookedA") (h := rfl) (ha := rfl) (hq := rfl) (op := .add)
    (x := .local (.there .here)) (d := (amount σ).val) rfl rfl with ⟨no, r⟩ | ⟨v₁, s₁, c₁, w₁, r⟩
  · exact .inr ⟨fun h => no ⟨Int.add_nonneg ha.1 hv, h.2.1⟩, after_error r⟩
  rw [after_ok r]; replace w₁ : σ.storage.save bookedA (.prim v₁) = some s₁ := w₁
  have hb₁ : readWord s₁ bookedB = readWord σ.storage bookedB := read_root (by decide) w₁
  rcases book_run ((atPull σ).withStorage s₁) (n := "bookedB") (h := rfl) (ha := rfl) (hq := rfl)
    (op := .sub) (x := .local (.there .here)) (d := -(amount σ).val) hb₁
    (congrArg some Int.sub_eq_add_neg) with ⟨no, r⟩ | ⟨v₂, s₂, c₂, w₂, r⟩
  · refine .inr ⟨fun h => no ?_, after_error r⟩
    have := h.2.2; have := bounds σ.storage bookedB; omega
  rw [after_ok r, after_ok (read_run _)]; replace w₂ : s₁.save bookedB (.prim v₂) = some s₂ := w₂
  replace c₁ : v₁.val = readWord σ.storage bookedA + (amount σ).val := c₁
  have b₁ := word_bounds v₁; have b₂ := word_bounds v₂
  have kept {p : SRef Exchange (.prim .uint)} (h₁ : "bookedA" ≠ p.root) (h₂ : "bookedB" ≠ p.root) :
      word s₂ p = word σ.storage p := Subtype.ext ((read_root h₂ w₂).trans (read_root h₁ w₁))
  have hB := kept (p := tokenB) (by decide) (by decide)
  refine .inl ⟨⟨hp, c₁ ▸ b₁.2, by omega⟩, s₂, ⟨?_, ?_, kept (by decide) (by decide), hB⟩, ?_⟩
  · rw [read_root (by decide) w₂, read_save w₁, c₁]
  · rw [read_save w₂, c₂]; omega
  · show after (((atPull σ).withStorage s₂).push (t := .val .uint) (word s₂ tokenB)) k = _
    rw [hB]; rfl
/-- A call of either function, by its last statement: `booking`, `last`, the locals popped. -/
def callWith (last : Stmt Exchange Frame Frame) : Prog Exchange [.val .uint] [.val .uint] :=
  .cons (.call "exchange" (Args.nil.snoc .uint (.user "v") (.simple (.local .here))) (.rets .nil)
    (booking (.cons last .nil))) .nil
/-- The caller gets back its local and the body's storage. -/
theorem callWith_run {last : Stmt Exchange Frame Frame} {σ : Entry} :
    (∀ t, after σ (booking (.cons last .nil)) = .ok ((atPay σ).withStorage t) →
      after σ (callWith last) = .ok (σ.withStorage t)) ∧
    ∀ e, after σ (booking (.cons last .nil)) = .error e → after σ (callWith last) = .error e := by
  have c : after σ (callWith last) = (Prog.run σ (booking (.cons last .nil))).map
      fun o => o.st.withEnv (TEnv.wk o.ext _ σ.env) := by
    unfold callWith after; rw [single_run]
    show Except.map _ (Prog.run σ (booking (.cons last .nil)) >>= _) = _
    cases Prog.run σ (booking (.cons last .nil)) <;> rfl
  rw [c]; unfold after
  cases Prog.run σ (booking (.cons last .nil)) with
  | error => exact ⟨nofun, fun _ h => by cases h; rfl⟩
  | ok o => exact ⟨fun t h => by obtain ⟨_, _⟩ := o; cases h; rfl, nofun⟩
/-- The run of the compiled call `exchange(v)`. -/
abbrev exchanged (σ : Entry) := after σ sumCall[Exchange]{ exchange }
/-- What `exchange` does, with no premise, by what the modelled `try` accepts. -/
theorem exchange_run (σ : Entry) :
    (Settles strictAccepts σ ∧ ∃ t, Booked (amount σ).val σ.storage t ∧
      exchanged σ = .ok (σ.withStorage t)) ∨
    (¬ Settles strictAccepts σ ∧ exchanged σ = .error .revert) := by
  show _ ∧ (∃ t, _ ∧ after σ (callWith pay.stmt) = _) ∨ _ ∧ after σ (callWith pay.stmt) = _
  rcases booking_run (.cons pay.stmt .nil) σ with ⟨hs, t, hb, hr⟩ | ⟨no, hr⟩
  · by_cases hp : strictAccepts (pay.outcome (atPay σ)) = true
    · exact .inl ⟨⟨hs, hp⟩, t, hb, callWith_run.1 _ (hr.trans
        (after_ok ((call_run pay ((atPay σ).withStorage t)).1 hp)))⟩
    · exact .inr ⟨fun h => hp h.2, callWith_run.2 _ (hr.trans
        (after_error ((call_run pay ((atPay σ).withStorage t)).2 hp)))⟩
  · exact .inr ⟨fun h => no h.1, callWith_run.2 _ hr⟩
/-- An exchange that does not settle reverts. -/
theorem rejected {σ : Entry} (h : ¬ Settles strictAccepts σ) : exchanged σ = .error .revert :=
  (exchange_run σ).elim (fun g => absurd g.1 h) (·.2)
/-- The premises of the exchange: neither token's call succeeds with empty return data. -/
def exchangePremises (σ : Entry) : List ProtocolPremise :=
  pull.safePremises (atPull σ) ++ pay.safePremises (atPay σ)
/-- **Without callbacks, `exchange` books both amounts or reverts**; the premises say when. -/
theorem exchange_outcome (σ : Entry) : ProtocolProof (exchangePremises σ)
    ((Settles safeAccepts σ ∧ ∃ t, Booked (amount σ).val σ.storage t ∧
      exchanged σ = .ok (σ.withStorage t)) ∨
    (¬ Settles safeAccepts σ ∧ exchanged σ = .error .revert)) := by
  intro holds
  have h := exchange_run σ; unfold Settles Pulls at h ⊢
  rwa [strictAccepts_eq_safeAccepts (pull.outcome (atPull σ)) (holds _ (.head _)),
    strictAccepts_eq_safeAccepts (pay.outcome (atPay σ)) (holds _ (.tail _ (.head _)))] at h
/-! ## Transactions -/
/-- The contract deployed with two token addresses and a stock, `exchange(v)` its only entry. -/
def system : System Exchange (Word × Word × Word) Word where
  deploy d := .cons (.block (.cons (.declLocal .uint (.user "a") (some (.simple (.lit d.1.1 d.1.2))))
    (.cons (.declLocal .uint (.user "b") (some (.simple (.lit d.2.1.1 d.2.1.2))))
    (.cons (.declLocal .uint (.user "stock") (some (.simple (.lit d.2.2.1 d.2.2.2))))
      sumCall[Exchange]{ constructor })))) .nil
  call v := .cons (.block (.cons (.declLocal .uint (.user "v") (some (.simple (.lit v.1 v.2))))
    sumCall[Exchange]{ exchange })) .nil
variable {w t : World Exchange} {v : Word} {tx : TTx}
/-- The state a transaction calls `exchange(v)` in. -/
def entered (w : World Exchange) (v : Word) (tx : TTx) : Entry :=
  ({ w.observe with tx := tx } : State Exchange []).push (t := .val .uint) v
theorem entered_storage : (entered w v tx).storage = w.storage := Storage.resetTransient_none _ rfl
/-- A completed transaction commits the storage of a run that returned, or none. -/
theorem step_run (zero : tx.msgValue.1 = 0) (h : Step system w (.call v tx) t) :
    (∃ τ, exchanged (entered w v tx) = .ok τ ∧ t.storage = τ.storage) ∨
    ∃ e, exchanged (entered w v tx) = .error e ∧ t.storage = w.storage := by
  have hr : system.run w v tx = (exchanged (entered w v tx)).map World.ofState := by
    unfold System.run exchanged after; rw [World.enter_zero w tx zero, zero]
    show (Prog.run _ (system.call v) >>= _) = _
    rw [show Prog.run _ (system.call v) = Except.map _ (Prog.run (entered w v tx)
      sumCall[Exchange]{ exchange }) from single_run.trans block_run]
    cases Prog.run (entered w v tx) sumCall[Exchange]{ exchange } <;> rfl
  rcases h with ⟨_, _, run⟩ | ⟨_, _, run⟩ <;> rw [hr] at run <;>
    cases he : exchanged (entered w v tx) <;> rw [he] at run <;> cases run
  · exact .inl ⟨_, rfl, Storage.resetTransient_none _ rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩
/-- **A completed transaction books both amounts or neither**; the premises only say which. -/
theorem exchange_step (zero : tx.msgValue.1 = 0) (h : Step system w (.call v tx) t) :
    ProtocolProof (exchangePremises (entered w v tx))
      ((Settles safeAccepts (entered w v tx) ∧ Booked v.val w.storage t.storage) ∨
        (¬ Settles safeAccepts (entered w v tx) ∧ t.storage = w.storage)) := by
  intro holds
  rcases exchange_outcome (entered w v tx) holds with ⟨hs, u, hb, e⟩ | ⟨no, e⟩ <;>
    rcases step_run zero h with ⟨_, e', ht⟩ | ⟨_, e', ht⟩ <;> rw [e] at e' <;> cases e'
  · exact .inl ⟨hs, ht ▸ entered_storage ▸ hb⟩
  · exact .inr ⟨no, ht⟩
/-- **A failure of the second call undoes the bookkeeping of the first.** -/
theorem second_failure_undoes (zero : tx.msgValue.1 = 0)
    (first : Pulls strictAccepts (entered w v tx))
    (second : strictAccepts (pay.outcome (atPay (entered w v tx))) = false) :
    (∃ s, Booked v.val w.storage s ∧
      after (entered w v tx) (booking .nil) = .ok ((atPay (entered w v tx)).withStorage s)) ∧
    exchanged (entered w v tx) = .error .revert ∧
    ∀ t, Step system w (.call v tx) t → t.storage = w.storage := by
  have e : exchanged (entered w v tx) = .error .revert := rejected (by simp [second])
  refine ⟨?_, e, fun t h => (step_run zero h).elim (fun ⟨_, e', _⟩ => ?_) (fun ⟨_, _, ht⟩ => ht)⟩
  · exact (booking_run .nil (entered w v tx)).elim
      (fun ⟨_, s, hb, hr⟩ => ⟨s, entered_storage ▸ hb, hr⟩) (fun h => absurd first h.1)
  · rw [e] at e'; cases e'
/-! ## The ghost ledger -/
/-- The contract's own address. -/ abbrev self (σ : Entry) : Nat := σ.tx.selfAddress.1.toNat
/-- The caller's address. -/ abbrev caller (σ : Entry) : Nat := σ.tx.msgSender.1.toNat
/-- The move an accepted `pull` makes on the ledger of `tokenA`. -/
def moveIn (σ : Entry) (pre post : TokenLedger) (credit : Nat) : TokenMove :=
  (pull.move (atPull σ) pre post credit).get rfl
/-- The move an accepted `pay` makes on the ledger of `tokenB`. -/
def moveOut (σ : Entry) (pre post : TokenLedger) (credit : Nat) : TokenMove :=
  (pay.move (atPay σ) pre post credit).get rfl
/-- A run that returns books both amounts. -/
theorem returned {σ : Entry} {τ} (h : exchanged σ = .ok τ) :
    Booked (amount σ).val σ.storage τ.storage := by
  rcases exchange_run σ with ⟨_, t, hb, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h; exact hb
/-- `tokenA` alone, its ledger held fixed by the second call: a return keeps `bookedA` covered. -/
theorem tokenA_covered (σ : Entry) {a₀ a₁ a₂ : TokenLedger} {c : Nat}
    (before : readWord σ.storage bookedA ≤ a₀ (self σ)) :
    ProtocolProof [(moveIn σ a₀ a₁ c).accountingPremise, (moveIn σ a₀ a₁ c).feePremise,
        ⟨.balanceAccounting, a₂ = a₁⟩]
      (∀ τ, exchanged σ = .ok τ → readWord τ.storage bookedA ≤ a₂ (self σ)) := by
  simp only [ProtocolProof, List.forall_mem_cons]; intro ⟨m, fee, (held : a₂ = a₁), _⟩ τ h
  have m : a₁ (self σ) = a₀ (self σ) + (amount σ).1.toNat :=
    (moveIn σ a₀ a₁ c).mirror_in _ rfl (by simp only [List.forall_mem_cons]; exact ⟨m, fee, nofun⟩)
  have := PrimTy.uint_nonneg (amount σ); rw [(returned h).a, held, m]; omega
/-- `tokenB` alone, its ledger held fixed by the first call: a return keeps `bookedB` covered. -/
theorem tokenB_covered (σ : Entry) {b₀ b₁ b₂ : TokenLedger} {c : Nat}
    (before : readWord σ.storage bookedB ≤ b₀ (self σ)) :
    ProtocolProof [⟨.balanceAccounting, b₁ = b₀⟩, (moveOut σ b₁ b₂ c).accountingPremise]
      (∀ τ, exchanged σ = .ok τ → readWord τ.storage bookedB ≤ b₂ (self σ)) := by
  intro holds τ h; have held : b₁ = b₀ := holds _ (.head _)
  have m : b₂ (self σ) = b₁ (self σ) - (amount σ).1.toNat :=
    (moveOut σ b₁ b₂ c).mirror_out _ rfl fun p hp => holds p (.tail _ hp)
  have := PrimTy.uint_nonneg (amount σ); rw [(returned h).b, m, held]; omega
/-- One ledger for each token address. -/ abbrev Ledgers := Nat → TokenLedger
/-- The address in a token variable. -/
def addr (s : Storage Exchange) (p : SRef Exchange (.prim .uint)) : Nat := (word s p).1.toNat
/-- A call of the token at `a` moves no other token. `TokenMove.Accounting` does not say this. -/
def OnlyMoves (a : Nat) (L L' : Ledgers) : Prop := ∀ b, b ≠ a → L' b = L b
/-- The balances of the contract at `me` in both tokens are at least the booked amounts. -/
def Covered (me : Nat) (s : Storage Exchange) (L : Ledgers) : Prop :=
  readWord s bookedA ≤ L (addr s tokenA) me ∧ readWord s bookedB ≤ L (addr s tokenB) me
/-- The premises on the tokens at `a` and `b`: ledgers `L₀` before, `L₁` between, `L₂` after. -/
def tokenPremises (σ : Entry) (a b : Nat) (L₀ L₁ L₂ : Ledgers) (c d : Nat) : List ProtocolPremise :=
  [(moveIn σ (L₀ a) (L₁ a) c).accountingPremise, (moveIn σ (L₀ a) (L₁ a) c).feePremise,
    ⟨.balanceAccounting, OnlyMoves a L₀ L₁⟩,
    (moveOut σ (L₁ b) (L₂ b) d).accountingPremise, ⟨.balanceAccounting, OnlyMoves b L₁ L₂⟩]
/-- **Two different tokens**: a return keeps both balances at least the booked amounts. -/
theorem tokens_covered (σ : Entry) {a b : Nat} {L₀ L₁ L₂ : Ledgers} {c d : Nat}
    (ha : addr σ.storage tokenA = a) (hb : addr σ.storage tokenB = b) (ne : a ≠ b)
    (before : Covered (self σ) σ.storage L₀) : ProtocolProof (tokenPremises σ a b L₀ L₁ L₂ c d)
      (∀ τ, exchanged σ = .ok τ → Covered (self σ) τ.storage L₂) := by
  subst ha hb; simp only [ProtocolProof, tokenPremises, List.forall_mem_cons]
  intro ⟨m₁, fee, only₁, m₂, only₂, _⟩ τ h
  unfold Covered addr; rw [(returned h).tokenA, (returned h).tokenB]
  exact ⟨tokenA_covered σ (a₂ := L₂ (addr σ.storage tokenA)) before.1
      (by simp only [List.forall_mem_cons]; exact ⟨m₁, fee, only₂ _ ne, nofun⟩) τ h,
    tokenB_covered σ (b₂ := L₂ (addr σ.storage tokenB)) before.2
      (by simp only [List.forall_mem_cons]; exact ⟨only₁ _ ne.symm, m₂, nofun⟩) τ h⟩
/-- **One token at both addresses**: a balance that covers the sum still does after a return. -/
theorem same_token_covered (σ : Entry) {a : Nat} {L₀ L₁ L₂ : Ledgers} {c d : Nat}
    (ha : addr σ.storage tokenA = a) (hb : addr σ.storage tokenB = a)
    (before : readWord σ.storage bookedA + readWord σ.storage bookedB ≤ L₀ a (self σ)) :
    ProtocolProof [(moveIn σ (L₀ a) (L₁ a) c).accountingPremise,
        (moveIn σ (L₀ a) (L₁ a) c).feePremise, (moveOut σ (L₁ a) (L₂ a) d).accountingPremise]
      (∀ τ, exchanged σ = .ok τ → Covered (self σ) τ.storage L₂ ∧
        readWord τ.storage bookedA + readWord τ.storage bookedB ≤ L₂ a (self σ)) := by
  simp only [ProtocolProof, List.forall_mem_cons]; intro ⟨m, fee, n, _⟩ τ h; have bk := returned h
  have m : L₁ a (self σ) = L₀ a (self σ) + (amount σ).1.toNat :=
    (moveIn σ _ _ c).mirror_in _ rfl (by simp only [List.forall_mem_cons]; exact ⟨m, fee, nofun⟩)
  have n : L₂ a (self σ) = L₁ a (self σ) - (amount σ).1.toNat :=
    (moveOut σ _ _ d).mirror_out _ rfl (by simp only [List.forall_mem_cons]; exact ⟨n, nofun⟩)
  have := PrimTy.uint_nonneg (amount σ); have := bk.a; have := bk.b
  have := bounds τ.storage bookedA; have := bounds τ.storage bookedB
  unfold addr at ha hb; unfold Covered addr; rw [bk.tokenA, bk.tokenB, ha, hb]; omega
/-! ## Concrete states -/
/-- Account `5` deploys the contract at `9`. -/
def creation (a b stock : Word) : TRes (State Exchange []) :=
  Exchange.deployT (system.deploy (a, b, stock)) { msgSender := ⟨5, rfl⟩, selfAddress := ⟨9, rfl⟩ }
/-- The world a run ends in; a run that halts gives a default, which no theorem here uses. -/
def landed (r : TRes (World Exchange)) := r.toOption.getD (World.ofState (State.deploy Exchange {}))
/-- The deployed contract. -/
def deployed (a b stock : Word) := landed ((creation a b stock).map World.ofState)
theorem deployed_reachable {a b stock : Word} (h : (creation a b stock).toBool = true) :
    Lifetime.Reachable system (deployed a b stock) := by
  rcases e : creation a b stock with _ | σ; · rw [e] at h; cases h
  exact .init ⟨_, _, σ, trivial, e, by unfold deployed; rw [e]; rfl⟩
/-- Caller `5` sends `exchange(1)` to contract `9`; tokens `a` and `b` reply `r₁` and `r₂`. -/
def replies (a b : Word) (r₁ r₂ : ExtResult) : TTx :=
  { msgSender := ⟨5, rfl⟩, selfAddress := ⟨9, rfl⟩, ext := [
      (⟨a, "transferFrom", [.uint ⟨5, rfl⟩, .uint ⟨9, rfl⟩, .uint ⟨1, rfl⟩]⟩, r₁),
      (⟨b, "transfer", [.uint ⟨5, rfl⟩, .uint ⟨1, rfl⟩]⟩, r₂)] }
/-- `exchange(1)` on the contract deployed with tokens `7` and `8` and a stock of `1`. -/
def start (r₁ r₂ : ExtResult) : Entry :=
  entered (deployed ⟨7, rfl⟩ ⟨8, rfl⟩ ⟨1, rfl⟩) ⟨1, rfl⟩ (replies ⟨7, rfl⟩ ⟨8, rfl⟩ r₁ r₂)
/-- The reply `true`. -/ abbrev yes : ExtResult := .ok [⟨1, rfl⟩]
/-- An accepted reply is not empty. -/
theorem standard {r} (h : strictAccepts r = true) : r ≠ some (.ok []) := by rintro rfl; cases h
/-- **Each premise of `exchange_outcome` is needed**: SafeERC20 would settle, the model reverts. -/
theorem standard_needed :
    (let σ := start (.ok []) yes;
      pay.StandardReturn (atPay σ) ∧ Settles safeAccepts σ ∧ exchanged σ = .error .revert) ∧
    (let σ := start yes (.ok []);
      pull.StandardReturn (atPull σ) ∧ Settles safeAccepts σ ∧ exchanged σ = .error .revert) := by
  exact ⟨⟨standard (by decide +kernel), by decide +kernel, rejected (by decide +kernel)⟩,
    standard (by decide +kernel), by decide +kernel, rejected (by decide +kernel)⟩
/-- The world after `exchange(1)` with both tokens replying `true`. -/
def next (a b : Word) (w : World Exchange) := landed (system.run w ⟨1, rfl⟩ (replies a b yes yes))
/-- A stock of `2` of token `b` is deployed, and an exchange of `1` for token `7` completes. -/
abbrev Completes (b : Word) : Prop :=
  let w := deployed ⟨7, rfl⟩ b ⟨2, rfl⟩; let t := next ⟨7, rfl⟩ b w
  Lifetime.Reachable system w ∧ Step system w (.call ⟨1, rfl⟩ (replies ⟨7, rfl⟩ b yes yes)) t ∧
    readWord w.storage bookedB = 2 ∧ readWord t.storage bookedA = 1 ∧ readWord t.storage bookedB = 1
/-- **A positive exchange completes on a deployed contract**, for different and equal addresses. -/
theorem deployed_exchanges : Completes ⟨8, rfl⟩ ∧ Completes ⟨7, rfl⟩ := by
  have ok {r : TRes (World Exchange)} (h : r.toBool = true) : r = .ok (landed r) := by
    cases r; cases h; rfl
  constructor <;> exact ⟨deployed_reachable (by decide +kernel),
    .commit (by unfold World.accepts; decide +kernel) trivial (ok (by decide +kernel)),
    by decide +kernel⟩
/-- Balances of one token in which the caller `5` and the contract `9` hold `x` and `y`. -/
def holding (x y : Nat) : TokenLedger := fun a => if a = 5 then x else if a = 9 then y else 0
/-- A pull of `1` out of balances `1` and `1`, and a payment of `1` back, both keep their books. -/
theorem sample_moves {w a b r₁ r₂} : let σ := entered w ⟨1, rfl⟩ (replies a b r₁ r₂)
    (moveIn σ (holding 1 1) (holding 0 2) 1).Accounting ∧
    (moveOut σ (holding 0 2) (holding 1 1) 1).Accounting := by
  have other {z x y x' y'} (h₁ : z ≠ 5) (h₂ : z ≠ 9) : holding x y z = holding x' y' z := by
    simp only [holding, if_neg h₁, if_neg h₂]
  exact ⟨⟨(by decide : (5 : Nat) ≠ 9), rfl, rfl, fun _ h₁ h₂ => other h₁ h₂⟩,
    (by decide : (9 : Nat) ≠ 5), rfl, rfl, fun _ h₁ h₂ => other h₂ h₁⟩
/-- Token `7` at both addresses, and a stock of `2`: the second `exchange(1)`. -/
def shared : Entry := entered (next ⟨7, rfl⟩ ⟨7, rfl⟩ (deployed ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨2, rfl⟩))
  ⟨1, rfl⟩ (replies ⟨7, rfl⟩ ⟨7, rfl⟩ yes yes)
/-- **With one token at both addresses `Covered` is not kept.** Every premise of `tokens_covered` but
`a ≠ b` holds, yet `exchange(1)` returns with balance `1` and `bookedA == 2`. The storage is that of
`Completes`; the ledger is assumed, and one that covered the stock would cover the sum. -/
theorem same_token_not_covered : ∃ (L₀ L₁ L₂ : Ledgers) (c d : Nat) (τ : Entry),
    addr shared.storage tokenA = 7 ∧ addr shared.storage tokenB = 7 ∧
    Covered (self shared) shared.storage L₀ ∧
    (∀ p ∈ exchangePremises shared ++ tokenPremises shared 7 7 L₀ L₁ L₂ c d, p.claim) ∧
    exchanged shared = .ok τ ∧ ¬ Covered (self shared) τ.storage L₂ := by
  have ⟨hs, x, y⟩ : Settles strictAccepts shared ∧ readWord shared.storage bookedA = 1 ∧
    readWord shared.storage bookedB = 1 := by decide +kernel
  obtain ⟨_, t, bk, e⟩ := (exchange_run shared).resolve_right fun h => h.1 hs
  refine ⟨fun _ => holding 1 1, fun z => if z = 7 then holding 0 2 else holding 1 1,
    fun _ => holding 1 1, 1, 1, _, by decide +kernel, by decide +kernel, ?_, ?_, e, fun h => ?_⟩
  · unfold Covered; rw [x, y]; exact ⟨by decide, by decide⟩
  · simp only [exchangePremises, SafeCall.safePremises, tokenPremises, List.cons_append,
      List.nil_append, List.forall_mem_cons]
    exact ⟨standard hs.1.1, standard hs.2, sample_moves.1, rfl, fun z hz => if_neg hz,
      sample_moves.2, fun z hz => (if_neg hz).symm, nofun⟩
  · have h : readWord t bookedA ≤ 1 := h.1
    rw [bk.a, x] at h; exact absurd h (by decide)
/-! ## Control: the second failure swallowed -/
/-- `exchangeSwallowing`'s second call. -/
def swallow : Stmt Exchange Frame Frame :=
  .tryCall pay.ext SafeCall.okBinder .nil .nil .none .nil .nil .nil .nil false
/-- After `Pulls`, a second call that replies `false` or reverts is ignored: both amounts booked. -/
theorem swallowing_returns (σ : Entry) (first : Pulls strictAccepts σ) {r : ExtResult}
    (second : pay.outcome (atPay σ) = some r)
    (fails : (∃ ws, r = .ok (⟨0, rfl⟩ :: ws)) ∨ ∀ d, r ≠ .ok d) :
    (∃ t, Booked (amount σ).val σ.storage t ∧
      after σ sumCall[Exchange]{ exchangeSwallowing } = .ok (σ.withStorage t)) ∧
    exchanged σ = .error .revert := by
  constructor
  · obtain ⟨_, t, hb, hr⟩ := (booking_run (.cons swallow .nil) σ).resolve_right fun h => h.1 first
    have run : swallow.runR ((atPay σ).withStorage t) =
        .ok ⟨(atPay σ).withStorage t, List.prefix_refl _⟩ := by
      have nz : (pay.ext.addr.evalT ((atPay σ).withStorage t)).1 ≠ 0 := fun z => by
        rw [show pay.outcome (atPay σ) = none from if_pos z] at second; cases second
      rw [show pay.outcome (atPay σ) = _ from if_neg nz] at second
      rcases r with d | d | c | d
      · obtain ⟨ws, ⟨⟩⟩ := fails.resolve_right fun h => h d rfl
        exact TRun.externalTry_ok pay.ext SafeCall.okBinder .nil .nil .none .nil .nil .nil .nil _
          _ ws (false, ()) rfl nz second
      · exact TRun.externalTry_error pay.ext _ .nil .nil .none .nil .nil .nil .nil _ d nz second
      · exact TRun.externalTry_panic pay.ext _ .nil .nil .none .nil .nil .nil .nil _ c nz second
      · exact TRun.externalTry_other pay.ext _ .nil .nil .none .nil .nil .nil .nil _ d nz second
    exact ⟨t, hb, (callWith_run (last := swallow)).1 _ (hr.trans (after_ok run))⟩
  · refine rejected fun ⟨_, h⟩ => ?_; rw [second] at h
    rcases fails with ⟨_, rfl⟩ | no; · cases h
    cases r <;> first | cases h | exact no _ rfl
/-- **The caller pays and receives nothing.** Tokens `7` and `8` differ and the pull keeps every
premise. The payment reverts, so `L₁` is final if a reverted call moves nothing (assumed, not
proved). `exchangeSwallowing(1)` returns with both amounts booked; `exchange(1)` reverts. -/
theorem caller_paid_for_nothing : ∃ (w : World Exchange) (tx : TTx) (τ : Entry) (L₀ L₁ : Ledgers),
    let σ := entered w ⟨1, rfl⟩ tx; Lifetime.Reachable system w ∧ w.accepts tx ∧
    addr σ.storage tokenA = 7 ∧ addr σ.storage tokenB = 8 ∧
    pay.outcome (atPay σ) = some (.other []) ∧
    (moveIn σ (L₀ 7) (L₁ 7) 1).Accounting ∧ (moveIn σ (L₀ 7) (L₁ 7) 1).FeeFree ∧ OnlyMoves 7 L₀ L₁ ∧
    after σ sumCall[Exchange]{ exchangeSwallowing } = .ok τ ∧ Booked 1 σ.storage τ.storage ∧
    L₀ 7 (caller σ) = 1 ∧ L₁ 7 (caller σ) = 0 ∧ L₁ 8 (caller σ) = L₀ 8 (caller σ) ∧
    exchanged σ = .error .revert := by
  have second : pay.outcome (atPay (start yes (.other []))) = some (.other []) := by decide +kernel
  obtain ⟨⟨t, bk, e⟩, r⟩ := swallowing_returns _ (by decide +kernel) second (.inr nofun)
  exact ⟨deployed ⟨7, rfl⟩ ⟨8, rfl⟩ ⟨1, rfl⟩, _, _, fun _ => holding 1 1,
    fun z => if z = 7 then holding 0 2 else holding 1 1, deployed_reachable (by decide +kernel),
    by unfold World.accepts; decide +kernel, by decide +kernel, by decide +kernel, second,
    sample_moves.1, rfl, fun z hz => if_neg hz, e, bk, rfl, rfl, rfl, r⟩
/-- The results above, for one axiom pin. -/
theorem results : type_of% @exchange_outcome ∧ type_of% @exchange_step ∧
    type_of% @second_failure_undoes ∧ type_of% deployed_exchanges ∧ type_of% @tokens_covered ∧
    type_of% @same_token_covered ∧ type_of% same_token_not_covered ∧ type_of% standard_needed ∧
    type_of% @swallowing_returns ∧ type_of% caller_paid_for_nothing :=
  ⟨@exchange_outcome, @exchange_step, @second_failure_undoes, deployed_exchanges, @tokens_covered,
    @same_token_covered, same_token_not_covered, standard_needed, @swallowing_returns,
    caller_paid_for_nothing⟩
/-- info: 'Solidity.Examples.CallPatternClients.Exchange.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms results
end Solidity.Examples.CallPatternClients.Exchange

