import Solidity.Semantics.Lifetime
import Solidity.Examples.Benchmark.Defi.RefundEscrow
import Solidity.Examples.Benchmark.Defi.ERC4626.Shares

/-!
# RefundEscrow: the recorded deposits never exceed the contract's Ether until it is closed

`Solvent`: if `state` is not 2 (Closed), `sum(deposits)` is at most the contract's own balance.
It is an inequality because Ether can reach a contract without `deposit` (a `selfdestruct` or a
block reward pays it without running its code). The port `Benchmark/Defi/RefundEscrow.lean` is
unchanged and the sum is `MapSlot.sum`. The theorems are about one call each; no reachability
over sequences of calls is defined here.

**When `msg.value` is credited.** On entry, not in the body: `World.enter` adds it to the balance
(`enter_ok`), and `deposit` only records it (`deposit_exact`). `deposit_keeps` goes from the world
before the payment to the world after the call.

**The sender is the contract itself.** `World.enter` credits every sender alike, so
`deposit_keeps` needs no premise on the sender. A payment to oneself moves no Ether (`State.pay`),
so for a self-call that credit would be wrong; `World.accepts` excludes one (`accepted_sender`).
However the body is entered, `deposit_solvent_iff` is the exact premise; `selfCall_breaks` enters
it without the credit, and the invariant breaks.

**Callbacks.** `Prog.run`, which the `_keeps` theorems are about, takes a transfer's callee to
change nothing. In `ExecP J` the callee may leave any storage and balance satisfying `J`; the
premise `callee : CalleeKeepsState J K` of the `_callback` theorems says `J` is exactly `K`. It is
used at the transfer only: `K` is owed when control leaves and assumed when it returns.
-/

namespace Solidity.MappingSum
open Lifetime
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}

/-! ## Any contract -/
/-- `Keeps` for a property of the whole state: every run of `P` that commits keeps `I`. -/
def KeepsState (I : ∀ {Γ : Ctx}, State C Γ → Prop) (P : Prog C Γ Δ) : Prop :=
  ∀ (σ : State C Γ) (o : Out C σ.H Δ), I σ → Prog.run σ P = .ok o → I o.st
/-- Entering credits `msg.value` to the balance, whoever the sender is. -/
theorem enter_ok {s : World C} {tx : TTx} {σ : State C []} (h : s.enter tx = .ok σ) :
    σ.storage = Storage.resetTransient s.storage ∧ σ.tx = tx ∧
      σ.selfBalance.val = s.balance.val + tx.msgValue.val := by
  refine ⟨World.enter_storage h, ?_⟩; obtain ⟨b, hb, h⟩ := tbind_ok_inv h; cases h
  exact ⟨rfl, Examples.SumInvariants.Accounting.checked (TRes.ofOpt_ok hb)⟩
/-- A top-level transaction does not come from the contract itself. -/
theorem accepted_sender {s : World C} {tx : TTx} (h : s.accepts tx) :
    tx.msgSender ≠ tx.selfAddress := h.1 ▸ h.2.2
/-- `tx` enters `s`, runs `P` with some values of its free locals, and commits `t`. -/
def Transacts (s : World C) (tx : TTx) (P : Prog C Γ Δ) (t : World C) : Prop :=
  ∃ σ e o, s.enter tx = .ok σ ∧ Prog.run (σ.withEnv e) P = .ok o ∧ World.ofState o.st = t
/-- What `m[k]` holds, as a word. -/
def MapSlot.entry (m : MapSlot C) (s : Storage C) (k : Word) : Word :=
  ⟨readWord s (m.cell k), decide_eq_true (bounds s (m.cell k))⟩
/-- Every key of a mapping reads a word. -/
theorem MapSlot.find_entry (m : MapSlot C) (s : Storage C) (k : Word) :
    s.find (m.cell k) = some (.prim (m.entry s k)) := by
  have h := m.total s k
  have hv : (m.entry s k).val = readWord s (m.cell k) := rfl
  unfold readWord at hv; split at hv
  · rename_i v e; rw [e, Subtype.ext hv]
  · rename_i e; rw [e] at h; cases h
/-- A read of `m[k]` never fails. -/
theorem MapSlot.evalEntry {name : Name} (hm : C.rootType name = some MapTy) (k : Simple C Γ .uint) :
    (Val.read (.index .map (.loc (.root name hm)) (.simple k))).evalT σ =
      .ok ((MapSlot.mk name hm).entry σ.storage (k.evalT σ)) := by
  show (TRes.ofOpt (σ.storage.find ((MapSlot.mk name hm).cell (k.evalT σ))) >>= _) = _
  rw [MapSlot.find_entry]; rfl
/-- A read of a `uint` state variable never fails. -/
theorem evalRoot {name : Name} (hp : C.rootType name = some (.prim .uint)) :
    ∃ v : Word, (Val.read (Loc.root name hp) : Val C Γ .uint).evalT σ = .ok v ∧
      v.val = readWord σ.storage (.ofRoot name hp) := by
  have e : σ.storage.find (.ofRoot name hp) = some (σ.storage.get hp) := rfl
  unfold readWord; rw [e]
  cases h : σ.storage.get hp with
  | prim v =>
    refine ⟨v, ?_, rfl⟩
    show (TRes.ofOpt (σ.storage.find (.ofRoot name hp)) >>= fun v => pure v.view) = _
    rw [e, h]; rfl
/-- `==` on two `uint` operands that evaluate. -/
theorem evalEq {a b : Val C Γ .uint} {x y : Word} {ha hq} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (.binop .eqB ha hq a b : Val C Γ .bool).evalT σ = .ok (decide (x.val = y.val) : Bool) := by
  show (a.evalT σ >>= _) = _; rw [hx]
  show (b.evalT σ >>= _) = _; rw [hy]; rfl
/-- A `require` that passes: its condition was true. -/
theorem requireTrue {R : State C Γ → Prop} {c : Val C Γ .bool} (h : c.evalT σ = .ok true → R σ) :
    After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  cases v <;> cases hr; exact h hv
/-- An assignment of a value to a storage location. -/
theorem assignVal {R : State C Γ → Prop} {p : PrimTy} {l : Loc C Γ (.prim p)} {e : Val C Γ p}
    (h : ∀ r v t, l.resolveT σ = .ok r → e.evalT σ = .ok v →
      σ.storage.save r (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨v, hv, hx⟩ := tbind_ok_inv hx; cases hx
  obtain ⟨r, hl, hr⟩ := tbind_ok_inv hr; obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  exact h r v t hl hv (TRes.ofOpt_ok ht)
/-- A declared local, with the value it is bound to. -/
theorem declVal {p : PrimTy} {e : Val C Γ p} {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- A transfer that succeeds was funded and accepted. -/
theorem transferPaid {R : State C Γ → Prop} {r a : Val C Γ .uint}
    (h : ∀ addr amt, r.evalT σ = .ok addr → a.evalT σ = .ok amt → σ.canPay addr amt = true →
      R (σ.pay addr amt.1)) : After σ (TRun.transfer r a) R := by
  intro o hr; obtain ⟨addr, h₁, hr⟩ := tbind_ok_inv hr; obtain ⟨amt, h₂, hr⟩ := tbind_ok_inv hr
  split at hr <;> cases hr; exact h _ _ h₁ h₂ (by assumption)
/-- A payment debits the balance, except a payment to the contract itself. -/
theorem pay_balance {addr amt : Word} (h : amt.val ≤ σ.selfBalance.val) :
    (σ.pay addr amt.1).selfBalance.val =
      if addr = σ.tx.selfAddress then σ.selfBalance.val else σ.selfBalance.val - amt.val := by
  have hb := word_bounds σ.selfBalance; have ha := word_bounds amt; unfold Semantics.uintBound at hb
  unfold State.pay; simp only [← Subtype.ext_iff]; split
  · rfl
  · rw [uintOfNat_val (by omega)]; omega
theorem AfterC.mono {J : StateInv C} {P : Prog C Γ Δ} {Q R : State C Δ → Prop}
    (h : AfterC J σ P Q) (hq : ∀ t, Q t → R t) : AfterC J σ P R := fun o he => by
  have := h o he; cases o <;> first | exact hq _ this | exact this
/-- A call without results: all of the callee's final state but its locals. -/
theorem AfterC.callVoid {J : StateInv C} {Q : State C Δ → Prop} {ps Γf : Ctx} {f : Name}
    {args : Args C Γ ps} {body : Prog C ([] ++ ps) Γf} {P : Prog C Γ Δ}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (σ.withEnv a) body fun t =>
      ∀ e, AfterC J (t.withEnv e) P Q) :
    AfterC J σ (.cons (.call f args (.rets .nil) body) P) Q := by
  apply AfterC.cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have := h a ha _ hb
  cases o' <;> first | exact this _ | exact this
/-- A transfer: `J` is owed after the payment, and is all that is known when control returns. -/
theorem AfterC.transfer {J : StateInv C} {r a : Val C Γ .uint} {P : Prog C Γ Δ}
    {Q : State C Δ → Prop} (exit : After σ (TRun.transfer r a) J.at)
    (h : ∀ t, J.at t → AfterC J t P Q) : AfterC J σ (.cons (.transfer r a) P) Q := by
  apply AfterC.cons; intro o he
  cases he with
  | det =>
    show Commits _ (COut.ofRes (TRun.transfer r a σ))
    cases hr : TRun.transfer r a σ with
    | error => trivial
    | ok o => exact h _ (exit o hr)
  | transferHalt => trivial
  | transferViolated _ hr hj => exact hj (exit _ hr)
  | transferResume _ _ _ hj => exact h _ hj

/-! ### When a run commits, and how it fails otherwise -/
/-- `step` commits if `b`, and otherwise reverts without data. -/
def Ends (σ : State C Γ) (step : TStep C Γ Δ) (b : Bool) : Prop :=
  match step σ with | .ok _ => b = true | .error e => b = false ∧ e = .revert
namespace Ends
variable {step : TStep C Γ Ξ} {next : TStep C Ξ Δ} {b c : Bool}
theorem iff (h : Ends σ step b) : ((∃ o, step σ = .ok o) ↔ b = true) ∧
    ((¬ ∃ o, step σ = .ok o) → step σ = .error .revert) := by
  unfold Ends at h; split at h <;> simp_all
theorem seq {o : Out C σ.H Ξ} (hs : step σ = .ok o) (h : Ends o.st next c) :
    Ends σ (TRun.seq step next) c := by
  unfold Ends TRun.seq at *; rw [hs]; dsimp only; revert h; cases next o.st <;> exact id
/-- The last step. -/ theorem last (h : Ends σ step c) : Ends σ (TRun.seq step TRun.nil) c := by
  unfold Ends TRun.seq at *; revert h; cases step σ <;> exact id
theorem require {v : Val C Γ .bool} {next : TStep C Γ Δ} (hv : v.evalT σ = .ok b)
    (h : Ends σ next c) : Ends σ (TRun.seq (TRun.require v) next) (b && c) := by
  cases b with
  | true => exact seq (o := ⟨σ, List.prefix_refl _⟩) (by unfold TRun.require; rw [hv]; rfl) h
  | false => unfold Ends TRun.seq TRun.require; rw [hv]; exact ⟨rfl, rfl⟩
theorem transfer {r a : Val C Γ .uint} {addr amt : Word} (hr : r.evalT σ = .ok addr)
    (ha : a.evalT σ = .ok amt) : Ends σ (TRun.transfer r a) (σ.canPay addr amt) := by
  unfold Ends TRun.transfer; rw [hr, ok_bind, ha, ok_bind]
  cases σ.canPay addr amt <;> first | rfl | exact ⟨rfl, rfl⟩
theorem callVoid {ps Γf : Ctx} {args : Args C Γ ps} {a : TEnv C σ.H ps} {ext : Ext ([] ++ ps) Γf}
    {body : TStep C ([] ++ ps) Γf} (ha : args.evalT σ = .ok a) (h : Ends (σ.withEnv a) body c) :
    Ends σ (TRun.call args (.rets .nil) ext body) c := by
  unfold Ends TRun.call at *; rw [ha, ok_bind]; dsimp only [CallRet.enterT, RetBinders.enterT]
  revert h; cases body (σ.withEnv a) <;> exact id
end Ends
end Solidity.MappingSum

namespace Solidity.Examples.SumInvariants.RefundEscrow
open MappingSum Lifetime Operations Solidity.Examples.Benchmark.Defi.RefundEscrow
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- `deposits`. -/ abbrev deposits : MapSlot RefundEscrow := ⟨"deposits", rfl⟩
/-- `state`: 0 Active, 1 Refunding, 2 Closed. -/
abbrev phase : SRef RefundEscrow (.prim .uint) := .ofRoot "state" rfl
/-- `owner`. -/ abbrev owner : SRef RefundEscrow (.prim .uint) := .ofRoot "owner" rfl
/-- Until the escrow is closed, the balance covers the recorded deposits. -/
def Covered (s : Storage RefundEscrow) (balance : Word) : Prop :=
  readWord s phase ≠ 2 → deposits.sum s ≤ balance.val
variable {Γ : Ctx} {σ : State RefundEscrow Γ}
/-- **The invariant**, of a running state. -/
def Solvent {Γ : Ctx} (σ : State RefundEscrow Γ) : Prop := Covered σ.storage σ.selfBalance
/-- **The invariant**, between transactions. -/
def WorldSolvent (s : World RefundEscrow) : Prop := Covered s.storage s.balance
/-- State 2. -/
def Closed {Γ : Ctx} (σ : State RefundEscrow Γ) : Prop := readWord σ.storage phase = 2
/-- `withdraw(payee);`. -/ abbrev withdrawal := sumCall[RefundEscrow]{ withdraw }
/-- Its `payee`. -/ abbrev payee (σ : State RefundEscrow [.oldNet, .old, .val .uint]) : Word :=
  (Simple.local (.there (.there .here))).evalT σ

/-! ## What a committed call did -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
theorem phaseIs {n : Int} {hn ha hq} :
    (.binop .eqB ha hq (.read (.root "state" rfl)) (.simple (.lit n hn)) :
      Val RefundEscrow Γ .bool).evalT σ = .ok (decide (readWord σ.storage phase = n) : Bool) := by
  obtain ⟨v, hv, e⟩ := evalRoot (σ := σ) (C := RefundEscrow) (name := "state") rfl
  rw [evalEq hv rfl, e]; rfl
theorem phaseOf {n : Int} {hn ha hq}
    (h : (.binop .eqB ha hq (.read (.root "state" rfl)) (.simple (.lit n hn)) :
      Val RefundEscrow Γ .bool).evalT σ = .ok true) : readWord σ.storage phase = n := by
  rw [phaseIs] at h; exact of_decide_eq_true (Except.ok.inj h)
theorem phase_cell {s t : Storage RefundEscrow} {k v : Word}
    (hs : s.save (deposits.cell k) (.prim v) = some t) : readWord t phase = readWord s phase :=
  read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs
/-- `deposit` runs only in state 0; it records `msg.value` and leaves the balance alone. -/
theorem deposit_exact (J) (σ : State RefundEscrow _) :
    AfterC J σ sumCall[RefundEscrow]{ deposit } fun t =>
      t.selfBalance = σ.selfBalance ∧ readWord t.storage phase = readWord σ.storage phase ∧
      readWord σ.storage phase = 0 ∧
      deposits.sum t.storage = deposits.sum σ.storage + σ.tx.msgValue.val := by
  apply AfterC.callVoid; intro a ha; step requireTrue; intro _
  step requireTrue; intro h; replace h := phaseOf h
  step mapOp; intro v t hc hs
  apply AfterC.nil; intro e; apply AfterC.nil
  refine ⟨rfl, phase_cell hs, h, (deposits.sum_save _ _ _ _ hs).trans ?_⟩
  rw [Accounting.checked hc]
  show deposits.sum σ.storage - ?x + (?x + σ.tx.msgValue.val) = _; omega
/-- `close` ends in state 2. -/ theorem close_exact (J) (σ : State RefundEscrow _) :
    AfterC J σ sumCall[RefundEscrow]{ close } Closed := by
  apply AfterC.callVoid; intro a ha; step requireTrue; intro _
  step requireTrue; intro _
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  apply AfterC.nil; intro e; apply AfterC.nil; exact read_save hs
/-- `enableRefunds` goes from state 0 to state 1. -/
theorem enableRefunds_exact (J) (σ : State RefundEscrow _) :
    AfterC J σ sumCall[RefundEscrow]{ enableRefunds } fun t => readWord t.storage phase = 1 ∧
      readWord σ.storage phase = 0 ∧ t.selfBalance = σ.selfBalance ∧
      deposits.sum t.storage = deposits.sum σ.storage := by
  apply AfterC.callVoid; intro a ha; step requireTrue; intro _
  step requireTrue; intro h; replace h := phaseOf h
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  apply AfterC.nil; intro e; apply AfterC.nil
  exact ⟨read_save hs, h, rfl, deposits.frame (by decide) hs⟩
/-- The constructor leaves the deposits it finds and ends in state 0. -/
theorem constructor_exact (J) (σ : State RefundEscrow _) :
    AfterC J σ sumCall[RefundEscrow]{ «constructor» } fun t => readWord t.storage phase = 0 ∧
      t.selfBalance = σ.selfBalance ∧ deposits.sum t.storage = deposits.sum σ.storage := by
  apply AfterC.callVoid; intro a ha; step requireTrue; intro _
  step assignVal; intro r v s hr _ h₁; cases hr
  step assignVal; intro r v t hr _ h₂; cases hr
  step assignVal; intro r v u hr hv h₃; cases hr; cases hv
  apply AfterC.nil; intro e; apply AfterC.nil
  exact ⟨read_save h₃, rfl, (deposits.frame (by decide) h₃).trans
    ((deposits.frame (by decide) h₂).trans (deposits.frame (by decide) h₁))⟩
/-- What `withdraw(k)` did when control leaves it, to the storage `t` and the balance `b`: the entry
falls by the payment to 0, and so does the balance, which stays when `k` is the contract. -/
structure Paid (σ : State RefundEscrow Γ) (k : Word) (t : Storage RefundEscrow) (b : Word) :
    Prop where
  refunding : readWord σ.storage phase = 1
  phase : readWord t phase = 1
  funded : readWord σ.storage (deposits.cell k) ≤ σ.selfBalance.val
  entry : readWord t (deposits.cell k) = 0
  sum : deposits.sum t = deposits.sum σ.storage - readWord σ.storage (deposits.cell k)
  balance : b.val = if k = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - readWord σ.storage (deposits.cell k)
/-- `withdraw` in both readings: `J` is owed of the state after the payment. -/
theorem withdraw_steps (J) (σ : State RefundEscrow _)
    (exit : ∀ {Δ} (t : State RefundEscrow Δ), Paid σ (payee σ) t.storage t.selfBalance → J.at t) :
    AfterC J σ withdrawal J.at := by
  apply AfterC.callVoid; intro a ha; cases ha; step requireTrue; intro _
  step requireTrue; intro h; replace h := phaseOf h
  step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  refine AfterC.transfer (transferPaid fun addr amt hr ha hp => exit _ ?_)
    fun t hj => .nil fun e => .nil hj
  cases hr; cases ha; have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  exact ⟨h, (phase_cell hs).trans h, hf, read_save hs,
    (deposits.sum_save _ _ _ _ hs).trans (Int.add_zero _), pay_balance hf⟩
/-- `beneficiaryWithdraw` in both readings: it pays only in state 2, and writes no storage. -/
theorem beneficiaryWithdraw_steps (J) (σ : State RefundEscrow _)
    (exit : ∀ {Δ} (t : State RefundEscrow Δ), Closed σ → t.storage = σ.storage → J.at t) :
    AfterC J σ sumCall[RefundEscrow]{ beneficiaryWithdraw } J.at := by
  apply AfterC.callVoid; intro a ha
  step requireTrue; intro h; replace h := phaseOf h
  exact .transfer (transferPaid fun _ _ _ _ _ => exit _ h rfl) fun _ hj => .nil fun _ => .nil hj

/-! ## The invariant, call by call -/
private abbrev top : StateInv RefundEscrow := ⟨fun _ => True, true⟩
theorem storage_enter (s : Storage RefundEscrow) : Storage.resetTransient s = s :=
  Storage.resetTransient_none s rfl
theorem WorldSolvent.ofState : WorldSolvent (World.ofState σ) ↔ Solvent σ := by
  unfold WorldSolvent World.ofState Solvent; rw [storage_enter]
/-- What keeps `Solvent` keeps it from world to world: a credit only adds Ether. -/
theorem keeps_world {Δ : Ctx} {P : Prog RefundEscrow Γ Δ} (h : KeepsState Solvent P)
    {s t : World RefundEscrow} {tx : TTx} (hs : WorldSolvent s) (run : Transacts s tx P t) :
    WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨h₁, -, h₃⟩ := enter_ok he
  refine WorldSolvent.ofState.2 (h _ _ (fun hp => ?_) hr)
  change readWord σ.storage phase ≠ 2 at hp
  show deposits.sum σ.storage ≤ σ.selfBalance.val; rw [h₁, storage_enter] at hp ⊢
  have := hs hp; have := PrimTy.uint_nonneg tx.msgValue; omega
/-- **The exact premise of `deposit`**: when the body starts, the balance covers the recorded
deposits and `msg.value`. -/
theorem deposit_solvent_iff {σ : State RefundEscrow _} {o}
    (run : Prog.run σ sumCall[RefundEscrow]{ deposit } = .ok o) :
    Solvent o.st ↔ deposits.sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  obtain ⟨hb, hp, h0, hs⟩ := (deposit_exact top σ).run o run
  unfold Solvent Covered; rw [hb, hp, h0, hs]; exact ⟨fun h => h (by decide), fun h _ => h⟩
/-- **`deposit` keeps the invariant**, from the world before the payment, which `World.enter`
credits, to the world after the call. -/
theorem deposit_keeps {s t : World RefundEscrow} {tx : TTx} (hs : WorldSolvent s)
    (run : Transacts s tx sumCall[RefundEscrow]{ deposit } t) : WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨h₁, h₂, h₃⟩ := enter_ok he
  have hp : readWord σ.storage phase = 0 := ((deposit_exact top _).run o hr).2.2.1
  refine WorldSolvent.ofState.2 ((deposit_solvent_iff hr).2 ?_)
  show deposits.sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val
  rw [h₁, storage_enter] at hp ⊢
  have := hs (by rw [hp]; decide); rw [h₂]; omega
/-- **The constructor establishes the invariant** from the initial storage. -/
theorem constructor_establishes {tx : TTx} {e o} (run : Prog.run
      ((State.deploy RefundEscrow tx).withEnv e) sumCall[RefundEscrow]{ «constructor» } = .ok o) :
    readWord o.st.storage phase = 0 ∧ WorldSolvent (World.ofState o.st) := by
  obtain ⟨hp, hb, hs⟩ := (constructor_exact top _).run o run
  refine ⟨hp, WorldSolvent.ofState.2 fun _ => ?_⟩
  rw [hs, hb]; exact Int.le_trans (Int.le_of_eq deposits.initial) (PrimTy.uint_nonneg _)
theorem close_keeps : KeepsState Solvent sumCall[RefundEscrow]{ close } :=
  fun σ o _ run hp => (hp ((close_exact top σ).run o run)).elim
theorem enableRefunds_keeps : KeepsState Solvent sumCall[RefundEscrow]{ enableRefunds } := by
  intro σ o h run _
  obtain ⟨_, h0, hb, hs⟩ := (enableRefunds_exact top σ).run o run
  rw [hs, hb]; exact h (by rw [h0]; decide)
theorem Paid.solvent {k b : Word} {t : Storage RefundEscrow} (h : Paid σ k t b) (hs : Solvent σ) :
    Covered t b := by
  intro _
  have := hs (by rw [h.refunding]; decide); have := (bounds σ.storage (deposits.cell k)).1
  rw [h.sum, h.balance]; split <;> omega
/-- Every successful `withdraw`: the entry falls by the payment, and the balance falls by it, or
stays when `payee` is the contract. -/
theorem withdraw_paid {σ : State RefundEscrow _} {o} (run : Prog.run σ withdrawal = .ok o) :
    Paid σ (payee σ) o.st.storage o.st.selfBalance :=
  (withdraw_steps ⟨fun t => Paid σ _ t.storage t.selfBalance, true⟩ σ fun _ h => h).run o run
theorem withdraw_keeps : KeepsState Solvent withdrawal :=
  fun _ _ h run => (withdraw_paid run).solvent h
/-- `beneficiaryWithdraw` runs only in state 2, and stays there: the invariant claims nothing. -/
theorem beneficiaryWithdraw_closed {σ : State RefundEscrow _} {o}
    (run : Prog.run σ sumCall[RefundEscrow]{ beneficiaryWithdraw } = .ok o) :
    Closed σ ∧ Closed o.st :=
  (beneficiaryWithdraw_steps ⟨fun t => Closed σ ∧ Closed t, true⟩ σ
    fun t h e => ⟨h, show readWord t.storage phase = 2 from e ▸ h⟩).run o run
/-- **No function leaves state 2** (the constructor runs at deployment only). -/
theorem closed_final : KeepsState Closed sumCall[RefundEscrow]{ deposit } ∧
    KeepsState Closed sumCall[RefundEscrow]{ close } ∧
    KeepsState Closed sumCall[RefundEscrow]{ enableRefunds } ∧ KeepsState Closed withdrawal ∧
    KeepsState Closed sumCall[RefundEscrow]{ beneficiaryWithdraw } := by
  refine ⟨fun σ o h r => ((deposit_exact top σ).run o r).2.1.trans h,
    fun σ o _ r => (close_exact top σ).run o r, fun σ o h r => ?_, fun σ o h r => ?_,
    fun σ o _ r => (beneficiaryWithdraw_closed r).2⟩
  · have := ((enableRefunds_exact top σ).run o r).2.1; unfold Closed at h; omega
  · have := (withdraw_paid r).refunding; unfold Closed at h; omega

/-! ## Withdrawals are covered -/
/-- **In state 1 the balance covers every single deposit.** -/
theorem balance_covers (h : Solvent σ) (refunding : readWord σ.storage phase = 1) (k : Word) :
    readWord σ.storage (deposits.cell k) ≤ σ.selfBalance.val :=
  Int.le_trans (deposits.le_sum _ k) (h (by rw [refunding]; decide))
/-- The callee takes the payment: `State.canPay` but for the funds. -/
def accepts (σ : State RefundEscrow Γ) (k amt : Word) : Bool :=
  match Semantics.lookupBy (sendKey k amt) σ.tx.ext with
  | none | some (.ok _) => true
  | some _ => false
/-- `withdraw` commits exactly when the owner calls, in state 1, the balance covers the entry and
the callee accepts; otherwise it reverts without data. -/
theorem withdraw_ends (σ : State RefundEscrow _) : let p := deposits.entry σ.storage (payee σ)
    Ends σ (Prog.runC withdrawal) (decide (σ.tx.msgSender.val = readWord σ.storage owner) &&
      (decide (readWord σ.storage phase = 1) &&
        (decide (p.val ≤ σ.selfBalance.val) && accepts σ (payee σ) p))) := by
  intro p
  let τ := (σ.withEnv (Δ := [.val .uint]) (payee σ, ())).push (t := .val .uint) p
  obtain ⟨w, hw, e⟩ := evalRoot (σ := σ.withEnv (Δ := [.val .uint]) (payee σ, ()))
    (C := RefundEscrow) (name := "owner") rfl
  obtain ⟨t, ht⟩ := Storage.save_of_find (deposits.find_entry σ.storage (payee σ))
    (.prim ⟨0, rfl⟩)
  have h := evalEq (a := .simple (.env .msgSender rfl)) (ha := rfl) (hq := rfl) rfl hw
  rw [e] at h
  refine Ends.last (Ends.callVoid rfl (Ends.require h (Ends.require phaseIs
    (Ends.seq (o := ⟨τ, List.prefix_refl _⟩) ?_ (Ends.seq
      (o := ⟨τ.withStorage t, List.prefix_refl _⟩) ?_
      (Ends.last (Ends.transfer (σ := τ.withStorage t) (addr := payee σ) (amt := p) rfl rfl)))))))
  · show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  · show (TRes.ofOpt (σ.storage.save (deposits.cell (payee σ)) (.prim ⟨0, rfl⟩)) >>= _) = _
    rw [ht]; rfl
/-- **`withdraw` does not fail for lack of funds**: under the invariant it commits exactly when the
owner calls, in state 1, and the callee accepts the payment. The negations are the three other
causes of failure, and each is a revert without data. -/
theorem withdraw_succeeds_iff {σ : State RefundEscrow _} (h : Solvent σ) :
    ((∃ o, Prog.run σ withdrawal = .ok o) ↔
      σ.tx.msgSender.val = readWord σ.storage owner ∧ readWord σ.storage phase = 1 ∧
        accepts σ (payee σ) (deposits.entry σ.storage (payee σ)) = true) ∧
    ((¬ ∃ o, Prog.run σ withdrawal = .ok o) → Prog.run σ withdrawal = .error .revert) := by
  unfold Prog.run; rw [Prog.runR_eq]
  refine ⟨(withdraw_ends σ).iff.1.trans ?_, (withdraw_ends σ).iff.2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, balance_covers h b _, c⟩⟩

/-! ## With callbacks -/
/-- **The premise on the callee**: `J` says exactly `K` of the state. `→` is what the callee
guarantees when it returns; `←` makes `K` owed when control leaves. -/
def CalleeKeepsState (J : StateInv RefundEscrow) (K : State RefundEscrow [] → Prop) : Prop :=
  ∀ g, J.holds g ↔ K g
/-- `withdraw` keeps the invariant if the callee does (`callee`: used at the transfer, after the
entry is cleared and the payment made). -/
theorem withdraw_keeps_callback {J : StateInv RefundEscrow} (callee : CalleeKeepsState J Solvent)
    {σ : State RefundEscrow _} (h : Solvent σ) : AfterC J σ withdrawal Solvent :=
  (withdraw_steps J σ fun _ p => (callee _).2 (p.solvent h)).mono fun _ => (callee _).1
/-- `beneficiaryWithdraw` ends with any `K` that holds in state 2 and that the callee keeps
(`callee`: used at the transfer), such as `Solvent` or `Closed`. -/
theorem beneficiaryWithdraw_callback {J : StateInv RefundEscrow} {K : State RefundEscrow [] → Prop}
    (callee : CalleeKeepsState J K) (closed : ∀ g, Closed g → K g) (σ : State RefundEscrow _) :
    AfterC J σ sumCall[RefundEscrow]{ beneficiaryWithdraw } K :=
  (beneficiaryWithdraw_steps J σ fun t p e => (callee _).2 (closed (t.withEnv ())
    (show readWord t.storage phase = 2 from e ▸ p))).mono fun _ => (callee _).1

/-! ## Controls -/
def put (s : Storage RefundEscrow) (r : SRef RefundEscrow (.prim .uint)) (v : Word) :
    Storage RefundEscrow := (s.save r (.prim v)).getD s
theorem sum_put_off {s : Storage RefundEscrow} {r v} (h : r.root ≠ "deposits") :
    deposits.sum (put s r v) = deposits.sum s := by
  unfold put; cases e : s.save r (.prim v) with
  | none => rfl
  | some t => exact deposits.frame h e
/-- Owned by `o`, in state `n`, with `5` recorded for `7`. -/
def book (o n : Word) : Storage RefundEscrow :=
  put (put (put (Storage.init RefundEscrow) (deposits.cell ⟨7, rfl⟩) ⟨5, rfl⟩) owner o) phase n
theorem book_sum (o n : Word) : deposits.sum (book o n) = 5 := by
  unfold book; rw [sum_put_off (by decide), sum_put_off (by decide)]
  obtain ⟨t, ht⟩ := Storage.save_of_find
    (deposits.find_entry (Storage.init RefundEscrow) ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)
  have h₀ := deposits.le_sum (Storage.init RefundEscrow) ⟨7, rfl⟩
  have h₁ := (bounds (Storage.init RefundEscrow) (deposits.cell ⟨7, rfl⟩)).1
  have h := deposits.sum_save _ _ _ _ ht; rw [deposits.initial] at h h₀
  unfold put; rw [ht]; refine h.trans ?_; show 0 - _ + (5 : Int) = 5; omega
/-- `1` calls `withdraw(7)` in state 1, the contract at `9` holding `balance`. -/
def refunding (balance : Word) : State RefundEscrow [.oldNet, .old, .val .uint] :=
  { storage := book ⟨1, rfl⟩ ⟨1, rfl⟩, H := [], heap := Heap.empty,
    env := ([], book ⟨1, rfl⟩ ⟨1, rfl⟩, ⟨7, rfl⟩, ()), selfBalance := balance,
    tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩ } }
theorem book_reads : let s := book ⟨1, rfl⟩ ⟨1, rfl⟩
    readWord s phase = 1 ∧ readWord s owner = 1 ∧ readWord s (deposits.cell ⟨7, rfl⟩) = 5 := by
  decide +kernel
/-- **The invariant is needed**: `5` is recorded, the contract holds `3`, and the owner's withdrawal
to a callee that accepts it reverts. -/
theorem withdraw_unpaid : let σ := refunding ⟨3, rfl⟩
    readWord σ.storage phase = 1 ∧ readWord σ.storage (deposits.cell (payee σ)) = 5 ∧
    σ.selfBalance.val = 3 ∧ accepts σ (payee σ) (deposits.entry σ.storage (payee σ)) = true ∧
    ¬ Solvent σ ∧ Prog.run σ withdrawal = .error .revert := by
  refine ⟨book_reads.1, book_reads.2.2, rfl, rfl, fun h => ?_, ?_⟩
  · exact absurd (book_reads.2.2 ▸ balance_covers h book_reads.1 _ : (5 : Int) ≤ 3) (by decide)
  · unfold Prog.run; rw [Prog.runR_eq]; refine (withdraw_ends _).iff.2 fun h => ?_
    have := (withdraw_ends _).iff.1.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact absurd (book_reads.2.2 ▸ this.2.2.1 : (5 : Int) ≤ 3) (by decide)
theorem refunding_solvent : Solvent (refunding ⟨5, rfl⟩) := fun _ => Int.le_of_eq (book_sum _ _)
/-- With `5` held, the same withdrawal commits. -/
theorem withdraw_commits : ∃ o, Prog.run (refunding ⟨5, rfl⟩) withdrawal = .ok o :=
  (withdraw_succeeds_iff refunding_solvent).1.2 ⟨book_reads.2.1.symm, book_reads.1, rfl⟩
/-- The contract at `9` calls its own `deposit(7)` with all it holds, `5`, and gets no credit. -/
def selfCall : State RefundEscrow [.old, .val .uint] :=
  { storage := book ⟨9, rfl⟩ ⟨0, rfl⟩, H := [], heap := Heap.empty,
    env := (book ⟨9, rfl⟩ ⟨0, rfl⟩, ⟨7, rfl⟩, ()), selfBalance := ⟨5, rfl⟩,
    tx := { msgSender := ⟨9, rfl⟩, selfAddress := ⟨9, rfl⟩, msgValue := ⟨5, rfl⟩ } }
/-- Uncredited, `deposit` breaks the invariant. -/ theorem selfCall_breaks : Solvent selfCall ∧
    ∃ o, Prog.run selfCall sumCall[RefundEscrow]{ deposit } = .ok o ∧ ¬ Solvent o.st := by
  have ok : (Prog.run selfCall sumCall[RefundEscrow]{ deposit }).isOk = true := by decide +kernel
  refine ⟨fun _ => Int.le_of_eq (book_sum _ _), ?_⟩
  cases hr : Prog.run selfCall sumCall[RefundEscrow]{ deposit } with
  | error => rw [hr] at ok; cases ok
  | ok o =>
    refine ⟨o, rfl, fun h => ?_⟩
    have : deposits.sum (book ⟨9, rfl⟩ ⟨0, rfl⟩) + 5 ≤ 5 := (deposit_solvent_iff hr).1 h
    rw [book_sum] at this; exact absurd this (by decide)
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @deposit_solvent_iff; have := @deposit_keeps; have := @constructor_establishes
  have := @keeps_world; have := @close_keeps; have := @enableRefunds_keeps; have := @withdraw_paid
  have := @withdraw_keeps; have := @beneficiaryWithdraw_closed; have := @closed_final
  have := @balance_covers; have := @withdraw_succeeds_iff; have := @withdraw_keeps_callback
  have := @beneficiaryWithdraw_callback; have := withdraw_unpaid; have := withdraw_commits
  have := selfCall_breaks; trivial
/-- info: 'Solidity.Examples.SumInvariants.RefundEscrow.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.RefundEscrow
