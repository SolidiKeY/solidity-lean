import Solidity.Examples.SumInvariants.Accounting
import Solidity.Examples.BenchmarkCorpus.Refutations.WrappedEther
import Solidity.Semantics.Callback
import Solidity.Calculus.Sum.Syntax

/-!
# Wrapped Ether under `sum(balanceOf) == totalSupply`

`Benchmark/Defi/WrappedEther.lean` refutes the specifications of `deposit` and
`withdraw` over arbitrary typed stores and says that the missing global
invariant is what rules the counterexamples out. This module proves that
claim, with `conserved` as a visible hypothesis:
* `initially`, `deposit_keeps`, `withdraw_keeps`: the invariant holds of the
  initial storage and both calls keep it;
* `deposit_no_wrap`, `withdraw_no_wrap`: neither unchecked update wraps;
* `deposit_run`, `withdraw_run`: every successful run meets every `ensures`
  clause; `deposit_meets`, `withdraw_meets`: so the existing obligations hold
  in each state whose storage satisfies the invariant;
* `refuted_store_not_conserved`: the refuting stores do not satisfy it.

**These are not proofs of the obligations.** `⊢ deposit_obligation` and
`⊢ withdraw_obligation` have no such hypothesis and stay refuted
(`deposit_refuted`, `withdraw_refuted`). The formula language has no sum, so
the hypothesis is a Lean proposition about the entry storage.

**The storage across `withdraw`'s payment.** The obligations are read by
`holds`, over the plain run (`Prog.run`). There `msg.sender.transfer(amount)`
is `TRun.transfer`: it needs the funds and the callee's acceptance and then
only books the payment (`State.pay`: balance and ledger). The callee runs no
code, so the storage is unchanged and the theorems above need no premise about
it. Only the callback semantics (`ExecP`, not used by the obligations) lets the
callee replace storage, ledger and balance, by any that keep the invariant (that
the callee keeps it is an assumption of `ExecP`). `withdraw_callback` covers it:
the invariant holds when the payment leaves, so also at the end; the clauses
take the premise `Undisturbed`, used there and nowhere else.

The first two namespaces are not specific to this contract.
-/

namespace Solidity.MappingSum.Runs
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ}

/-- Read a property of every successful run off its continuation steps. -/
theorem runs {p : Prog C Γ Δ} {Q : State C Δ → Prop} (h : After σ p.runC Q)
    {o : Out C σ.H Δ} (hr : Prog.run σ p = .ok o) : Q o.st := by
  unfold Prog.run at hr; rw [Prog.runR_eq] at hr; exact h o hr
/-- Enter a call, keeping its argument values and everything the body leaves. -/
theorem invokeAt {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ a, args.evalT σ = .ok a → After (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ x : σ.H <+: u.H, Q (u.withEnv (ret.leaveT (TEnv.wk x Γ σ.env)
        (TEnv.take rs (TEnv.drop ext u.env))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨u, hu, he⟩ := tbind_ok_inv hr; cases he; exact h a ha u hu _
/-- A successful `transfer` was funded and accepted, and only pays. -/
theorem paid {r a : Val C Γ .uint} {R : State C Γ → Prop}
    (h : ∀ w v, r.evalT σ = .ok w → a.evalT σ = .ok v → σ.canPay w v = true →
      R (σ.pay w v.1)) : After σ (TRun.transfer r a) R := by
  intro o hr; obtain ⟨w, hw, hr⟩ := tbind_ok_inv hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  split at hr
  · cases hr; exact h w v hw hv ‹_›
  · cases hr
/-- A stored word read by a term, at the value the sum library reads. -/
theorem eval_find {st : Tm C Γ .st} {l : Tm C Γ (.path (.prim .uint))} {s : Storage C}
    {p : SRef C (.prim .uint)} (hs : st.eval σ = some s) (hl : l.eval σ = some p)
    (hd : (s.find p).isSome) :
    ∃ v : Word, (Tm.app2 .find st l).eval σ = some v ∧ v.val = readWord s p := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hd; cases x with | prim v => ?_
  refine ⟨v, ?_, by unfold readWord; rw [hx]⟩
  show ((st.eval σ).bind fun a => (l.eval σ).bind fun b =>
    (a.find b).bind fun v => some v.view) = _
  rw [hs, hl]; dsimp only [Option.bind]; rw [hx]; rfl

section Clauses
variable {st st' : Tm C Γ .st} {l : Tm C Γ (.path (.prim .uint))} {y : Tm C Γ (.val .uint)}
  {s s' : Storage C} {p : SRef C (.prim .uint)} {w : Word}

local macro "read_clause " op:term : tactic => `(tactic|
  (have hd := ‹∀ s : Storage _, (s.find p).isSome›
   obtain ⟨u, hu, eu⟩ := eval_find ‹st.eval σ = _› ‹l.eval σ = _› (hd s)
   obtain ⟨v, hv, ev⟩ := eval_find ‹st'.eval σ = _› ‹l.eval σ = _› (hd s')
   refine (holds_eq_of_eval (y := u) hu ?_).mpr rfl
   show (Tm.eval σ (.app2 .find st' l)).bind (fun a => binopT $op rfl a (y.eval σ)) = _
   rw [hv, ‹y.eval σ = _›]
   refine (congrArg PrimTy.uint.ofInt? (?_ : _ = u.val)).trans (dif_pos u.property)
   rw [eu, ‹readWord s p = _›, ← ev]))
/-- A clause `find(st, l) = find(st', l) + y` holds where the integers agree. -/
theorem holds_read_add (_ : st.eval σ = some s) (_ : st'.eval σ = some s')
    (_ : l.eval σ = some p) (_ : ∀ s : Storage C, (s.find p).isSome) (_ : y.eval σ = some w)
    (_ : readWord s p = readWord s' p + w.val) :
    holds σ (.eq (.app2 .find st l) (.app2 (.binop .add rfl) (.app2 .find st' l) y)) := by
  read_clause .add
/-- A clause `find(st, l) = find(st', l) - y` holds where the integers agree. -/
theorem holds_read_sub (_ : st.eval σ = some s) (_ : st'.eval σ = some s')
    (_ : l.eval σ = some p) (_ : ∀ s : Storage C, (s.find p).isSome) (_ : y.eval σ = some w)
    (_ : readWord s p = readWord s' p - w.val) :
    holds σ (.eq (.app2 .find st l) (.app2 (.binop .sub rfl) (.app2 .find st' l) y)) := by
  read_clause .sub
end Clauses
/-- A box over a program with no `assert` holds where every successful run meets the post. -/
theorem box_of_runs {p : Prog C Γ Δ} {φ : Fml C Δ} (hp : p.asserts = false)
    (h : ∀ o, Prog.run σ p = .ok o → holds o.st φ) : holds σ (.modal .box p .nil φ) := by
  have hn := Prog.run_noPanic p hp σ
  show Modality.box.afterRunTR (holds · φ) (Prog.runFrames σ p .nil)
  unfold Prog.runFrames
  cases hr : Prog.run σ p with
  | ok o => exact ⟨h o hr, nofun⟩
  | error e => rw [hr] at hn; exact ⟨trivial, fun e' => hn (by cases e'; rfl)⟩
/-- The ledger entry `net(w)`, zero where the ledger has none. -/
def netAt (σ : State C Γ) (w : Word) : Int := (Semantics.lookupBy w σ.net).getD 0
/-- What a payment does to the receiver's ledger entry: a self-payment nothing. -/
theorem net_pay (w : Word) (n : Int) :
    netAt (σ.pay w n) w = if w = σ.tx.selfAddress then netAt σ w else netAt σ w - n := by
  unfold netAt State.pay
  by_cases h : w = σ.tx.selfAddress
  · rw [if_pos h]; dsimp only; rw [if_pos (congrArg Subtype.val h)]
  · rw [if_neg h]; dsimp only
    rw [if_neg (fun e => h (Subtype.ext e)), Semantics.lookupBy_setBy_self, Option.getD_some]
/-! ### Runs in which the receiver of a payment may call back -/
/-- `Q` where a run with callbacks ends normally; it may halt, but it never leaves the
contract with the invariant broken. -/
def Safely {H : HTy} (Q : State C Γ → Prop) : COut C H Γ → Prop
  | .ok u => Q u.st
  | .halt _ => True
  | .violated => False
/-- `After` for the runs with callbacks that keep `J` (`ExecP`). -/
def AfterC (J : StateInv C) (σ : State C Γ) (p : Prog C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∀ o, ExecP J σ p o → Safely Q o

namespace AfterC
variable {J : StateInv C} {Ξ : Ctx} {Q : State C Δ → Prop}
theorem nil {Q : State C Γ → Prop} (h : Q σ) : AfterC J σ .nil Q := by
  intro o hr; cases hr; exact h
/-- Sequence a statement, given what each of its callback runs does. -/
theorem cons {s : Stmt C Γ Ξ} {p : Prog C Ξ Δ}
    (h : ∀ o, ExecS J σ s o → Safely (fun t => AfterC J t p Q) o) :
    AfterC J σ (.cons s p) Q := by
  intro o hr; cases hr with
  | halt _ => trivial
  | violated hs => exact h _ hs
  | @cons _ _ _ _ _ _ a b hs hp =>
    have hb := h _ hs _ hp
    cases b <;> exact hb
/-- A statement that hands control to nobody runs as it does without callbacks. -/
theorem det {s : Stmt C Γ Ξ} {p : Prog C Ξ Δ} (hf : s.callsBack J.pay = false)
    (h : After σ s.runC fun t => AfterC J t p Q) : AfterC J σ (.cons s p) Q := by
  refine cons fun o hs => ?_
  rw [Stmt.eq_run J s hf hs]
  have hr : s.run σ = s.runC σ := congrFun (Stmt.runR_eq s) σ
  rw [hr]; revert h; unfold After
  cases s.runC σ with
  | ok u => exact fun h => h u rfl
  | error e => exact fun _ => trivial
/-- A payment leaves with `J` kept and resumes in any storage, ledger and balance that keep `J`. -/
theorem pays {r a : Val C Γ .uint} {p : Prog C Γ Δ} (hp : J.pay = true)
    (h : After σ (TRun.transfer r a) fun t => J.at t ∧
      ∀ st nt sb, J.at (t.havoc st nt sb) → AfterC J (t.havoc st nt sb) p Q) :
    AfterC J σ (.cons (.transfer r a) p) Q := by
  refine cons fun o hs => ?_
  cases hs with
  | det hf => exact absurd (hf.symm.trans hp) nofun
  | transferHalt _ _ => trivial
  | transferViolated _ ht hj => exact hj (h _ ht).1
  | transferResume _ ht _ hj => exact (h _ ht).2 _ _ _ hj
/-- `invokeAt` for the runs with callbacks. -/
theorem call {f : Name} {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {p : Prog C Ξ Δ}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ x : σ.H <+: u.H, AfterC J (u.withEnv (ret.leaveT (TEnv.wk x Γ σ.env)
        (TEnv.take rs (TEnv.drop body.ext u.env)))) p Q) (hf : body.callsBack J.pay = true) :
    AfterC J σ (.cons (.call f args ret body) p) Q := by
  refine cons fun o hs => ?_
  cases hs with
  | det h' => exact absurd (h'.symm.trans hf) nofun
  | callArgs _ => trivial
  | @callBody _ _ _ _ _ _ _ _ _ _ a u ha hb =>
    have hu := h a ha u hb
    cases u with
    | ok u => exact hu _
    | halt _ => trivial
    | violated => exact hu
end AfterC
/-- Two successful steps are a successful sequence. -/
theorem seq_ok {Ξ : Ctx} {P : TStep C Γ Δ} {P' : TStep C Δ Ξ} {a : Out C σ.H Δ}
    {b : Out C a.st.H Ξ} (ha : P σ = .ok a) (hb : P' a.st = .ok b) :
    TRun.seq P P' σ = .ok (a.cat b) := by
  unfold TRun.seq; rw [ha]; dsimp only; rw [hb]; rfl
/-- A successful callee body is a successful call. -/
theorem call_ok {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {a} (ha : args.evalT σ = .ok a)
    {o} (hb : body (ret.enterT (σ.withEnv a)).st = .ok o) :
    TRun.call args ret ext body σ = .ok (TRun.callLeave ret ext σ _ o) := by
  rw [TRun.call_eq, ha]; show TRun.callFrom ret ext body σ _ = _
  rw [TRun.callFrom_eq, hb]; rfl
end Solidity.MappingSum.Runs

namespace Solidity.Examples.SumInvariants.Accounting
open MappingSum
variable {C : Contract} {hm : C.rootType "balanceOf" = some MapTy}
  {hp : C.rootType "totalSupply" = some (.prim .uint)} {s t u : Storage C} {k v w a : Word}
attribute [local irreducible] bsum
/-- Under `conserved` every balance is at most the supply. -/
theorem balance_le_supply (hi : conserved hm hp s) (k : Word) :
    readWord s ((balances hm).cell k) ≤ readWord s (supply hp) :=
  Int.le_trans ((balances hm).le_sum s k) (Int.le_of_eq hi)
/-- Where the checked supply increase fits, so does the unchecked credit. -/
theorem credit_fits (hi : conserved hm hp s) (k : Word)
    (h : readWord s (supply hp) + a.val < Semantics.uintBound) :
    0 ≤ readWord s ((balances hm).cell k) + a.val ∧
    readWord s ((balances hm).cell k) + a.val < Semantics.uintBound := by
  have := balance_le_supply hi k; have := bounds s ((balances hm).cell k)
  have := PrimTy.uint_nonneg a; omega
/-- Where the checked debit fits, so does the unchecked supply decrease. -/
theorem burn_fits (hi : conserved hm hp s) (k : Word)
    (h : 0 ≤ readWord s ((balances hm).cell k) - a.val) :
    0 ≤ readWord s (supply hp) - a.val ∧
    readWord s (supply hp) - a.val < Semantics.uintBound := by
  have := balance_le_supply hi k; have := bounds s (supply hp)
  have := PrimTy.uint_nonneg a; omega
/-- Supply up checked, then a balance up unchecked: conserved and exact. -/
theorem mint_exact (hi : conserved hm hp s)
    (hc : compoundT .add .uint (readWord s (supply hp)) a.val = some v)
    (hs : s.save (supply hp) (.prim v) = some t)
    (hw : compoundT .addW .uint (readWord t ((balances hm).cell k)) a.val = some w)
    (hu : t.save ((balances hm).cell k) (.prim w) = some u) :
    conserved hm hp u ∧
    readWord u ((balances hm).cell k) = readWord s ((balances hm).cell k) + a.val ∧
    readWord u (supply hp) = readWord s (supply hp) + a.val := by
  have hb : readWord t ((balances hm).cell k) = readWord s ((balances hm).cell k) :=
    read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs
  have hv := checked (x := readWord s (supply hp) + a.val) hc
  have hx := checked (x := (readWord t ((balances hm).cell k) + a.val) % Semantics.uintBound) hw
  have fits := credit_fits hi k (a := a) (by have := word_bounds v; omega)
  rw [hb, Int.emod_eq_of_lt fits.1 fits.2] at hx
  refine ⟨credit (mintSupply hi hc hs) (Or.inr rfl) hw hu, (read_save hu).trans hx, ?_⟩
  rw [read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hu, read_save hs, hv]
/-- A balance down checked, then the supply down unchecked: conserved and exact. -/
theorem burn_exact (hi : conserved hm hp s)
    (hc : compoundT .sub .uint (readWord s ((balances hm).cell k)) a.val = some v)
    (hs : s.save ((balances hm).cell k) (.prim v) = some t)
    (hw : compoundT .subW .uint (readWord t (supply hp)) a.val = some w)
    (hu : t.save (supply hp) (.prim w) = some u) :
    conserved hm hp u ∧
    readWord u ((balances hm).cell k) = readWord s ((balances hm).cell k) - a.val ∧
    readWord u (supply hp) = readWord s (supply hp) - a.val := by
  have hb : readWord t (supply hp) = readWord s (supply hp) :=
    read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs
  have hv := checked (x := readWord s ((balances hm).cell k) - a.val) hc
  have hx := checked (x := (readWord t (supply hp) - a.val) % Semantics.uintBound) hw
  have fits := burn_fits hi k (a := a) (by have := word_bounds v; omega)
  rw [hb, Int.emod_eq_of_lt fits.1 fits.2] at hx
  refine ⟨burn (debit hi hc hs) hw hu, ?_, (read_save hu).trans hx⟩
  rw [read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hu, read_save hs, hv]
end Solidity.Examples.SumInvariants.Accounting

namespace Solidity.Examples.SumInvariants.WrappedEther
open Operations Accounting MappingSum MappingSum.Runs Solidity.Examples.Benchmark.Defi.WrappedEther
/-- `sum(balanceOf) == totalSupply`. -/
abbrev wethInv : Storage WrappedEther → Prop := conserved (C := WrappedEther) rfl rfl
/-- `balanceOf[k]`. -/
abbrev balance (s : Storage WrappedEther) (k : Word) : Int := readWord s ((balances rfl).cell k)
/-- `totalSupply`. -/
abbrev total (s : Storage WrappedEther) : Int := readWord s (supply rfl)
/-- The call of `deposit`'s obligation; its local is the snapshot `old`. -/
abbrev depositCall := sumCall[WrappedEther]{ deposit }
/-- The call of `withdraw`'s obligation; its locals are `oldNet`, `old` and `amount`. -/
abbrev withdrawCall := sumCall[WrappedEther]{ withdraw }

/-! ## Neither unchecked update wraps -/
/-- `unchecked { balanceOf[msg.sender] += msg.value; }` does not wrap once
`totalSupply += msg.value` passed its check (`s` is the entry store; the first
write leaves this balance as it was, `mint_exact`). -/
theorem deposit_no_wrap {s : Storage WrappedEther} (hi : wethInv s) (k v : Word)
    (h : total s + v.val < Semantics.uintBound) :
    0 ≤ balance s k + v.val ∧ balance s k + v.val < Semantics.uintBound := credit_fits hi k h
/-- `unchecked { totalSupply -= amount; }` does not wrap once
`balanceOf[msg.sender] -= amount` passed its check (`burn_exact`, likewise). -/
theorem withdraw_no_wrap {s : Storage WrappedEther} (hi : wethInv s) (k v : Word)
    (h : 0 ≤ balance s k - v.val) :
    0 ≤ total s - v.val ∧ total s - v.val < Semantics.uintBound := burn_fits hi k h

/-! ## Every successful run -/
/-- What `deposit` leaves in `t` from `σ`: the invariant, its two `ensures`
clauses, and the transaction and the snapshot as they were. -/
structure Deposited (σ t : State WrappedEther [.old]) : Prop where
  inv : wethInv t.storage
  balance : balance t.storage σ.tx.msgSender =
    balance σ.storage σ.tx.msgSender + σ.tx.msgValue.val
  supply : total t.storage = total σ.storage + σ.tx.msgValue.val
  tx : t.tx = σ.tx
  old : t.env.1 = σ.env.1
/-- What `withdraw(amount)` leaves in `t` from `σ` (`amount` is `σ.env.2.2.1`):
the invariant, its four `ensures` clauses, and the transaction and the locals
as they were. -/
structure Withdrew (σ t : State WrappedEther [.oldNet, .old, .val .uint]) : Prop where
  inv : wethInv t.storage
  balance : balance t.storage σ.tx.msgSender =
    balance σ.storage σ.tx.msgSender - σ.env.2.2.1.val
  supply : total t.storage = total σ.storage - σ.env.2.2.1.val
  net : σ.tx.msgSender ≠ σ.tx.selfAddress →
    netAt t σ.tx.msgSender = netAt σ σ.tx.msgSender - σ.env.2.2.1.val
  netSelf : σ.tx.msgSender = σ.tx.selfAddress →
    netAt t σ.tx.msgSender = netAt σ σ.tx.msgSender
  tx : t.tx = σ.tx
  locals : t.env.1 = σ.env.1 ∧ t.env.2.1 = σ.env.2.1 ∧ t.env.2.2.1 = σ.env.2.2.1
/-- From a conserved entry storage every successful `deposit()` meets its clauses. -/
theorem deposit_run {σ : State WrappedEther [.old]} {o} (hi : wethInv σ.storage)
    (hr : Prog.run σ depositCall = .ok o) : Deposited σ o.st := by
  refine runs (Q := Deposited σ) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply invokeAt; intro a ha
  apply seq; apply rootOp; intro v t hc hs
  apply seq; refine wrapping (op := .addW) resolve (Or.inl rfl) ?_
  intro w u hw hu; apply MappingSum.done; intro x; apply MappingSum.done
  obtain ⟨h1, h2, h3⟩ := mint_exact hi hc hs hw hu
  exact ⟨h1, h2, h3, rfl, rfl⟩
/-- From a conserved entry storage every successful `withdraw(amount)` meets its clauses. -/
theorem withdraw_run {σ : State WrappedEther [.oldNet, .old, .val .uint]} {o}
    (hi : wethInv σ.storage) (hr : Prog.run σ withdrawCall = .ok o) : Withdrew σ o.st := by
  refine runs (Q := Withdrew σ) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply invokeAt; intro a ha; cases ha
  apply seq; apply mapOp; intro v t hc hs
  apply seq; refine wrapping (op := .subW) (p := .ofRoot "totalSupply" rfl) rfl (Or.inr rfl) ?_
  intro w u hw hu
  apply seq; apply paid; intro r n hr hn hp; cases hr; cases hn
  apply MappingSum.done; intro x; apply MappingSum.done
  obtain ⟨h1, h2, h3⟩ := burn_exact hi hc hs hw hu
  exact ⟨h1, h2, h3, fun h => (net_pay _ _).trans (if_neg h),
    fun h => (net_pay _ _).trans (if_pos h), rfl, rfl, rfl, rfl⟩

/-! ## The invariant from deployment on -/
/-- The initial storage satisfies the invariant. -/
theorem initially : wethInv (Storage.init WrappedEther) := initial
/-- `deposit` keeps the invariant. -/
theorem deposit_keeps : Keeps wethInv sumCall[WrappedEther]{ deposit } :=
  fun _ _ hi hr => (deposit_run hi hr).inv
/-- `withdraw` keeps the invariant. -/
theorem withdraw_keeps : Keeps wethInv sumCall[WrappedEther]{ withdraw } :=
  fun _ _ hi hr => (withdraw_run hi hr).inv

/-! ## The existing obligations, in a conserved state -/

attribute [local semireducible] Path.append Path.index
/-- The formula of `deposit_obligation`, clause for clause, is true in every
state whose storage is conserved. `hi` is an extra hypothesis: without it the
formula is refuted (`deposit_refuted`). -/
theorem deposit_meets {σ : State WrappedEther []} (hi : wethInv σ.storage) :
    holds σ deposit_obligation := by
  unfold deposit_obligation
  intro hpre
  show Upd.afterT _ _ _ _
  unfold Upd.afterT
  split
  · exact .inl trivial
  intro τ hL
  rename_i g hg
  have hold : some σ.storage = some τ.env.1 := hL.2.2 .here
  obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp (show Option.bind _ _ = some g from hg)
  cases hb
  have hs : τ.storage = σ.storage := congrArg State.storage hL.2.1
  refine box_of_runs rfl fun o hr => ?_
  have hd := deposit_run (hs ▸ hi) hr
  have hold' : o.st.env.1 = σ.storage := hd.old.trans (Option.some.inj hold).symm
  have htx := hd.tx
  refine ⟨holds_read_add (p := (balances rfl).cell o.st.tx.msgSender) rfl rfl rfl
    (fun s => (balances rfl).total s _) rfl ?_, holds_read_add (p := supply rfl) rfl rfl rfl
    (fun _ => rfl) rfl ?_⟩
  · show balance _ _ = balance o.st.env.1 _ + o.st.tx.msgValue.val
    rw [hold', htx, ← hs]; exact hd.balance
  · show total _ = total o.st.env.1 + o.st.tx.msgValue.val
    rw [hold', htx, ← hs]; exact hd.supply
/-- The formula of `withdraw_obligation`, clause for clause, is true in every
state whose storage is conserved. `hi` is an extra hypothesis: without it the
formula is refuted (`withdraw_refuted`). -/
theorem withdraw_meets {σ : State WrappedEther []} (hi : wethInv σ.storage) :
    holds σ withdraw_obligation := by
  unfold withdraw_obligation
  intro amount _
  show Upd.afterT _ _ _ _
  unfold Upd.afterT
  split
  · exact .inl trivial
  intro τ hL
  rename_i g hg
  have hold : some σ.storage = some τ.env.2.1 := hL.2.2 (.there .here)
  have hnet : some σ.net = some τ.env.1 := hL.2.2 .here
  cases hg
  have hs : τ.storage = σ.storage := congrArg State.storage hL.2.1
  have hn : τ.net = σ.net := congrArg State.net hL.2.1
  refine box_of_runs rfl fun o hr => ?_
  have hd := withdraw_run (hs ▸ hi) hr
  obtain ⟨e1, e2, e3⟩ := hd.locals
  have hold' : o.st.env.2.1 = τ.storage := e2.trans ((Option.some.inj hold).symm.trans hs.symm)
  have hnet' : o.st.env.1 = τ.net := e1.trans ((Option.some.inj hnet).symm.trans hn.symm)
  have htx := hd.tx
  refine ⟨holds_read_sub (p := (balances rfl).cell o.st.tx.msgSender) rfl rfl rfl
    (fun s => (balances rfl).total s _) rfl ?_, holds_read_sub (p := supply rfl) rfl rfl rfl
    (fun _ => rfl) rfl ?_, fun h => ?_, fun h => ?_⟩
  · show balance _ _ = balance o.st.env.2.1 _ - o.st.env.2.2.1.val
    rw [hold', htx, e3]; exact hd.balance
  · show total _ = total o.st.env.2.1 - o.st.env.2.2.1.val
    rw [hold', e3]; exact hd.supply
  · refine congrArg some (decide_eq_true ?_)
    show netAt o.st o.st.tx.msgSender = (Semantics.lookupBy o.st.tx.msgSender o.st.env.1).getD 0
      - o.st.env.2.2.1.val
    rw [hnet', htx, e3]; exact hd.net fun e => h (by rw [← htx] at e; exact congrArg some e)
  · refine congrArg some (decide_eq_true ?_)
    show netAt o.st o.st.tx.msgSender = (Semantics.lookupBy o.st.tx.msgSender o.st.env.1).getD 0
    rw [hnet', htx]; exact hd.netSelf (by rw [← htx]; exact Option.some.inj h)

/-! ## The payment, where the receiver may call back -/
/-- The callee of `withdraw`'s payment may call back and keeps the invariant. -/
abbrev callee : StateInv WrappedEther := ⟨fun τ => wethInv τ.storage, true⟩
/-- The premise on a callback: between the payment (`p`) and the end (`t`) the
callee left the supply and the entries of `w` in `balanceOf` and in the ledger
as they were. -/
structure Undisturbed (p t : State WrappedEther [.oldNet, .old, .val .uint]) (w : Word) : Prop where
  balance : balance t.storage w = balance p.storage w
  supply : total t.storage = total p.storage
  net : netAt t w = netAt p w
/-- `withdraw` where the payment calls back. The invariant holds when the payment
leaves; `ExecP` assumes that the callee keeps it, so it holds at the end. The run
ends where the plain run `o` does, up to storage, ledger and balance; the clauses
follow if the callee left what they read `Undisturbed`. That premise is used only
here; that the clauses fail without it is not proved. -/
theorem withdraw_callback {σ : State WrappedEther [.oldNet, .old, .val .uint]}
    (hi : wethInv σ.storage) : AfterC callee σ withdrawCall fun t => wethInv t.storage ∧
      ∃ o, Prog.run σ withdrawCall = .ok o ∧ (∃ st nt sb, t = o.st.havoc st nt sb) ∧
        (Undisturbed o.st t σ.tx.msgSender → Withdrew σ t) := by
  apply AfterC.call (hf := rfl); intro a ha
  apply AfterC.det rfl; intro o₁ h₁
  apply AfterC.det rfl; intro o₂ h₂
  apply AfterC.pays rfl; intro o₃ h₃
  have hb := seq_ok h₁ (seq_ok h₂ (seq_ok h₃
    (rfl : TRun.nil o₃.st = .ok ⟨o₃.st, List.prefix_refl _⟩)))
  have x := (o₁.ext.trans o₂.ext).trans o₃.ext
  obtain ⟨o, hr, ho⟩ : ∃ o, Prog.run σ withdrawCall = .ok o ∧
      o.st = o₃.st.withEnv (TEnv.wk x _ σ.env) := by
    unfold Prog.run; rw [Prog.runR_eq]
    exact ⟨_, seq_ok (call_ok ha hb) rfl, rfl⟩
  have hw := withdraw_run hi hr
  refine ⟨show wethInv o₃.st.storage from (congrArg State.storage ho) ▸ hw.inv,
    fun st nt sb hj => ?_⟩
  apply AfterC.nil; intro _; apply AfterC.nil
  exact ⟨hj, o, hr, ⟨st, nt, sb, by rw [ho]; rfl⟩, fun hq => ⟨hj, hq.balance.trans hw.balance,
    hq.supply.trans hw.supply, fun h => hq.net.trans (hw.net h),
    fun h => hq.net.trans (hw.netSelf h), (congrArg State.tx ho).symm.trans hw.tx, rfl, rfl, rfl⟩⟩

/-! ## The existing counterexamples -/
open Lean Elab Term in
/-- The counterexample store, private to the module that is named. -/
local elab "storeOf% " m:ident : term => return mkConst (mkPrivateNameCore m.getId
  `Solidity.Examples.Benchmark.Defi.WrappedEther.inconsistentStore)
/-- The store of the port's refuting runs, one account credited `b` at supply zero. -/
abbrev refutedStore : Nat → Storage WrappedEther :=
  storeOf% Solidity.Examples.Benchmark.Defi.WrappedEther
/-- `deposit_refuted` and `withdraw_refuted` use the same store. -/
example : refutedStore = storeOf% Solidity.Examples.BenchmarkCorpus.Refutations.WrappedEther := rfl
/-- A refuting store with any credit is not conserved: its balance exceeds its supply. -/
theorem refuted_store_not_conserved {b : Nat} (h0 : 0 < b) (hb : b < 2 ^ 256) :
    ¬ wethInv (refutedStore b) := by
  intro hi
  have h : balance _ _ ≤ total _ := balance_le_supply hi (uintOfNat 1)
  have e₁ : balance (refutedStore b) (uintOfNat 1) = (uintOfNat b).val := by
    show (match (SVal.map (.cons (uintOfNat 1) (.prim (uintOfNat b)) .nil)
      (.prim (uintOfNat 0)) : SVal MapTy).find (.key (uintOfNat 1) .nil) with
      | some (.prim v) => v.val | none => 0) = _
    rw [SVal.find_key, SMap.toList_cons]; simp only [Semantics.lookupBy, if_true]; rfl
  have e₂ : total (refutedStore b) = 0 := uintOfNat_val (n := 0) (by decide)
  rw [e₁, e₂, uintOfNat_val hb] at h; omega
/-- The stores of `deposit_refuted` and of `withdraw_refuted`. -/
theorem counterexamples_not_conserved :
    ¬ wethInv (refutedStore (2 ^ 256 - 1)) ∧ ¬ wethInv (refutedStore 1) :=
  ⟨refuted_store_not_conserved (by decide) (by decide),
    refuted_store_not_conserved (by decide) (by decide)⟩
/-- The results on plain runs together: the invariant holds at deployment and is
kept, the formulas of both obligations are true in every conserved state, and the stores
that refute the obligations are not conserved. -/
theorem wrapped_ether_sum_invariant :
    (wethInv (Storage.init WrappedEther) ∧ Keeps wethInv sumCall[WrappedEther]{ deposit } ∧
      Keeps wethInv sumCall[WrappedEther]{ withdraw }) ∧
    (∀ σ : State WrappedEther [], wethInv σ.storage →
      holds σ deposit_obligation ∧ holds σ withdraw_obligation) ∧
    ¬ wethInv (refutedStore (2 ^ 256 - 1)) ∧ ¬ wethInv (refutedStore 1) :=
  ⟨⟨initially, deposit_keeps, withdraw_keeps⟩,
    fun _ hi => ⟨deposit_meets hi, withdraw_meets hi⟩, counterexamples_not_conserved⟩
/-- info: 'Solidity.Examples.SumInvariants.WrappedEther.wrapped_ether_sum_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrapped_ether_sum_invariant
/-- info: 'Solidity.Examples.SumInvariants.WrappedEther.withdraw_callback' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_callback
end Solidity.Examples.SumInvariants.WrappedEther
