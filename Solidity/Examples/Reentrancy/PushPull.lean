import Solidity.Calculus.TotalRecursion.Transfer
import Solidity.Examples.Reentrancy.NoLock
import Solidity.Examples.Reentrancy.Locked
import Solidity.Examples.SumInvariants.Withdrawal

/-!
# Refunding the previous leader by a push or by a credit

An auction stores a `leader` and the leader's `bid`; a higher bid replaces both.
Three versions of `bid()` refund the old leader:

* `bidA` pays the old leader, then stores the new one.  The stored bid can fall
  (`bidA_falls`): the callee outbids, and the outer `bid()` overwrites the higher
  bid.  Refuted for callees that call only entries (`bidA_not_nonReentrant`).
* `bidB` stores the new leader, then pays the old one from saved locals.  It never
  stores a lower bid, for every callee that keeps the invariant (`bidB_any`).
* `bidPull` credits the old leader and calls nobody (`bidPull_run`); `withdraw`
  clears the credit, then pays it.

A refused payment makes both push versions revert; it cannot stop a `bidPull` that
is high enough and whose credit does not overflow (`refusal_contrast`).

**"Never falls"** is the ghost flag `fell`, which `bid()` sets where it is about to
store a bid below the stored one.  So the invariant is about the contract's stores:
a callee that lowers `bid` by other means, leaving `fell`, is not excluded.  The
bid before and after one `bid()` would not show the fault: in `bidA_falls` it is 5
at entry, 20 inside the callback and 10 at the end.

**Modelling choices.**  `bid()` bids the caller's earlier deposit, because a
re-entrant call carries no value (`Reentry.Call`) and could not outbid by
`msg.value`.  The versions share one contract; only the pull version uses `credit`.
-/

namespace Solidity.Examples.Reentrancy.PushPull

open Semantics Lifetime MappingSum
open SumInvariants.Withdrawal (word eval_read)
open SumInvariants.Burnable (root_frame)

/-- The auction.  `funds` are deposits not yet bid, `credit` refunds not yet
withdrawn; `fell` is the ghost flag. -/
def Auction : Contract := contract!{
  address leader; uint bid; bool fell;
  mapping(address => uint) funds; mapping(address => uint) credit; }

section Programs
local instance : InContract := ⟨Auction⟩
open scoped Scoped

/-- Push, version A: pay the old leader, then store the new one. -/
def bidA := sol[Auction]{
  uint amount = funds[msg.sender]; require(amount > bid); funds[msg.sender] = 0;
  (bool ok, ) = payable(leader).call{value: bid}(""); require(ok);
  if (amount < bid) { fell = true; }; leader = msg.sender; bid = amount; }
/-- Push, version B: store the new leader, then pay the old one. -/
def bidB := sol[Auction]{
  uint amount = funds[msg.sender]; require(amount > bid); if (amount < bid) { fell = true; };
  address old = leader; uint refund = bid; leader = msg.sender; bid = amount;
  funds[msg.sender] = 0; (bool ok, ) = payable(old).call{value: refund}(""); require(ok); }
/-- Pull: credit the old leader, and call nobody. -/
def bidPull := sol[Auction]{
  uint amount = funds[msg.sender]; require(amount > bid); if (amount < bid) { fell = true; };
  credit[leader] += bid; leader = msg.sender; bid = amount; funds[msg.sender] = 0; }
/-- Pull: clear the caller's credit, then pay it. -/
def withdraw := sol[Auction]{
  uint due = credit[msg.sender]; credit[msg.sender] = 0;
  (bool ok, ) = payable(msg.sender).call{value: due}(""); require(ok); }
/-- Every version takes deposits. -/
def deposit : Prog Auction [] [] := sol[Auction]{ funds[msg.sender] += msg.value; }
/-- No store has lowered the bid. -/
def inv : Invariant Auction := ⟨dl!{ fell == false }, rfl⟩

/-- `fell == false → [ P ] fell == false`: `P` never stores a lower bid. -/
def keeps {Γ : Ctx} (P : Prog Auction [] Γ) : Fml Auction [] :=
  .imp inv.fml (.modal .box P .nil (.eq (.app2 .find (.app0 .storage) (.app0 (.root "fell" rfl)))
    (.app0 (.lit false))))

/-- The caller deposited more than the stored bid, and crediting the old leader
does not overflow. -/
def canBid : Fml Auction [] := dl!{ funds[msg.sender] > bid ∧ credit[leader] + bid
    <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- Reads `amount` and `bid`, and compares them. -/
local macro "walk_compare" : tactic => `(tactic| (
  apply ProvesC.bind (.key .localValueDeclInitDrop) rfl rfl
  apply ProvesC.unfold (.key .binopUnfoldRight) rfl rfl
  apply ProvesC.bind (.key .localValueDeclInitDrop) rfl rfl
  apply ProvesC.update (.key .storageRootReadSelect) rfl
  apply ProvesC.update (.key .binopAssignment) rfl
  apply ProvesC.updIntro))

/-- The walk of `amount = funds[msg.sender]; require(amount > bid)` and the test
`amount < bid`, which is then false. -/
local macro "walk_higher" : tactic => `(tactic| (
  apply ProvesC.fmlValid; apply ProvesC.intro
  apply ProvesC.bind (.key .localValueDeclInitDrop) rfl rfl
  apply ProvesC.update (.key .storageIndexReadMappingFind) rfl
  apply ProvesC.unfold (.key .requireConditionCapture) rfl rfl
  walk_compare; apply ProvesC.split (.key .requireSimple)
  case els =>
    apply ProvesC.done (.key .revertBox) rfl
    exact ProvesC.plain (by sol_prove (steps := 128)) rfl
  apply ProvesC.updIntro; apply ProvesC.updIntro
  apply ProvesC.capture (.key .ifElseUnfold) .ite
  walk_compare; apply ProvesC.split (.key .ifElseSplit)
  · refine ProvesC.closeFalse ?_ rfl; sol_leaf; sol_close))

/-- **`bidB` against every callee that keeps `fell == false`.** -/
theorem bidB_any : ValidM .any (.withCallback inv) (keeps bidB) := validM_any.2 <| by
  unfold keeps bidB
  walk_higher
  sol_derive
  · sol_leaf; sol_close
  · refine .closeHolds (fun σ => ?_) rfl
    refine Hyps.wrap_valid (H := .havoc _) (φ := .imp (Fml.closedAt inv.fml) (.imp _ _)) rfl ?_ σ
    intro τ h _
    exact holds_exit_closed (I := inv.fml) (by rfl)
      (Upd.afterT.of_lands h (Upd.lands_drop_nil (Thin.nilTo _) τ))
      (.pop .capture _ (.seq .nil .nil)) (by rfl) τ rfl
  · refine .closeFalse ?_; sol_leaf; sol_close

/-- **`bidPull` against every callee** (it calls none, `bidPull_run`). -/
theorem bidPull_any : ValidM .any (.withCallback inv) (keeps bidPull) := validM_any.2 <| by
  unfold keeps bidPull
  walk_higher
  sol_derive
  all_goals sol_auto

/-- `withdraw` against every callee that keeps `fell == false`. -/
theorem withdraw_any : ValidM .any (.withCallback inv) (keeps withdraw) := validM_any.2 <| by
  unfold keeps withdraw; sol_prove; all_goals sol_leaf
  all_goals sol_close

/-- `deposit` calls nobody. -/
theorem deposit_any : ValidM .any (.withCallback inv) (keeps deposit) :=
  validM_any.2 fun σ => (holdsC_iff_holds _ rfl σ).2 <| (show ⊨ᶠ keeps deposit by
    unfold keeps deposit; sol_prove; all_goals sol_leaf
    all_goals sol_close) σ

/-- `canBid → ⟨ bidPull ⟩ leader == msg.sender`: from `canBid`, `bidPull` completes. -/
theorem pullCompletes : ⊨ᶠ (.imp canBid (.modal .diamond bidPull .nil
    (.eq (.app2 .find (.app0 .storage) (.app0 (.root "leader" rfl))) (.app0 (.env .msgSender)))) :
    Fml Auction []) := by
  unfold canBid bidPull; sol_prove; all_goals sol_leaf
  all_goals sol_close

end Programs
variable {M : CallerModel Auction} {J : StateInv Auction}

/-! ## `bidPull` never gives control away -/
/-- **`bidPull` hands control to nobody**: whoever may call back, its only run is
the one without callbacks. -/
theorem bidPull_run (σ : State Auction []) {o : COut Auction σ.H _} :
    ExecPM M J σ bidPull o ↔ o = .ofRes (Prog.run σ bidPull) := by
  have run {o} (h : ExecPM M J σ bidPull o) : o = .ofRes (Prog.run σ bidPull) :=
    ExecP.eq_run (ExecPM.toExecP h) (by cases J.pay <;> rfl)
  refine ⟨run, fun e => e ▸ ?_⟩
  exact (Prog.execM_run M J bidPull σ).elim id fun h => run h ▸ h

/-- From `canBid`, `bidPull` completes at every state, so also where the old
leader refuses payments. -/
theorem bidPull_completes (σ : State Auction []) (h : holds σ canBid) :
    ∃ o, ExecPM M J σ bidPull (.ok o) := by
  have u : TotalRecursion.Unbounded bidPull bidPull := by
    unfold bidPull
    repeat first | exact .nil | refine .own rfl ?_ | refine .ite ?_ ?_ ?_
  obtain ⟨o, hr, _⟩ := u.returns (pullCompletes σ h)
  exact ⟨o, (bidPull_run σ).2 (by rw [hr]; rfl)⟩

/-! ## A refused payment -/
/-- Every run of `P` from `σ` reverts, whatever the callee does. -/
def Reverts (M : CallerModel Auction) (J : StateInv Auction) {Γ Γ' : Ctx} (σ : State Auction Γ)
    (P : Prog Auction Γ Γ') : Prop := ∀ o, ExecPM M J σ P o → o = .halt .revert

attribute [local semireducible] Path.append Path.index
section Refusal
variable {Γ Γ₁ Γ' : Ctx} {σ : State Auction Γ}

/-- A statement that calls nobody back reverts, or leads to a rest that does. -/
theorem Reverts.step {s : Stmt Auction Γ Γ₁} {P : Prog Auction Γ₁ Γ'}
    (hf : s.callsBack J.pay = false) (h : s.run σ = .error .revert ∨
      ∃ o₁, s.run σ = .ok o₁ ∧ Reverts M J o₁.st P) : Reverts M J σ (.cons s P) := by
  intro o ho
  cases ho with
  | cons hs hr =>
    have := ExecS.eq_run (ExecSM.toExecS hs) hf
    rcases h with h | ⟨_, h, hP⟩ <;> rw [h] at this <;> cases this
    rw [hP _ hr]; rfl
  | halt hs | violated hs =>
    have := ExecS.eq_run (ExecSM.toExecS hs) hf
    rcases h with h | ⟨_, h, _⟩ <;> rw [h] at this <;> cases this <;> rfl

/-- A refused or unfunded payment has one run: `ok` is `false`, and nothing is booked. -/
theorem Reverts.refused {pv : Idx Γ (.val .bool)} {r a : Val Auction Γ .uint} {full : Bool}
    {P : Prog Auction Γ Γ'} {addr amt : PrimTy.uint.Denote} (hr : r.evalT σ = .ok addr)
    (ha : a.evalT σ = .ok amt) (hc : σ.canPay addr amt = false)
    (hP : Reverts M J (σ.setLocal pv (false : Bool)) P) :
    Reverts M J σ (.cons (.send pv r a full) P) := by
  have ht : TRun.transfer r a σ = .error .revert := by
    unfold TRun.transfer; rw [hr, ha]
    show (if σ.canPay addr amt then _ else _) = _; rw [hc]; rfl
  have hs : TRun.send pv r a σ = .ok ⟨σ.setLocal pv (false : Bool), List.prefix_refl _⟩ := by
    unfold TRun.send; rw [hr, ha]
    show Except.ok (sendT σ pv addr amt) = _
    unfold sendT; generalize σ.canPay addr amt = acc at hc ⊢; subst hc; rfl
  have one {o} (h : ExecSM M J σ (.send pv r a full) o) :
      o = .ok ⟨σ.setLocal pv (false : Bool), List.prefix_refl _⟩ := by
    cases h with
    | det _ => show COut.ofRes (TRun.send pv r a σ) = _; rw [hs]; rfl
    | sendHalt _ h => rw [hs] at h; cases h
    | sendRefused => rfl
    | sendFailed _ h | sendViolated _ h | sendResume _ h => exact nomatch ht.symm.trans h
  intro o ho
  cases ho with
  | cons hs hr' => cases one hs; rw [hP _ hr']; rfl
  | halt hs | violated hs => cases one hs

/-- The slots `bid()` reads. -/
abbrev leaderR : SRef Auction (.prim .uint) := SRef.ofRoot "leader" rfl
abbrev fundsR (k : PrimTy.uint.Denote) : SRef Auction (.prim .uint) :=
  (MapSlot.mk (C := Auction) "funds" rfl).cell k
abbrev bidR : SRef Auction (.prim .uint) := SRef.ofRoot "bid" rfl

theorem Reverts.decl {l : Loc Auction Γ (.prim .uint)} {x : Var} (p : SRef Auction (.prim .uint))
    {P : Prog Auction (.val .uint :: Γ) Γ'}
    (h : Reverts M J (σ.push (t := .val .uint) (word σ.storage p)) P)
    (hl : l.resolveT σ = .ok p := by rfl) (hp : p.path.total = true := by rfl) :
    Reverts M J σ (.cons (.declLocal .uint x (some (.read l))) P) := by
  refine .step rfl (.inr ⟨⟨_, List.prefix_refl _⟩, ?_, h⟩)
  show ((Val.read l).evalT σ >>= _) = _
  rw [eval_read hl hp]; rfl

theorem Reverts.write {q : PrimTy} {l : Loc Auction Γ (.prim q)} {e : Simple Auction Γ q}
    (p : SRef Auction (.prim q)) {P : Prog Auction Γ Γ'}
    (h : ∀ t, σ.storage.save p (.prim (e.evalT σ)) = some t → Reverts M J (σ.withStorage t) P)
    (hl : l.resolveT σ = .ok p := by rfl) (hp : p.path.total = true := by rfl) :
    Reverts M J σ (.cons (.assign l (.val (.simple e))) P) := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (σ.storage.find_ne_none_total p hp)
  obtain ⟨t, ht⟩ := Storage.save_of_find hw (.prim (e.evalT σ))
  refine .step rfl (.inr ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, h t ht⟩)
  show (l.resolveT σ >>= fun r => TRes.ofOpt (σ.storage.save r (.prim (e.evalT σ))) >>= _) = _
  rw [hl]
  show (TRes.ofOpt (σ.storage.save p (.prim (e.evalT σ))) >>= _) = _
  rw [ht]; rfl

theorem Reverts.require {c : Val Auction Γ .bool} {b : Bool} {P : Prog Auction Γ Γ'}
    (hc : c.evalT σ = .ok b) (h : b = true → Reverts M J σ P) :
    Reverts M J σ (.cons (.require c) P) := by
  have hr : (Stmt.require c).run σ = if b then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
    show (c.evalT σ >>= _) = _
    rw [hc]; cases b <;> rfl
  cases b with
  | true => exact .step rfl (.inr ⟨_, hr, h rfl⟩)
  | false => exact .step rfl (.inl hr)
/-- **Whatever made the payment fail**, a refusal or a revert after calling back
(`ExecSM.sendFailed`), `ok` is `false` and `require(ok)` reverts. -/
theorem Reverts.unpaid {P : Prog Auction (.val .bool :: Γ) Γ'} (τ : State Auction _) : Reverts M J
    (τ.setLocal .here (false : Bool)) (.cons (.require (.simple (.local .here))) P) :=
  .require (b := false) rfl nofun
end Refusal

/-- `amount > bid` reads the caller's deposit and the bid. -/
theorem higher (σ : State Auction []) :
    (Val.binop (C := Auction) .gt rfl rfl (.simple (.local .here)) (.read (.root "bid" rfl))).evalT
      (σ.push (t := .val .uint) (word σ.storage (fundsR σ.tx.msgSender))) =
    .ok (decide ((word σ.storage bidR).1 < (word σ.storage (fundsR σ.tx.msgSender)).1)) := by
  show (do let a ← _; let b ← (Val.read _).evalT _; _) = _
  rw [eval_read (p := bidR) rfl rfl]; rfl

/-- The old leader refuses the refund, or the contract cannot fund it. -/
abbrev Refused (σ : State Auction []) : Prop :=
  σ.canPay (word σ.storage leaderR) (word σ.storage bidR) = false

/-- **`bidA` reverts if the old leader refuses the refund**, whoever may call back. -/
theorem bidA_refused (σ : State Auction []) (hc : Refused σ) : Reverts M J σ bidA := by
  refine .decl (fundsR σ.tx.msgSender) (.require (higher σ) fun _ =>
    .write (fundsR σ.tx.msgSender) fun t ht => .step rfl <| .inr <| .intro _ <| .intro rfl
      (.refused (eval_read rfl rfl) (eval_read rfl rfl) ?_ (.unpaid _)))
  show State.canPay _ (word t leaderR) (word t bidR) = false
  have frame (p) (ne : "funds" ≠ p.root) : word t p = word σ.storage p :=
    Subtype.ext (root_frame ne ht)
  rw [frame leaderR (by decide), frame bidR (by decide)]
  exact hc

/-- **`bidB` reverts if the old leader refuses the refund**, whoever may call back. -/
theorem bidB_refused (σ : State Auction []) (hc : Refused σ) : Reverts M J σ bidB := by
  refine .decl (fundsR σ.tx.msgSender) (.require (higher σ) fun hb =>
    .step rfl (.inr ⟨⟨_, List.prefix_refl _⟩, (?_ : _ = Except.ok _), ?_⟩))
  · have hf : decide ((word σ.storage (fundsR σ.tx.msgSender)).1 < (word σ.storage bidR).1)
        = false := decide_eq_false (by have := of_decide_eq_true hb; omega)
    show (do let b ← (do let a ← _; let b ← (Val.read _).evalT _; _); _) = _
    rw [eval_read (p := bidR) rfl rfl]
    show (if decide ((word σ.storage (fundsR σ.tx.msgSender)).1 < (word σ.storage bidR).1) = true
      then _ else _) = _
    rw [hf]; rfl
  · exact .decl leaderR (.decl bidR (.write leaderR fun _ _ => .write bidR fun _ _ =>
      .write (fundsR σ.tx.msgSender) fun _ _ => .step rfl <| .inr <| .intro _ <| .intro rfl
        (.refused rfl rfl hc (.unpaid _))))

/-- **One refusing leader blocks both push versions and not the pull version.** -/
theorem refusal_contrast (σ : State Auction []) (hc : Refused σ) (hb : holds σ canBid) :
    Reverts M J σ bidA ∧ Reverts M J σ bidB ∧ ∃ o, ExecPM M J σ bidPull (.ok o) :=
  ⟨bidA_refused σ hc, bidB_refused σ hc, bidPull_completes σ hb⟩

/-! ## Version A lets the stored bid fall -/
/-- Leader, bid, flag and deposits; nobody has a credit. -/
def aSt (l b : Nat) (d : Bool) (f : SMap .uint .uint) : Storage Auction :=
  .cons (.prim (uintOfNat l)) (.cons (.prim (uintOfNat b)) (.cons (.prim d)
    (.cons (.map f (.prim (uintOfNat 0))) (.cons (.map .nil (.prim (uintOfNat 0))) .nil))))
/-- The auction at address 9 with storage `s`, called by `sender`. -/
def atSt (s : Storage Auction) (net : Ledger) (sb : PrimTy.uint.Denote) (sender : Nat) :
    State Auction [] :=
  { storage := s, H := [], heap := Heap.empty, env := (), net, selfBalance := sb,
    tx := { msgSender := uintOfNat sender, selfAddress := uintOfNat 9 } }
/-- The deposits of bidders 2 and 3. -/
abbrev funds2 (a b : Nat) : SMap .uint .uint :=
  .cons (uintOfNat 2) (.prim (uintOfNat a)) (.cons (uintOfNat 3) (.prim (uintOfNat b)) .nil)
/-- Leader 1 leads with 5; bidder 2 deposited 10 and bidder 3 deposited 20. -/
def start : State Auction [] := atSt (aSt 1 5 false (funds2 10 20)) [] (uintOfNat 100) 2
/-- Bidder 3 re-enters `bid()` while the outer `bid()` pays leader 1 its 5. -/
def inner : State Auction [] :=
  atSt (aSt 1 5 false (funds2 0 20)) [(uintOfNat 1, -5)] (uintOfNat 95) 3
/-- After the payment: `amount` and `ok` are the locals. -/
def paid (σ : State Auction []) (amount : Nat) : State Auction [.val .bool, .val .uint] :=
  (σ.push (t := .val .uint) (uintOfNat amount)).push (t := .val .bool) true
/-- A body whose locals end with the call. -/
def entry {Γ : Ctx} (P : Prog Auction [] Γ) : Prog Auction [] [] := .cons (.block P) .nil

inductive PushEntry where | bid | deposit
inductive PullEntry where | bid | withdraw | deposit
/-- The entries of a push version whose `bid()` is `P`.  The contract has no lock;
`marked` and `held` are parameters, so that `Guards` can be asked of any lock. -/
def push {Γ : Ctx} (P : Prog Auction [] Γ) (marked : PushEntry → Bool)
    (held : Storage Auction → Prop) : Reentry Auction :=
  { Entry := PushEntry, guarded := marked, held
    body := fun | .bid => entry P | .deposit => deposit }

/-- The entries of the pull version. -/
def pull (marked : PullEntry → Bool) (held : Storage Auction → Prop) : Reentry Auction :=
  { Entry := PullEntry, guarded := marked, held
    body := fun | .bid => entry bidPull | .withdraw => entry withdraw | .deposit => deposit }

/-- `P` has a run from `σ` that ends with storage `s`. -/
def RunsTo (M : CallerModel Auction) (J : StateInv Auction) {Γ Γ' : Ctx} (σ : State Auction Γ)
    (P : Prog Auction Γ Γ') (s : Storage Auction) : Prop :=
  ∃ o, ExecPM M J σ P (.ok o) ∧ o.st.storage = s

theorem RunsTo.cons {Γ Γ₁ Γ' : Ctx} {σ : State Auction Γ} {s : Stmt Auction Γ Γ₁}
    {P : Prog Auction Γ₁ Γ'} {t : Storage Auction} (o₁ : Out Auction σ.H Γ₁)
    (h : ExecSM M J σ s (.ok o₁)) (hP : RunsTo M J o₁.st P t) : RunsTo M J σ (.cons s P) t :=
  let ⟨_, hr, ht⟩ := hP; ⟨_, .cons h hr, ht⟩

/-- A closed equation, by evaluation. -/
local macro "eval%" : term => `(by with_unfolding_all rfl)

/-- One statement that calls nobody back, run by evaluation. -/
local macro "run_step" : tactic =>
  `(tactic| (apply RunsTo.cons; · exact NoLock.execOfRun rfl eval%))

/-- `fell == false` implies `I`: a callee that keeps `inv` keeps `I`. -/
def Covers (I : Invariant Auction) : Prop := ∀ g : State Auction [], holds g inv.fml → holds g I.fml
variable {I : Invariant Auction} {held : Storage Auction → Prop}

/-- The re-entrant `bid()` of bidder 3 completes: the stored bid is 20. -/
theorem inner_runA (hI : Covers I) :
    RunsTo .any (I.fml.stateInv true) inner bidA (aSt 3 20 false (funds2 0 0)) := by
  iterate 4 run_step
  refine .cons _ (.sendResume (st := aSt 1 5 false (funds2 0 0)) (sb := uintOfNat 90)
    (nt := [(uintOfNat 1, -10)]) rfl eval% (hI _ eval%) (hI _ eval%) trivial) ?_
  with_unfolding_all
    change RunsTo _ _ (paid (atSt (aSt 1 5 false (funds2 0 0)) [(uintOfNat 1, -10)]
      (uintOfNat 90) 3) 20) _ _
  run_step
  refine .cons _ (.iteElse eval% .nil) ?_
  iterate 2 run_step
  exact ⟨_, .nil, rfl⟩

/-- **The stored bid falls.**  Bidder 2 bids 10; leader 1, being paid, has
bidder 3 bid 20 (`inner_runA`); then the outer `bid()` stores 10 over 20. -/
theorem bidA_falls (hI : Covers I) :
    RunsTo (.nonReentrant (push bidA (fun _ => false) held)) (I.fml.stateInv true) start bidA
      (aSt 2 10 true (funds2 0 0)) := by
  obtain ⟨⟨⟨st, H, heap, env, net, sb, tx⟩, e⟩, ho, hs⟩ := inner_runA hI
  subst hs
  iterate 4 run_step
  refine .cons _ (.sendResume (st := aSt 3 20 false (funds2 0 0)) (nt := net) (sb := sb) rfl eval%
    (hI _ eval%) (hI _ eval%) (.tail (.refl _) ⟨.bid, .inl rfl, inner.tx, _, rfl, rfl,
      by with_unfolding_all exact ExecPM.toExecP (.cons (.block rfl ho) .nil), rfl⟩)) ?_
  with_unfolding_all
    change RunsTo _ _ (paid (atSt (aSt 3 20 false (funds2 0 0)) net sb 2) 10) _ _
  run_step
  refine .cons _ (.iteThen eval%
    (.cons (NoLock.execOfRun rfl eval%) .nil)) ?_
  iterate 2 run_step
  exact ⟨_, .nil, rfl⟩

/-- **`bidA` refuted where callees may call only the contract's entries**, for
every invariant that `fell == false` implies: `inv` itself, and `.top`. -/
theorem bidA_not_nonReentrant (hI : Covers I) :
    ¬ ValidM (.nonReentrant (push bidA (fun _ => false) held)) (.withCallback I) (keeps bidA) := by
  intro h
  obtain ⟨⟨⟨st, H, heap, env, net, sb, tx⟩, e⟩, ho, hs⟩ := bidA_falls hI (held := held)
  subst hs
  have E := h start eval% _ ho _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at E
  revert E
  with_unfolding_all exact fun h => nomatch h

/-! ## `Reentry.Guards`

As written no entry is guarded, so `Guards` holds for each version and says
nothing.  It fails once `bid()` is marked as guarded by a lock held at `inner`,
where `bid()` completes.  Only `bidA` itself exposes `inner` to a callee. -/

/-- **As written, every version satisfies `Guards`, vacuously.** -/
theorem push_guards {Γ : Ctx} (P : Prog Auction [] Γ) : (push P (fun _ => false) held).Guards J :=
  nofun
theorem pull_guards : (pull (fun _ => false) held).Guards J := nofun

/-- A guarded entry that completes while the lock is held refutes `Guards`. -/
theorem not_guards {R : Reentry Auction} {f : R.Entry} {Γ : Ctx} {P : Prog Auction [] Γ}
    (hb : R.body f = entry P) (hf : R.guarded f = true) (hh : R.held inner.storage)
    (hr : ∃ o, ExecP J inner P (.ok o)) : ¬ R.Guards J := by
  suffices h : ∃ o, ExecP J inner (R.body f) (.ok o) from fun hG => let ⟨o, h⟩ := h
    hG f hf inner (inner.havoc o.st.storage o.st.net o.st.selfBalance) hh
      ⟨inner.tx, o, rfl, rfl, h, rfl⟩
  rw [hb]
  obtain ⟨o, hr⟩ := hr
  cases hc : Prog.callsBack J.pay P with
  | true => exact ⟨_, .cons (.block hc hr) .nil⟩
  | false =>
    have e := ExecP.eq_run hr hc
    cases hP : Prog.run inner P with
    | error e' => rw [hP] at e; cases e
    | ok o' =>
      have hs : (Stmt.block P).run inner = .ok (o'.drop P.ext) := by
        show Except.map (Out.drop P.ext) (Prog.run inner P) = _
        rw [hP]; rfl
      have R := ExecP.of_run (J := J) (τ := inner) (P := entry P)
        (show (Prog.callsBack J.pay P || false) = false by rw [hc]; rfl)
      rw [entry, Prog.run_cons_ok hs] at R
      exact ⟨_, R⟩

/-- **`bidA` is not guarded by any lock held at `inner`.** -/
theorem bidA_not_guards (hI : Covers I) {marked : PushEntry → Bool} (hm : marked .bid = true)
    (hh : held inner.storage) : ¬ (push bidA marked held).Guards (I.fml.stateInv true) :=
  not_guards (f := .bid) rfl hm hh (let ⟨o, h, _⟩ := inner_runA hI; ⟨o, h.toExecP⟩)

theorem inner_runB (hI : Covers I) :
    RunsTo .any (I.fml.stateInv true) inner bidB (aSt 3 20 false (funds2 0 0)) := by
  iterate 2 run_step
  refine .cons _ (.iteElse eval% .nil) ?_
  iterate 5 run_step
  with_unfolding_all change RunsTo _ _ (((((atSt (aSt 3 20 false (funds2 0 0)) [(uintOfNat 1, -5)]
    (uintOfNat 95) 3).push (t := .val .uint) (uintOfNat 20)).push (t := .val .uint)
    (uintOfNat 1)).push (t := .val .uint) (uintOfNat 5))) _ _
  run_step
  refine .cons _ (.sendResume (st := aSt 3 20 false (funds2 0 0)) (sb := uintOfNat 90)
    (nt := [(uintOfNat 1, -10)]) rfl eval% (hI _ eval%) (hI _ eval%) trivial) ?_
  run_step
  exact ⟨_, .nil, eval%⟩

/-- **Nor is `bidB`.** -/
theorem bidB_not_guards (hI : Covers I) {marked : PushEntry → Bool} (hm : marked .bid = true)
    (hh : held inner.storage) : ¬ (push bidB marked held).Guards (I.fml.stateInv true) :=
  not_guards (f := .bid) rfl hm hh (let ⟨o, h, _⟩ := inner_runB hI; ⟨o, h.toExecP⟩)

/-- **Nor is `bidPull`.** -/
theorem bidPull_not_guards {marked : PullEntry → Bool} (hm : marked .bid = true)
    (hh : held inner.storage) : ¬ (pull marked held).Guards J :=
  have ⟨o, h⟩ := bidPull_completes (M := .any) inner ⟨eval%, eval%⟩
  not_guards (f := .bid) rfl hm hh ⟨o, h.toExecP⟩

/-- `refusal_contrast` is not empty: at `inner`, leader 1 refuses the 5. -/
theorem refusal_witness : ∃ σ : State Auction [], Refused σ ∧ holds σ canBid :=
  ⟨{ inner with tx := { inner.tx with
    ext := [(sendKey (uintOfNat 1) (uintOfNat 5), .error [])] } }, eval%, eval%, eval%⟩

/-- info: 'Solidity.Examples.Reentrancy.PushPull.bidA_not_nonReentrant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bidA_not_nonReentrant
/-- info: 'Solidity.Examples.Reentrancy.PushPull.bidB_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bidB_any
/-- info: 'Solidity.Examples.Reentrancy.PushPull.bidPull_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bidPull_any
/-- info: 'Solidity.Examples.Reentrancy.PushPull.withdraw_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_any
/-- info: 'Solidity.Examples.Reentrancy.PushPull.refusal_contrast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refusal_contrast
/-- info: 'Solidity.Examples.Reentrancy.PushPull.bidA_not_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bidA_not_guards
/-- info: 'Solidity.Examples.Reentrancy.PushPull.bidB_not_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bidB_not_guards
/-- info: 'Solidity.Examples.Reentrancy.PushPull.bidPull_not_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bidPull_not_guards

end Solidity.Examples.Reentrancy.PushPull
