import Solidity.Calculus.CallPatterns.Sound
import Solidity.Calculus.CloseFrame
import Solidity.Semantics.Lifetime
import Solidity.Tools.Run
import Solidity.Calculus.Surface

/-!
# Reading a token balance and sending all of it

A client of `Solidity.Goals.externalCallPatterns`: `sweep(to)` reads the
contract's own token balance with the `balanceOf` pattern, sends that amount
with the SafeERC20 `transfer` pattern and adds it to `swept`.

* The result, by the deterministic run, in which the token does not call
  back: `sweep_outcome` and, as a transaction with its rollback, `sweep_step`,
  both without a premise. `sweep_safe` reads the run as SafeERC20's under
  `standardERC20`, which the goal's second clause shows the transfer needs.
* The token balance is `0` after a sweep that returned, under the link and the
  accounting premise: `sweep_empties`. **The ledger and the link are
  assumptions about the token, not state of the model.** The semantics keeps
  no token state: `TokenLedger` is a ghost, and nothing ties it to the word
  `balanceOf` returns. `Linked` states that tie, for the ledger the transfer
  starts from; it is a hypothesis, since no `ProtocolAssumption` key names it.
* `underreport_keeps`: a token answers less than its ledger, a sweep leaves some.
* `self_sweep`: a sweep to the contract itself. The accounting premise of
  `sweep_empties` is false there (`self_not_accounting`); when the sweep
  returns, under the link, the accounting of a self-move and no fee, the balance
  stays and `swept` grows by it.
* `empties_denied`: denying the premise `sweep_empties` lists refuses it.
-/

namespace Solidity.Examples.CallPatternClients.Sweep

open Solidity.CallPatterns Semantics

/-- The contract; the token's address is stored. The space in `.transfer (` keeps
it an external call: `.transfer(` is the payment statement's token. -/
def Sweeper : Contract := contract!{
  uint token;
  uint swept;
  function sweep(address to) {
    uint t = token;
    uint amount;
    try I(t).balanceOf(address(this)) returns (uint b) { amount = b; } catch { revert(); }
    try I(t).transfer (to, amount) returns (bool ok) { require(ok); } catch { revert(); }
    swept += amount;
  }
}

/-- `sweep`'s locals, innermost first: `amount`, `t`, `to`. -/
abbrev Locals : Ctx := [.val .uint, .val .uint, .val .uint]

def tokenRef : SRef Sweeper (.prim .uint) := .ofRoot "token" rfl
def sweptRef : SRef Sweeper (.prim .uint) := .ofRoot "swept" rfl

/-- A root's word. -/
def readRef (st : Storage Sweeper) (r : SRef Sweeper (.prim .uint)) : Word :=
  ((st.find r).getD (SVal.dflt _)).view

/-- `t.balanceOf(address(this))`, into `amount`. -/
def balance : BalanceOf Sweeper Locals := ⟨.local (.there .here), .env .selfAddress rfl, .here⟩
/-- `t.safeTransfer(to, amount)`. -/
def send : SafeCall Sweeper Locals :=
  ⟨.local (.there .here), .transfer (.local (.there (.there .here))) (.local .here)⟩

/-- What `sweep` runs once its locals are declared. -/
def rest : Prog Sweeper Locals Locals :=
  .cons balance.stmt (.cons send.stmt
    (.cons (.opAssign .add rfl rfl (.root "swept" rfl) (.simple (.local .here))) .nil))

/-- `sweep`'s body, its two calls the goal's patterns. -/
def body : Prog Sweeper [.val .uint] Locals :=
  .cons (.declLocal .uint (.user "t") (some (.read (.root "token" rfl))))
    (.cons (.declLocal .uint (.user "amount") none) rest)

/-- `sweep(to);`. -/
def sweep (to : Word) : Prog Sweeper [] [] :=
  .cons (.call "sweep" (Args.nil.snoc .uint (.user "to") (.simple (.lit to.1 to.2))) .none body) .nil

section
local instance : InContract := ⟨Sweeper⟩
open scoped Scoped
/-- `sweep(5);` as the source elaborates. -/
def source : Prog Sweeper [] [] := sol{ sweep(5); }
/-- The same call with another argument. -/
def withArg (to : Word) : {Γ : Ctx} → Prog Sweeper [] Γ → Prog Sweeper [] Γ
  | _, .cons (.call (ps := [.val .uint]) f _ ret b) P =>
    .cons (.call f (Args.nil.snoc .uint (.user "to") (.simple (.lit to.1 to.2))) ret b) P
  | _, P => P

/-- The elaborated source runs as the program over the patterns. -/
theorem source_run (to : Word) : (withArg to source).runR = (sweep to).runR := rfl
end

/-- The callee's frame after its declarations: `t` read, `amount` zero. -/
def entered (to : Word) (σ : State Sweeper []) : State Sweeper Locals :=
  ((σ.withEnv (Δ := [.val .uint]) (to, ())).push (t := .val .uint) (readRef σ.storage tokenRef)).push
    (t := .val .uint) (PrimTy.dflt .uint)

/-- `swept += w`, reverting on overflow. -/
def raise (σ : State Sweeper []) (w : Word) : TRes (Out Sweeper σ.H []) := do
  let v ← TRes.ofOpt (compoundT .add .uint (readRef σ.storage sweptRef).1 w.1)
  let st ← TRes.ofOpt (σ.storage.save sweptRef (.prim v))
  pure ⟨σ.withStorage st, List.prefix_refl _⟩

/-- The word `balanceOf` returns, when the call returns one. -/
def wordRead : Option ExtResult → Option Word
  | some (.ok (w :: _)) => some w
  | _ => none

/-- The word this sweep reads as its balance. -/
def balanceRead (to : Word) (σ : State Sweeper []) : Option Word :=
  wordRead (balance.outcome (entered to σ))

/-- The frame the transfer runs in: `amount` is the word read. -/
def sending (to : Word) (σ : State Sweeper []) (w : Word) : State Sweeper Locals :=
  (entered to σ).setLocal .here w

/-- A sweep's specification, by what its transfer accepts. -/
def sweepBy (accepts : Option ExtResult → Bool) (to : Word) (σ : State Sweeper []) :
    TRes (Out Sweeper σ.H []) :=
  match balanceRead to σ with
  | some w => if accepts (send.outcome (sending to σ w)) then raise σ w else .error .revert
  | none => .error .revert

variable (to : Word) (σ : State Sweeper [])

theorem find_root (st : Storage Sweeper) (r : SRef Sweeper (.prim .uint))
    (h : r.path.total = true) : st.find r = some (.prim (readRef st r)) := by
  obtain ⟨⟨v⟩, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st r h)
  rw [readRef, hv]
  rfl

theorem save_root (st : Storage Sweeper) (r : SRef Sweeper (.prim .uint))
    (h : r.path.total = true) (v : Word) : ∃ st', st.save r (.prim v) = some st' :=
  Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total st r h (.prim v))

/-- The call declares its locals, runs `rest` and drops them. -/
theorem sweep_run : (sweep to).runR σ =
    (rest.runR (entered to σ)).map fun o => ⟨o.st.withEnv (Δ := []) (), o.ext⟩ := by
  have hdecl : TRun.declLocal .uint (some (.read (.root "token" rfl)))
      (σ.withEnv (Δ := [.val .uint]) (to, ())) =
      .ok ⟨(σ.withEnv (Δ := [.val .uint]) (to, ())).push (t := .val .uint)
        (readRef σ.storage tokenRef), List.prefix_refl _⟩ := by
    show (do let v ← (do let v ← TRes.ofOpt (σ.storage.find tokenRef); pure v.view); _) = _
    rw [find_root σ.storage tokenRef rfl]; rfl
  have hcall : TRun.call (Args.nil.snoc .uint (.user "to") (.simple (.lit to.1 to.2))) .none
      body.ext body.runR σ =
      (rest.runR (entered to σ)).map fun o => ⟨o.st.withEnv (Δ := []) (), o.ext⟩ := by
    show Except.bind (TRun.seq (TRun.declLocal .uint (some (.read (.root "token" rfl))))
      (TRun.seq (TRun.declLocal .uint none) rest.runR) (σ.withEnv (Δ := [.val .uint]) (to, ()))) _ = _
    unfold TRun.seq
    rw [hdecl]
    show Except.bind (Except.map _ (Except.map _ (rest.runR (entered to σ)))) _ = _
    cases rest.runR (entered to σ) <;> rfl
  show TRun.seq (TRun.call _ .none body.ext body.runR) TRun.nil σ = _
  unfold TRun.seq
  rw [hcall]
  cases rest.runR (entered to σ) <;> rfl

/-- The run by the call specifications, the transfer's by what it `accepts`. -/
theorem run_by (accepts : Option ExtResult → Bool) (sent : ∀ w, balanceRead to σ = some w →
      send.stmt.runR (sending to σ w) = send.resultBy accepts (sending to σ w)) :
    (sweep to).runR σ = sweepBy accepts to σ := by
  obtain ⟨-, -, -, read, -⟩ := externalCallPatterns_sound
  rw [sweep_run]
  show Except.map _ (TRun.seq balance.stmt.runR (TRun.seq send.stmt.runR (TRun.seq
    (fun s => opStoreT s .add sweptRef (TEnv.get .here s.env)) TRun.nil)) (entered to σ)) = _
  rw [funext (read _ _ balance)]
  unfold TRun.seq BalanceOf.result sweepBy
  unfold balanceRead at sent ⊢
  revert sent
  rcases balance.outcome (entered to σ) with _ | ((_ | ⟨w, ws⟩) | _ | _ | _) <;> intro sent <;>
    try rfl
  dsimp only [wordRead]
  rw [show send.stmt.runR ((entered to σ).setLocal balance.into w) = _ from sent w rfl]
  unfold SafeCall.resultBy
  cases accepts (send.outcome (sending to σ w))
  · rfl
  rw [if_pos rfl, if_pos rfl]
  unfold raise
  dsimp only
  have hs : opStoreT (sending to σ w) .add sweptRef (TEnv.get .here (sending to σ w).env) = (do
      let v ← TRes.ofOpt (compoundT .add .uint (readRef σ.storage sweptRef).1 w.1)
      let st ← TRes.ofOpt (σ.storage.save sweptRef (.prim v))
      pure ⟨(sending to σ w).withStorage st, List.prefix_refl _⟩) := by
    show (do let old ← TRes.ofOpt (σ.storage.find sweptRef); _) = _
    rw [find_root σ.storage sweptRef rfl]
    rfl
  rw [hs]
  cases compoundT .add .uint (readRef σ.storage sweptRef).1 w.1 with
  | none => rfl
  | some v =>
    obtain ⟨st, hst⟩ := save_root σ.storage sweptRef rfl v
    simp only [TRes.ofOpt, bind, Except.bind, hst]
    rfl

/-- What a returning sweep did: its transfer of the word read was accepted, and
`swept` is raised by that word, nothing else of the state changed. -/
structure Swept (to : Word) (σ : State Sweeper []) (w : Word) (τ : State Sweeper []) : Prop where
  read : balanceRead to σ = some w
  sent : strictAccepts (send.outcome (sending to σ w)) = true
  raised : (readRef τ.storage sweptRef).1 = (readRef σ.storage sweptRef).1 + w.1
  token : readRef τ.storage tokenRef = readRef σ.storage tokenRef
  frame : τ = σ.withStorage τ.storage

theorem roots_diverge : Theory.diverges sweptRef.labels tokenRef.labels = true ∧
    Theory.diverges tokenRef.labels sweptRef.labels = true := by
  simp [sweptRef, tokenRef, SRef.labels, SRef.ofRoot, Theory.diverges]

/-- **The result, without callbacks.** A sweep returns, the word read sent
and added to `swept`, or it reverts. The modelled run needs no protocol premise. -/
theorem sweep_outcome : ProtocolProof [] ((∃ o w, (sweep to).runR σ = .ok o ∧ Swept to σ w o.st) ∨
    (sweep to).runR σ = .error .revert) := by
  intro _
  rw [run_by to σ strictAccepts fun w _ => send.run _]
  unfold sweepBy
  cases hr : balanceRead to σ with
  | none => exact .inr rfl
  | some w =>
    dsimp only
    cases ha : strictAccepts (send.outcome (sending to σ w))
    · exact .inr rfl
    rw [if_pos rfl]
    unfold raise
    cases hv : compoundT .add .uint (readRef σ.storage sweptRef).1 w.1 with
    | none => exact .inr rfl
    | some v =>
      obtain ⟨st, hst⟩ := save_root σ.storage sweptRef rfl v
      refine .inl ⟨⟨σ.withStorage st, List.prefix_refl _⟩, w, ?_, hr, ha, ?_, ?_, rfl⟩
      · simp only [TRes.ofOpt, bind, Except.bind, hst]; rfl
      · show (readRef st sweptRef).1 = _
        rw [readRef, Storage.find_save_same hst]
        simp only [compoundT, BinOp.arithInt, Option.bind_some, PrimTy.ofInt?] at hv
        split at hv <;> cases hv
        rfl
      · show readRef st tokenRef = _
        rw [readRef, Storage.find_save_frame roots_diverge.1 hst]; rfl

/-- `sweep(to);` as the one entry call of a contract's lifetime. -/
def lifetime : Lifetime.System Sweeper Unit Word := { deploy := fun _ => .nil, call := sweep }

/-- The same as a transaction (`Lifetime.Step`): `swept` raised by the word
read, or a rollback, which changes nothing but the time. -/
theorem sweep_step (s t : Lifetime.World Sweeper) (tx : TTx) :
    ProtocolProof [] (Lifetime.Step lifetime s (.call to tx) t →
      (∃ w, Swept to { s.observe with tx } w { t.observe with tx }) ∨ t = s.atTime tx.timestamp) := by
  intro _ step
  cases step with
  | rollback => exact .inr rfl
  | commit _ _ run =>
    have zero : tx.msgValue.1 = 0 := by
      refine Decidable.byContradiction fun h => ?_
      simp [Lifetime.System.run, lifetime, h] at run
    obtain ⟨σ, o, entered, ran, rfl⟩ := Lifetime.System.run_ok run
    rw [s.enter_zero tx zero] at entered
    cases entered
    rcases sweep_outcome to { s.observe with tx } nofun with ⟨o', w, h, swept⟩ | h <;>
      cases (show (sweep to).runR { s.observe with tx } = .ok o from ran).symm.trans h
    refine .inl ⟨w, ?_⟩
    rw [show ({ (Lifetime.World.ofState o.st).observe with tx } : State Sweeper []) = o.st by
      rw [swept.frame]
      simp only [Lifetime.World.observe, Lifetime.World.ofState,
        Storage.resetTransient_none (C := Sweeper) _ rfl]
      rfl]
    exact swept

/-- `standardERC20` for the transfer: it does not succeed with empty data. -/
def sweepPremises : List ProtocolPremise :=
  [⟨.standardERC20, ∀ w, balanceRead to σ = some w → send.StandardReturn (sending to σ w)⟩]

/-- The sweep with SafeERC20's own acceptance. -/
abbrev safeSweep := sweepBy safeAccepts to σ

/-- Under `standardERC20` the modelled run is SafeERC20's. -/
theorem sweep_safe :
    ProtocolProof (sweepPremises to σ) ((sweep to).runR σ = safeSweep to σ) := by
  intro premises
  have standard := premises _ (List.Mem.head _)
  obtain ⟨safe, -⟩ := externalCallPatterns_sound
  exact run_by to σ safeAccepts fun w hw =>
    safe _ _ send _ (List.forall_mem_singleton.2 (standard w hw))

/-! ## The token balance -/

/-- This contract's address, a ledger key. -/
abbrev self (σ : State Sweeper []) : Nat := σ.tx.selfAddress.1.toNat

variable (pre post : TokenLedger) (credit : Nat)

/-- The movement the sweep's transfer names (`SafeCall.move`), on a ghost ledger;
of amount `0` when no word is read, where the sweep reverts. -/
def sweepMove : TokenMove :=
  (send.move (sending to σ ((balanceRead to σ).getD (PrimTy.dflt .uint))) pre post credit).get rfl

/-- With a word read, it is the move of the transfer that runs. -/
theorem sweepMove_eq (w : Word) (read : balanceRead to σ = some w) :
    send.move (sending to σ w) pre post credit = some (sweepMove to σ pre post credit) := by
  rw [sweepMove, read]
  rfl

/-- **The link**, assumed of the token: the word `balanceOf` returns is this
contract's balance on the ledger the transfer starts from. -/
def Linked : Prop :=
  ∀ w, balanceRead to σ = some w → w.1.toNat = pre (self σ)

variable {to σ pre} in
theorem linked_amount (link : Linked to σ pre) {o : Out Sweeper σ.H []}
    (returned : (sweep to).runR σ = .ok o) :
    (sweepMove to σ pre post credit).amount = pre (self σ) := by
  rcases sweep_outcome to σ nofun with ⟨_, w, _, swept⟩ | h
  · rw [sweepMove, swept.read]
    exact link w swept.read
  · cases returned.symm.trans h

/-- The premise of `sweep_empties`: the token's accounting of the move. -/
def emptiesPremises : List ProtocolPremise :=
  [(sweepMove to σ pre post credit).accountingPremise]

/-- **After a sweep that returned the token balance is `0`**, under the link and
the accounting premise. The premise asks `to` to be another holder. -/
theorem sweep_empties (link : Linked to σ pre) : ProtocolProof (emptiesPremises to σ pre post credit)
      (∀ o, (sweep to).runR σ = .ok o → post (self σ) = 0) := by
  intro premises o returned
  obtain ⟨-, -, -, -, -, debit, -⟩ := externalCallPatterns_sound
  have h := debit (sweepMove to σ pre post credit) _ rfl premises
  rw [linked_amount post credit link returned] at h
  exact h.trans (Nat.sub_self _)

/-! ## Tokens that answer their ledger, and one that does not -/

/-- `sweep(to)` at address `9` with the token at `7`: `balanceOf` answers
`answer`, the transfer of that word returns `true`. -/
def runState (answer to : Word) : State Sweeper [] :=
  { State.init Sweeper with
    storage := ((Storage.init Sweeper).save tokenRef (.prim ⟨7, rfl⟩)).getD (Storage.init Sweeper)
    tx := {
      selfAddress := ⟨9, rfl⟩
      ext := [(⟨⟨7, rfl⟩, "balanceOf", [.uint ⟨9, rfl⟩]⟩, .ok [answer]),
        (⟨⟨7, rfl⟩, "transfer", [.uint to, .uint answer]⟩, .ok [⟨1, rfl⟩])] } }

variable (answer : Word)

theorem runState_storage : readRef (runState answer to).storage tokenRef = ⟨7, rfl⟩ ∧
    readRef (runState answer to).storage sweptRef = ⟨0, rfl⟩ := by
  obtain ⟨st, hst⟩ := save_root (Storage.init Sweeper) tokenRef rfl ⟨7, rfl⟩
  have h : (runState answer to).storage = st := by
    show ((Storage.init Sweeper).save tokenRef (.prim ⟨7, rfl⟩)).getD (Storage.init Sweeper) = _
    rw [hst, Option.getD_some]
  unfold readRef
  rw [h, Storage.find_save_same hst, Storage.find_save_frame roots_diverge.2 hst]
  exact ⟨rfl, rfl⟩

theorem runState_read : balanceRead to (runState answer to) = some answer := by
  show wordRead (if (readRef (runState answer to).storage tokenRef).1 = 0 then none else lookupBy
    ⟨readRef (runState answer to).storage tokenRef, "balanceOf", [.uint ⟨9, rfl⟩]⟩
      (runState answer to).tx.ext) = _
  rw [(runState_storage _ _).1]
  rfl

theorem runState_sent :
    send.outcome (sending to (runState answer to) answer) = some (.ok [⟨1, rfl⟩]) := by
  show (if (readRef (runState answer to).storage tokenRef).1 = 0 then none else lookupBy
    ⟨readRef (runState answer to).storage tokenRef, "transfer", [.uint to, .uint answer]⟩
      (runState answer to).tx.ext) = _
  rw [(runState_storage _ _).1]
  simp [runState, lookupBy]

/-- These sweeps return: `swept` starts at `0`, so nothing overflows. -/
theorem runState_run : ∃ o, (sweep to).runR (runState answer to) = .ok o := by
  have sum : compoundT .add .uint (readRef (runState answer to).storage sweptRef).1 answer.1 =
      some answer := by
    rw [(runState_storage _ _).2]
    simp only [compoundT, BinOp.arithInt, Option.bind_some, PrimTy.ofInt?, Int.zero_add]
    exact dif_pos answer.2
  obtain ⟨st, hst⟩ := save_root (runState answer to).storage sweptRef rfl answer
  refine ⟨⟨(runState answer to).withStorage st, List.prefix_refl _⟩, ?_⟩
  rw [run_by to _ strictAccepts fun w _ => send.run _, sweepBy, runState_read]
  dsimp only
  rw [runState_sent, if_pos (by rfl), raise, sum]
  simp only [TRes.ofOpt, bind, Except.bind, hst]
  rfl

/-- The ledger after `9` sent `answer` of its `10` tokens to `2`. -/
def after (answer : Word) : TokenLedger := fun a =>
  if a = 9 then 10 - answer.1.toNat else if a = 2 then 10 + answer.1.toNat else 10

theorem after_accounting :
    (sweepMove ⟨2, rfl⟩ (runState answer ⟨2, rfl⟩) (fun _ => 10) (after answer)
      answer.1.toNat).Accounting := by
  refine ⟨(by decide : (9 : Nat) ≠ 2), ?_, rfl, fun a h9 h2 => (if_neg h9).trans (if_neg h2)⟩
  rw [sweepMove, runState_read]
  rfl

/-- The hypotheses of `sweep_empties` can be met: a token that answers its
ledger's `10` is swept. -/
theorem honest_empties : ∃ (to : Word) (σ : State Sweeper []) (pre post : TokenLedger)
    (credit : Nat), (∃ o, (sweep to).runR σ = .ok o) ∧
      (sweepMove to σ pre post credit).Accounting ∧ Linked to σ pre ∧ pre (self σ) = 10 ∧
      post (self σ) = 0 :=
  ⟨⟨2, rfl⟩, runState ⟨10, rfl⟩ ⟨2, rfl⟩, fun _ => 10, after ⟨10, rfl⟩, _,
    runState_run _ _, after_accounting _,
    fun _ h => by cases (runState_read _ ⟨10, rfl⟩).symm.trans h; rfl, rfl, rfl⟩

/-- **A token whose answer differs from its ledger.** It answers `3` where its
ledger has `10`; the sweep returns and the accounting holds, but `7` tokens stay, so
`sweep_empties` is false without its link. -/
theorem underreport_keeps : ∃ (to : Word) (σ : State Sweeper []) (pre post : TokenLedger)
    (credit : Nat), (∃ o, (sweep to).runR σ = .ok o) ∧
      (sweepMove to σ pre post credit).Accounting ∧ ¬ Linked to σ pre ∧ post (self σ) = 7 :=
  ⟨⟨2, rfl⟩, runState ⟨3, rfl⟩ ⟨2, rfl⟩, fun _ => 10, after ⟨3, rfl⟩, _,
    runState_run _ _, after_accounting _,
    fun link => absurd (link ⟨3, rfl⟩ (runState_read _ _)) (by decide), rfl⟩

/-! ## A sweep to the contract itself -/

/-- The accounting premise is about two holders, so no self-sweep meets it. -/
theorem self_not_accounting : ¬ (sweepMove σ.tx.selfAddress σ pre post credit).Accounting :=
  fun h => h.1 rfl

/-- The accounting of a move from a holder to itself: debited, then credited,
nobody else changed. An assumption about the token, as `TokenMove.Accounting`. -/
def SelfAccounting (m : TokenMove) : Prop :=
  m.post m.src = m.pre m.src - m.amount + m.credit ∧ ∀ a, a ≠ m.src → m.post a = m.pre a

/-- `self_sweep`'s premises; `balanceAccounting` names the self-move's accounting. -/
def selfPremises : List ProtocolPremise :=
  [⟨.balanceAccounting, SelfAccounting (sweepMove σ.tx.selfAddress σ pre post credit)⟩,
    (sweepMove σ.tx.selfAddress σ pre post credit).feePremise]

/-- **A self-sweep moves nothing and still counts.** Under the link, the self
accounting and no fee, the token balance stays what it was, and `swept` is
raised by all of it. -/
theorem self_sweep (link : Linked σ.tx.selfAddress σ pre) :
    ProtocolProof (selfPremises σ pre post credit)
      (∀ o, (sweep σ.tx.selfAddress).runR σ = .ok o →
        post (self σ) = pre (self σ) ∧
        (readRef o.st.storage sweptRef).1.toNat =
          (readRef σ.storage sweptRef).1.toNat + pre (self σ)) := by
  intro premises o returned
  have accounting : SelfAccounting _ := premises _ (List.Mem.head _)
  have fee : TokenMove.FeeFree _ := premises _ (List.Mem.tail _ (List.Mem.head _))
  have amount := linked_amount post credit link returned
  have moved : post (self σ) = pre (self σ) -
    (sweepMove σ.tx.selfAddress σ pre post credit).amount + credit := accounting.1
  have credited : credit = (sweepMove σ.tx.selfAddress σ pre post credit).amount := fee
  constructor
  · omega
  · rcases sweep_outcome _ σ nofun with ⟨o', w, h, swept⟩ | h <;> rw [returned] at h <;> cases h
    rw [swept.raised, ← link w swept.read]
    have nonneg (x : Word) : 0 ≤ x.1 := (of_decide_eq_true x.2).1
    exact Int.toNat_add (nonneg _) (nonneg _)

/-- A self-sweep that meets every hypothesis of `self_sweep` and keeps `10`
tokens: "the balance is 0 after a sweep that returned" fails there. -/
theorem self_sweep_keeps : ∃ (σ : State Sweeper []) (pre post : TokenLedger) (credit : Nat),
    (∃ o, (sweep σ.tx.selfAddress).runR σ = .ok o) ∧ Linked σ.tx.selfAddress σ pre ∧
      (∀ premise ∈ selfPremises σ pre post credit, premise.claim) ∧
      post (self σ) = 10 := by
  refine ⟨runState ⟨10, rfl⟩ ⟨9, rfl⟩, fun _ => 10, fun _ => 10, 10,
    runState_run _ _, fun w h => ?_,
    List.forall_mem_cons.2 ⟨⟨rfl, fun _ _ => rfl⟩, List.forall_mem_singleton.2 rfl⟩, rfl⟩
  cases (runState_read ⟨9, rfl⟩ ⟨10, rfl⟩).symm.trans h
  rfl

/-- **Denying a listed premise refuses the proof** of `sweep_empties`, by the
goal's policy clause. The link is a hypothesis, not a listed premise: no
policy key names it. -/
theorem empties_denied : ∀ premise ∈ emptiesPremises to σ pre post credit,
      ProtocolAssumption.allows [] [premise.assumption]
        ((emptiesPremises to σ pre post credit).map ProtocolPremise.assumption) = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, deny, -⟩ := externalCallPatterns_sound
  exact fun premise mem => deny _ _ (List.mem_map_of_mem mem)

/-- The one listed key is `balanceAccounting`; denying another admits the proof. -/
example : ProtocolPremise.reportKeys (emptiesPremises to σ pre post credit) = ["balanceAccounting"] ∧
    ProtocolAssumption.allows [] [.standardERC20]
      ((emptiesPremises to σ pre post credit).map ProtocolPremise.assumption) = true :=
  ⟨rfl, rfl⟩

/-- info: 'Solidity.Examples.CallPatternClients.Sweep.sweep_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sweep_step
/-- info: 'Solidity.Examples.CallPatternClients.Sweep.sweep_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sweep_safe
/-- info: 'Solidity.Examples.CallPatternClients.Sweep.sweep_empties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sweep_empties
/-- info: 'Solidity.Examples.CallPatternClients.Sweep.underreport_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms underreport_keeps
/-- info: 'Solidity.Examples.CallPatternClients.Sweep.self_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms self_sweep
/-- info: 'Solidity.Examples.CallPatternClients.Sweep.self_sweep_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms self_sweep_keeps
/-- info: 'Solidity.Examples.CallPatternClients.Sweep.empties_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms empties_denied

end Solidity.Examples.CallPatternClients.Sweep
