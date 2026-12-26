import Solidity.Calculus.CallPatterns.Sound
import Solidity.Calculus.Close
import Solidity.Calculus.Closers
import Solidity.Calculus.PaymentConditions
import Solidity.Calculus.Surface
import Solidity.Tools.Run

/-!
# Hunt: the external-call patterns and their named premises

Target: `Solidity.Goals.externalCallPatterns` (`Calculus/CallPatterns/`). No statement of that goal
is refuted here. One false claim is accepted next to it, by the elaboration of a value call that
the value pattern is compared with.

## Finding: a payment to the contract itself ignores its funds (`Value`)
**Claim.** `docs/semantic-gaps.md`, "Closed": "a value call to `this` runs `receive`".
**Culprit.** `elabValueCallWith` (`Syntax/Elab/Stmt.lean`): where a `receive` is in scope and its
body can be inlined, `r.call{value: v}("")` becomes, for `r == address(this)`, a `try` of `receive`
that nothing guards with `v <= address(this).balance`. The plain `send` is guarded (`State.canPay`:
"A self-payment still needs funding"), and so is `World.receiveRun` (`World.receiveRun_unfunded`).
**Witness.** `to_receiver`: with balance `0` and value `1` the source runs `receive` and sets `ok`,
while the pattern returns `false`; `accepted`: the calculus proves that the payment succeeds, with
no premise on the funds. The EVM's `CALL` fails there. **Suggested fix.** Guard the `receive` arm
with the funds and set `ok = false` beyond them.

## Limits of the patterns
1. *Contradictory premises* (`Contradiction`). An invariant that admits another ledger refutes
   `noCallbackDuringCall` and the value call's `balanceAccounting`; the proof is then empty and its
   keys do not show it (`false_reported`). Some invariant satisfies each premise (`consistent`,
   `accounting_consistent`): one that pins the state, or the ledger and the balance.
2. *Unlisted premises* (`Unlisted`). The ledger theorems need what they list (`ledger_needed`), but
   the keys tell less than the types. No one checks a key against its claim (`mislabelled`).
   `run_safe` is about the run without callbacks, as its file says, and no key says so: denying
   `noCallbackDuringCall` accepts it (`unreported`), though a `try` may call back under any
   invariant that allows it (`resumes`). The exit conditions of `callbackFree` and
   `callbackAccounting` are ordinary hypotheses, with no key either.
3. *Answers* (`Answer`). `false` and a malformed word revert in the model and in its SafeERC20
   specification (`false_or_malformed`); on an empty answer the two part, which `standardERC20`
   excludes (`nothing`). The token's revert reason is lost (`no_reason`), and
   `SafeCall.move` names a move for a refused call too (`refused_moves`). Return data is a list of
   words, so data shorter than a word cannot be stated.
4. *Addresses* (`Address`). `0` and an address with no recorded outcome revert (`no_code`). The
   callback reading lets the call at `0` succeed too (`zero_callback`). Code is not modelled at any
   other address: `safeAccepts` accepts an empty answer there, as its file says, although SafeERC20
   refuses it where there is no code. A token that is the client itself is outside the
   pattern: the source runs the client's own `transfer` (`self_call`, `source_ne`).
5. *Self-moves* (`SelfMove`). `balanceAccounting` excludes them (`excluded`), so the mirrors say
   nothing there, and both would be false of a standard token, for a positive amount and a sender
   that owns something (`conclusions_false`). The books subtract in `Nat`, so a sender may pay more
   than it owns (`overdraft_allowed`).
6. *Value calls* (`Value`). To itself the balance and ledger stay (`to_self`); beyond the funds the
   call returns `false`, with callbacks too (`beyond`, `beyond_callback`). The pattern never runs
   `receive` (`to_receiver`) nor asks whether there is one (`no_receive`).
-/

namespace Solidity.HuntCallPatterns

open Solidity.CallPatterns Semantics

variable {C : Contract} {Γ : Ctx}

/-! ## The clients -/

/-- A client that declares no `transfer` of its own. -/
def Holder : Contract := contract!{ uint held; }

/-- `transfer(2, 3)` on the token a local holds. -/
def push3 (C : Contract) : SafeCall C [.val .uint] :=
  ⟨.local .here, .transfer (.lit 2 rfl) (.lit 3 rfl)⟩

/-- The local holds the address `token`, the contract sits at address `5`, and the transaction
records the outcomes `ext`. -/
def world (C : Contract) (token : PrimTy.uint.Denote) (ext : List (ExtKey × ExtResult)) :
    State C [.val .uint] :=
  ({ State.init C with tx := { selfAddress := ⟨5, rfl⟩, ext := ext } } : State C []).push
    (t := .val .uint) token

/-- `transfer(2, 3)` at `token` ends in `r`. -/
def answers (token : PrimTy.uint.Denote) (r : ExtResult) : List (ExtKey × ExtResult) :=
  [(⟨token, "transfer", [.uint ⟨2, rfl⟩, .uint ⟨3, rfl⟩]⟩, r)]

/-- The invariant that says nothing. -/
def anyState (C : Contract) : StateInv C := ⟨fun _ => True, false⟩

/-! ## 1. Premises that contradict each other -/
namespace Contradiction

/-- A false premise proves every obligation, under its key alone. -/
theorem empty {p : ProtocolPremise} (h : ¬ p.claim) (P : Prop) : ProtocolProof [p] P :=
  fun premises => absurd (premises p (List.mem_singleton_self p)) h

/-- An invariant that lets the ledger change contradicts `noCallbackDuringCall`. -/
theorem noCallback_empty (J : StateInv C) (σ : State C Γ) {st : Storage C} {nt : Ledger}
    {sb : PrimTy.uint.Denote} (allowed : J.at (σ.havoc st nt sb)) (changed : nt ≠ σ.net)
    (P : Prop) :
    ProtocolProof [⟨.noCallbackDuringCall, SafeCall.NoCallback J σ⟩] P :=
  empty (fun (quiet : SafeCall.NoCallback J σ) =>
    changed (congrArg State.net (quiet st nt sb allowed))) P

/-- An invariant that admits another ledger contradicts the value call's `balanceAccounting`. -/
theorem accounting_empty (call : ValueCall C Γ) (J : StateInv C) (σ : State C Γ)
    {paid : Out C σ.H Γ}
    (ran : TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid)
    {st : Storage C} {nt : Ledger} {sb : PrimTy.uint.Denote}
    (allowed : J.at (paid.st.havoc st nt sb)) (changed : nt ≠ paid.st.net) (P : Prop) :
    ProtocolProof (call.accountingPremises J σ) P :=
  empty (fun books => changed (books paid st nt sb ran allowed).1) P

/-- An empty answer contradicts `standardERC20`. -/
theorem standard_empty (c : SafeCall C Γ) (σ : State C Γ) (h : c.outcome σ = some (.ok []))
    (P : Prop) : ProtocolProof (c.safePremises σ) P :=
  empty (fun (standard : c.StandardReturn σ) => standard h) P

/-- The keys do not show it: under the invariant that says nothing, `False` has a proof that
reports `noCallbackDuringCall` like any other. -/
theorem false_reported (σ : State C Γ) :
    ProtocolProof [⟨.noCallbackDuringCall, SafeCall.NoCallback (anyState C) σ⟩] False ∧
    ProtocolPremise.reportKeys [⟨.noCallbackDuringCall, SafeCall.NoCallback (anyState C) σ⟩] =
      ["noCallbackDuringCall"] :=
  ⟨noCallback_empty (anyState C) σ (st := σ.storage) (nt := (⟨0, rfl⟩, 0) :: σ.net)
    (sb := σ.selfBalance) trivial (List.cons_ne_self _ _) _, rfl⟩

/-- The token's books in `consistent`: `3` of the client's `10` go to address `2`. -/
def honest : TokenMove :=
  ⟨fun a => if a = 5 then 10 else 0, fun a => if a = 5 then 7 else if a = 2 then 3 else 0,
    5, 2, 3, 3⟩

theorem honest_books : honest.Accounting ∧ honest.FeeFree := by
  refine ⟨⟨by decide, rfl, rfl, fun a (h5 : a ≠ 5) (h2 : a ≠ 2) => ?_⟩, rfl⟩
  simp [honest, h5, h2]

/-- The premises of the SafeERC20 patterns hold together for one accepted call. -/
theorem consistent : ∃ (σ : State Holder [.val .uint]) (J : StateInv Holder),
    (push3 Holder).StandardReturn σ ∧ J.at σ ∧ SafeCall.NoCallback J σ ∧
    (push3 Holder).move σ honest.pre honest.post honest.credit = some honest ∧
    honest.Accounting ∧ honest.FeeFree ∧
    (push3 Holder).stmt.runR σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  let σ := world Holder ⟨7, rfl⟩ (answers ⟨7, rfl⟩ (.ok [⟨1, rfl⟩]))
  refine ⟨σ, ⟨fun τ => τ = σ.withEnv (Δ := []) (), false⟩, nofun, rfl, ?_, rfl,
    honest_books.1, honest_books.2, ?_⟩
  · intro st nt sb h
    cases (congrArg State.storage h : st = σ.storage)
    cases (congrArg State.net h : nt = σ.net)
    cases (congrArg State.selfBalance h : sb = σ.selfBalance)
    rfl
  · rw [SafeCall.run]; rfl

/-- The value call's premise and exit obligation hold together, whatever the payment. -/
theorem accounting_consistent (call : ValueCall C Γ) (σ : State C Γ) : ∃ J : StateInv C,
    (∀ paid, TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid →
      J.at paid.st) ∧
    ∀ premise ∈ call.accountingPremises J σ, premise.claim := by
  refine ⟨⟨fun τ => ∀ paid, TRun.transfer (.simple call.recipient) (.simple call.amount) σ =
    .ok paid → τ.net = paid.st.net ∧ τ.selfBalance = paid.st.selfBalance, false⟩, ?_, ?_⟩
  · intro paid ran paid' ran'
    cases ran.symm.trans ran'
    exact ⟨rfl, rfl⟩
  · intro premise h
    cases List.mem_singleton.1 h
    exact fun paid _ _ _ ran allowed => allowed paid ran
end Contradiction

/-! ## 2. Premises the type does not list -/
namespace Unlisted

/-- With no premise listed, the obligation is proved outright: nothing is assumed silently. -/
theorem none_listed (P : Prop) : ProtocolProof [] P ↔ P :=
  ⟨fun h => h nofun, fun h _ => h⟩

/-- A move whose token ignores it. -/
def ignored : TokenMove := ⟨fun _ => 10, fun _ => 10, 5, 2, 3, 3⟩

/-- Each ledger premise is needed: dropping one from the list loses the theorem. -/
theorem ledger_needed :
    ¬ (∀ m : TokenMove, ProtocolProof [m.feePremise] (m.post m.dst = m.pre m.dst + m.amount)) ∧
    ¬ (∀ m : TokenMove, ProtocolProof [m.accountingPremise]
        (m.post m.dst = m.pre m.dst + m.amount)) ∧
    ¬ (∀ m : TokenMove, ProtocolProof [] (m.post m.src = m.pre m.src - m.amount)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h ignored fun p hp => by cases List.mem_singleton.1 hp; rfl) (by decide)
  · exact feeMove_breaks (h feeMove fun p hp => by
      cases List.mem_singleton.1 hp; exact feeMove_accounting)
  · exact absurd (h ignored nofun) (by decide)

/-- The key is a label, not read against the claim: accounting named `noFeeOnTransfer` proves the
same mirror, and a policy that denies `balanceAccounting` accepts it. -/
theorem mislabelled (m : TokenMove) :
    let used : List ProtocolPremise := [⟨.noFeeOnTransfer, m.Accounting ∧ m.FeeFree⟩]
    ProtocolProof used (m.post m.dst = m.pre m.dst + m.amount) ∧
    ProtocolAssumption.allows [] [.balanceAccounting] (used.map (·.assumption)) = true := by
  refine ⟨fun premises => ?_, rfl⟩
  have both : m.Accounting ∧ m.FeeFree := premises _ (List.mem_singleton_self _)
  rw [both.1.2.2.1, both.2]

/-- With callbacks, an accepted SafeERC20 call may resume in any storage, ledger and balance the
invariant allows, at any token address. -/
theorem resumes (c : SafeCall C Γ) (J : StateInv C) (σ : State C Γ) (st : Storage C) (nt : Ledger)
    (sb : PrimTy.uint.Denote) (exit : J.at σ) (allowed : J.at (σ.havoc st nt sb)) :
    ExecS J σ c.stmt (.ok ⟨σ.havoc st nt sb, List.prefix_refl _⟩) :=
  .tryOk (rets := SafeCall.okBinder) (ok := SafeCall.requireOk) (vs := [⟨1, rfl⟩]) (rest := [])
    (r := ((true : Bool), ())) (st := st) (nt := nt) (sb := sb)
    exit allowed rfl (.cons (.det rfl) .nil) nofun

/-- `run_safe` speaks of the run without callbacks and lists `standardERC20` only, so denying
`noCallbackDuringCall` accepts it. Its premise holds here and the run keeps the state; under the
callback reading the same call also ends with another ledger. -/
theorem unreported : ∃ σ : State Holder [.val .uint],
    (push3 Holder).StandardReturn σ ∧
    (push3 Holder).stmt.runR σ = .ok ⟨σ, List.prefix_refl _⟩ ∧
    ProtocolAssumption.allows [] [.noCallbackDuringCall]
      (((push3 Holder).safePremises σ).map (·.assumption)) = true ∧
    ∃ o, ExecS (anyState Holder) σ (push3 Holder).stmt (.ok o) ∧ o.st.net ≠ σ.net := by
  refine ⟨world Holder ⟨7, rfl⟩ (answers ⟨7, rfl⟩ (.ok [⟨1, rfl⟩])), nofun, ?_, rfl, _,
    resumes _ _ _ (Storage.init Holder) [(⟨1, rfl⟩, 1)] ⟨0, rfl⟩ trivial trivial,
    fun h => List.cons_ne_nil _ _ h⟩
  rw [SafeCall.run]; rfl
end Unlisted

/-! ## 3. What a token may answer -/
namespace Answer

/-- What the strict reading refuses reverts, with no reason. -/
theorem refused (c : SafeCall C Γ) (σ : State C Γ) (h : strictAccepts (c.outcome σ) = false) :
    c.stmt.runR σ = .error .revert := by
  rw [SafeCall.run]
  simp [SafeCall.resultBy, h]

/-- `false`, and a word that is no bool, revert in the model and in the SafeERC20 specification. -/
theorem false_or_malformed (c : SafeCall C Γ) (σ : State C Γ) {w : Word} {ws : List Word}
    (h : c.outcome σ = some (.ok (w :: ws))) (hw : w.1 ≠ 1) :
    c.stmt.runR σ = .error .revert ∧ c.safeResult σ = .error .revert := by
  have hs : strictAccepts (c.outcome σ) = false := by
    rw [h]
    simp only [strictAccepts, PrimTy.ofWord?, if_neg hw]
    split <;> rfl
  refine ⟨refused c σ hs, ?_⟩
  unfold SafeCall.safeResult SafeCall.resultBy
  rw [← strictAccepts_eq_safeAccepts _ (by rw [h]; nofun), hs]
  rfl

/-- No data: the model reverts, the specification accepts. `standardERC20` excludes the case. -/
theorem nothing (c : SafeCall C Γ) (σ : State C Γ) (h : c.outcome σ = some (.ok [])) :
    c.stmt.runR σ = .error .revert ∧ c.safeResult σ = .ok ⟨σ, List.prefix_refl _⟩ ∧
      ¬ c.StandardReturn σ := by
  refine ⟨refused c σ (by rw [h]; rfl), ?_, fun standard => standard h⟩
  simp [SafeCall.resultBy, h, safeAccepts]

/-- Words after a `true` are ignored by both. -/
theorem trailing (c : SafeCall C Γ) (σ : State C Γ) {ws : List Word}
    (h : c.outcome σ = some (.ok (⟨1, rfl⟩ :: ws))) :
    c.stmt.runR σ = .ok ⟨σ, List.prefix_refl _⟩ ∧ c.safeResult σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  rw [SafeCall.run]
  simp [SafeCall.resultBy, h, strictAccepts, safeAccepts, PrimTy.ofWord?]

/-- The reason of a reverting token is lost: no answer makes the model or the specification revert
with data. -/
theorem no_reason (c : SafeCall C Γ) (σ : State C Γ) (d : List UInt8) :
    c.stmt.runR σ ≠ .error (.revertWith d) ∧ c.safeResult σ ≠ .error (.revertWith d) := by
  rw [SafeCall.run]
  unfold SafeCall.safeResult SafeCall.resultBy
  constructor <;> split <;> nofun

/-- `balanceOf` answered with nothing reverts; otherwise it reads the first word alone. -/
theorem balance (c : BalanceOf C Γ) (σ : State C Γ) :
    (c.outcome σ = some (.ok []) → c.stmt.runR σ = .error .revert) ∧
    ∀ w ws, c.outcome σ = some (.ok (w :: ws)) →
      c.stmt.runR σ = .ok ⟨σ.setLocal c.into w, List.prefix_refl _⟩ := by
  rw [BalanceOf.run]
  unfold BalanceOf.result
  exact ⟨fun h => by rw [h], fun w ws h => by rw [h]⟩

/-- `move` does not read the answer: a call the token refuses, which reverts, still names the
honest move, and the ledger premises hold of it. -/
theorem refused_moves : ∃ σ : State Holder [.val .uint],
    (push3 Holder).stmt.runR σ = .error .revert ∧
    (push3 Holder).move σ Contradiction.honest.pre Contradiction.honest.post 3 =
      some Contradiction.honest ∧
    Contradiction.honest.Accounting ∧ Contradiction.honest.FeeFree :=
  ⟨world Holder ⟨7, rfl⟩ (answers ⟨7, rfl⟩ (.ok [⟨0, rfl⟩])), refused _ _ rfl, rfl,
    Contradiction.honest_books⟩
end Answer

/-! ## 4. An address without code, and the contract itself -/
namespace Address

/-- At address `0`, whatever outcome the transaction records there, and at an address with no
recorded outcome, the call reverts in the model and in the specification. -/
theorem no_code (c : SafeCall C Γ) (σ : State C Γ)
    (h : (c.token.evalT σ).1 = 0 ∨ lookupBy (c.ext.keyT σ) σ.tx.ext = none) :
    c.stmt.runR σ = .error .revert ∧ c.safeResult σ = .error .revert := by
  have none : c.outcome σ = none := by
    unfold SafeCall.outcome
    split
    · rfl
    · exact h.resolve_left ‹_›
  exact ⟨Answer.refused c σ (by rw [none]; rfl), by simp [SafeCall.resultBy, none, safeAccepts]⟩

/-- The callback reading does not know address `0`: the success clause may run there. -/
theorem zero_callback (c : SafeCall C Γ) (σ : State C Γ) :
    ExecS (anyState C) σ c.stmt (.ok ⟨σ, List.prefix_refl _⟩) :=
  Unlisted.resumes c (anyState C) σ σ.storage σ.net σ.selfBalance trivial trivial

/-- A client that is a token itself. -/
def Token : Contract := contract!{
  uint held;
  function transfer(uint to, uint amount) returns (bool) { held = amount; return true; }
}

section
local instance : InContract := ⟨Token⟩
open scoped Scoped
/-- `uint a = 5; try I(a).transfer(2, 3) returns (bool ok) { require(ok); } catch { revert(); }`,
where `5` is the contract's own address. -/
def source : Prog Token [] [.val .uint] := (sol{ uint a = 5;
    try I(a).transfer (2, 3) returns (bool ok) { require(ok); } catch { revert(); } })
end

/-- The same program, its call the pattern. -/
def pattern : Prog Token [] [.val .uint] :=
  .cons (.declLocal .uint (.user "a") (some (.simple (.lit 5 rfl)))) (.cons (push3 Token).stmt .nil)

/-- The contract at address `5`; its `transfer` is recorded as answering `true`. -/
def start : State Token [] :=
  { State.init Token with
    tx := { selfAddress := ⟨5, rfl⟩, ext := answers ⟨5, rfl⟩ (.ok [⟨1, rfl⟩]) } }

/-- The word a run leaves in `held`. -/
def heldAfter {Γ : Ctx} {H : HTy} : TRes (Out Token H Γ) → Option (SVal .uint)
  | .ok o => some (o.st.storage.get (f := "held") rfl)
  | .error _ => none

/-- Called at its own address the source runs `transfer`, which writes `held`; the pattern reads the
recorded answer and keeps the storage. -/
theorem self_call :
    heldAfter (Prog.runR source start) = some (.prim ⟨3, rfl⟩) ∧
    heldAfter (Prog.runR pattern start) = some (.prim ⟨0, rfl⟩) :=
  ⟨rfl, rfl⟩

/-- So the pattern is not what this source elaborates to. -/
theorem source_ne : source ≠ pattern := fun h => by
  have two := self_call
  rw [h, two.2] at two
  exact absurd two.1 (by decide +kernel)
end Address

/-! ## 5. A ledger move from an address to itself -/
namespace SelfMove

/-- `balanceAccounting` excludes a move whose ends agree, so there it proves everything. -/
theorem excluded (m : TokenMove) (h : m.src = m.dst) (P : Prop) :
    ¬ m.Accounting ∧ ProtocolProof [m.accountingPremise] P :=
  ⟨fun books => books.1 h, Contradiction.empty (fun books : m.Accounting => books.1 h) P⟩

/-- A standard token leaves the ledger as it was: for a positive amount both conclusions,
gain and loss, are then false (the loss, where the sender owns something). -/
theorem conclusions_false (m : TokenMove) (kept : m.post = m.pre) (h : m.src = m.dst)
    (pos : 0 < m.amount) (owned : 0 < m.pre m.src) :
    m.post m.dst ≠ m.pre m.dst + m.amount ∧ m.post m.src ≠ m.pre m.src - m.amount := by
  rw [kept, ← h]
  omega

/-- A client reaches the case: a `transfer` to the contract's own address, accepted by the token,
names a move from `5` to `5`. -/
theorem reached : ∃ (c : SafeCall Holder [.val .uint]) (σ : State Holder [.val .uint]),
    c.stmt.runR σ = .ok ⟨σ, List.prefix_refl _⟩ ∧
    ∀ pre post credit, (c.move σ pre post credit).map (fun m => (m.src, m.dst)) = some (5, 5) := by
  refine ⟨⟨.local .here, .transfer (.lit 5 rfl) (.lit 3 rfl)⟩, world Holder ⟨7, rfl⟩
    [(⟨⟨7, rfl⟩, "transfer", [.uint ⟨5, rfl⟩, .uint ⟨3, rfl⟩]⟩, .ok [⟨1, rfl⟩])], ?_,
    fun _ _ _ => rfl⟩
  rw [SafeCall.run]; rfl

/-- The books subtract in `Nat`: a sender of `3` that owns `1` meets both ledger premises, loses
`1`, and the receiver gains `3`. -/
def overdraft : TokenMove :=
  ⟨fun a => if a = 5 then 1 else 0, fun a => if a = 2 then 3 else 0, 5, 2, 3, 3⟩

theorem overdraft_allowed : overdraft.Accounting ∧ overdraft.FeeFree ∧
    overdraft.pre 5 + overdraft.pre 2 = 1 ∧ overdraft.post 5 + overdraft.post 2 = 3 := by
  refine ⟨⟨by decide, rfl, rfl, fun a (h5 : a ≠ 5) (h2 : a ≠ 2) => ?_⟩,
    rfl, rfl, rfl⟩
  simp [overdraft, h5, h2]
end SelfMove

/-! ## 6. Value calls to the contract itself, or beyond its funds -/
namespace Value

/-- An amount above the balance is refused, whoever the recipient. -/
theorem unfunded {σ : State C Γ} {addr amt : PrimTy.uint.Denote} (h : σ.selfBalance.1 < amt.1) :
    σ.canPay addr amt = false := by
  simp [State.canPay, Int.not_le.2 h]

/-- An accepted payment to the contract itself changes nothing but the success local. -/
theorem to_self (call : ValueCall C Γ) (σ : State C Γ)
    (self : (call.recipient.evalT σ).1 = σ.tx.selfAddress.1)
    (accepted : σ.canPay (call.recipient.evalT σ) (call.amount.evalT σ) = true) :
    call.stmt.runR σ = .ok ⟨σ.setLocal call.success (true : Bool), List.prefix_refl _⟩ := by
  have kept (nt : Ledger) (sb : PrimTy.uint.Denote) (hn : nt = σ.net) (hb : sb = σ.selfBalance) :
      (⟨({ σ with net := nt, selfBalance := sb } : State C Γ).setLocal call.success (true : Bool),
        List.prefix_refl _⟩ : Out C σ.H Γ) =
        ⟨σ.setLocal call.success (true : Bool), List.prefix_refl _⟩ := by
    subst hn hb; rfl
  rw [call.run]
  simp only [ValueCall.result, accepted, if_true]
  exact congrArg Except.ok (kept _ _ (if_pos self) (if_pos self))

/-- Beyond the funds, to any recipient, the call returns `false` and books nothing … -/
theorem beyond (call : ValueCall C Γ) (σ : State C Γ)
    (h : σ.selfBalance.1 < (call.amount.evalT σ).1) :
    call.stmt.runR σ = .ok ⟨σ.setLocal call.success (false : Bool), List.prefix_refl _⟩ :=
  PaymentConditions.send_refused_run σ _ _ _ (unfunded h)

/-- … also with callbacks, under any invariant: this is its only outcome. -/
theorem beyond_callback (call : ValueCall C Γ) (J : StateInv C) (σ : State C Γ)
    (h : σ.selfBalance.1 < (call.amount.evalT σ).1) (o : COut C σ.H Γ) :
    ExecS J σ call.stmt o ↔
      o = .ok ⟨σ.setLocal call.success (false : Bool), List.prefix_refl _⟩ :=
  PaymentConditions.send_refused_outcome_iff J true (Bool.or_true _) σ _ _ _ (unfunded h) o

/-- A client with a `receive` that writes storage. -/
def Receiver : Contract := contract!{
  uint held;
  function receive() { held = 9; }
}

section
local instance : InContract := ⟨Receiver⟩
open scoped Scoped
/-- `(bool ok, ) = payable(address(this)).call{value: 1}("");` -/
def source := (sol{ (bool ok, ) = payable(address(this)).call{value: 1}(""); } : Prog Receiver [] _)
end
/-- The same payment as the pattern: `bool ok; ok = <value call>`. -/
def pattern (C : Contract) : Prog C [] [.val .bool] :=
  .cons (.declLocal .bool (.user "ok") none)
    (.cons (ValueCall.stmt ⟨.here, .env .selfAddress rfl, .lit 1 rfl⟩) .nil)

section
local instance : InContract := ⟨Holder⟩
open scoped Scoped
/-- In `Holder`, which declares no `receive`, the source is the pattern. -/
theorem source_eq : (sol{ (bool ok, ) = payable(address(this)).call{value: 1}(""); }
    : Prog Holder [] _) = pattern Holder := rfl
end

/-- The contract at address `5` with the balance `funds`. -/
def start (C : Contract) (funds : PrimTy.uint.Denote) : State C [] :=
  { State.init C with selfBalance := funds, tx := { selfAddress := ⟨5, rfl⟩ } }

/-- What a run leaves in `ok` and `held`. -/
def seen {H : HTy} {Γ : Ctx} (i : Idx Γ (.val .bool)) :
    TRes (Out Receiver H Γ) → Option (Bool × SVal .uint)
  | .ok o => some (o.st.env.get i, o.st.storage.get (f := "held") rfl)
  | .error _ => none

/-- **Finding, in the elaborated `receive` arm and not in the pattern.** With and without the funds
for its payment of `1` the source runs `receive` and sets `ok`. The pattern keeps the storage and
returns `true` only with the funds, as the EVM does. -/
theorem to_receiver : ∀ funded : Bool,
    let σ := start Receiver (if funded then ⟨1, rfl⟩ else ⟨0, rfl⟩)
    seen (.there .here) (Prog.runR source σ) = some (true, .prim ⟨9, rfl⟩) ∧
    seen .here (Prog.runR (pattern Receiver) σ) = some (funded, .prim ⟨0, rfl⟩) := by
  decide +kernel

/-- A self-payment with no recorded outcome is accepted, also by a contract that declares no
`receive`, which on the EVM refuses it. -/
theorem no_receive : ∃ σ : State Holder [.val .bool], σ.tx.ext = [] ∧
    (ValueCall.stmt ⟨.here, .env .selfAddress rfl, .lit 1 rfl⟩).runR σ =
      .ok ⟨σ.setLocal .here (true : Bool), List.prefix_refl _⟩ :=
  ⟨(start Holder ⟨1, rfl⟩).push (t := .val .bool) false, rfl, to_self _ _ rfl (by decide +kernel)⟩

section
local instance : InContract := ⟨Receiver⟩
open scoped Scoped
/-- The calculus derives it: "the payment succeeds" is valid with no premise on the funds, and false
in the EVM for a contract that owns nothing. -/
theorem accepted : ⊨ᶠ dl!{ [ held = 0; (bool ok, ) = payable(address(this)).call{value: 1}("");
    uint r = held; assert(ok && r == 9); ] true } := by
  sol_prove
end
end Value

open Lean Elab Command in
run_elab do
  for (target, info) in (← getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      let dependencies ← collectAxioms target
      unless dependencies.all (fun name =>
          [``propext, ``Classical.choice, ``Quot.sound].contains name) do
        throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCallPatterns
