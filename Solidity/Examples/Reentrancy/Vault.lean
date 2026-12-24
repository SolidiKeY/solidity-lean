import Solidity.Calculus.FunContract
import Solidity.Examples.SumInvariants.Operations
import Solidity.Examples.Reentrancy.Locked
import Solidity.Examples.Reentrancy.NoLock

/-!
# An ether vault that pays before or after its bookkeeping

A vault keeps one `credit`, paid to whoever calls `withdraw()` (the contract does not name its
owner), and the `total` of all credits, the other ones not modelled.

* `PayFirst.withdraw` pays, then clears the credit.  `PayFirst.paidF` ("the caller is paid at
  most the credit") holds without callbacks (`PayFirst.paid_noCallback`) and fails when the
  callee may call the vault's own entries (`PayFirst.paid_not_nonReentrant`): from `start`, one
  re-entrant `withdraw()` pays the credit of `5` twice, the second time out of the other credits.
  It does not keep `inv` at the callback (`PayFirst.violated`).
* `PayLast.withdraw` clears the credit, then pays.  It keeps `inv` at the callback and at the
  end, for every callee that keeps `inv` (`PayLast.keeps_any`).  `PayLast.paidF`, the property
  that fails above, holds when the callee may call this vault's own entries
  (`PayLast.paid_nonReentrant`).  Its payment is its last statement, so what holds at the end is
  what the callee kept.
* `deposit` keeps `inv` (`deposit_keeps`), the balance booked before the body as the EVM does; a
  value the balance cannot hold is no transaction.

**What the model does not track about the callee.**

* Its code, its gas and its own state.  In particular `transfer` hands over control whatever the
  2300 gas stipend would allow (`TransferSem.withCallback`).
* Under `any`, which calls it makes: only that `inv` holds when it returns.
* Under `nonReentrant R`, how its calls nest.  The callee runs entries of `R` one after another,
  each with any sender, no value and the vault's address; a payment inside such an entry hands
  over to a callee of the model `any`, which may leave any state that keeps the invariant in
  force (`.top` for the two `paidF`, so any state at all).  The run that refutes `PayFirst.paidF`
  does not use that freedom: its inner callee changes nothing.
* Under `nonReentrant R`, any ether it sends: a re-entrant `deposit()` brings none, and neither
  does a forced transfer.  `PayLast.paid_nonReentrant` relies on this: the credit has no owner, so
  a funded re-entrant `deposit()` would be a new credit that the callee could withdraw.

No entry takes a lock, so `nonReentrant` restricts the callee to the vault's entries and turns
none of them away.
-/

namespace Solidity.Examples.Reentrancy.Vault

open Semantics
open DeferredSource.Callback (ofRes_eq_ok)
open scoped Scoped

/-- The credit of the caller, and the total of all credits. -/
def Vault : Contract := contract!{ uint credit; uint total; }

local instance : InContract := ⟨Vault⟩

/-- The vault's entries. -/
inductive Entry where
  | deposit
  | withdraw
deriving DecidableEq

/-- `deposit()`, payable: the value is in the balance before the body runs. -/
def deposit : Prog Vault [] [] := sol{ credit += msg.value; total += msg.value; }

/-- `withdraw()`, paying before the bookkeeping. -/
def PayFirst.withdraw : Prog Vault [] [.val .uint] :=
  sol{ uint amt = credit; require(amt > 0); payable(msg.sender).transfer(amt);
    credit = 0; total -= amt; }

/-- `withdraw()`, paying after the bookkeeping. -/
def PayLast.withdraw : Prog Vault [] [.val .uint] :=
  sol{ uint amt = credit; require(amt > 0); credit = 0; total -= amt;
    payable(msg.sender).transfer(amt); }

/-- The callers restricted to `deposit()` and the given `withdraw()` (its local popped by a
block); no entry is guarded. -/
def entries (withdraw : Prog Vault [] [.val .uint]) : Reentry Vault where
  Entry := Entry
  body
    | .deposit => deposit
    | .withdraw => .cons (.block withdraw) .nil
  guarded := fun _ => false
  held := fun _ => False

/-- **The accounting invariant**: the credit is part of the total, and the balance covers it. -/
def inv : Invariant Vault :=
  ⟨dl!{ credit <= total ∧ total <= address(this).balance }, rfl⟩

/-! ## The claims -/

/-- **The claim refuted** (`PayFirst.paid_not_nonReentrant`), "the caller is paid at most the
credit": over `withdraw()`, the caller's ledger entry
(paid in less paid out) falls by at most the credit `c` it started with. -/
def PayFirst.paidF : Fml Vault [] := dl!{ ∀ uint c; (credit == c → { oldNet := net }
  [ uint amt = credit; require(amt > 0); payable(msg.sender).transfer(amt);
    credit = 0; total -= amt; ]
    net(oldNet, msg.sender) - c <= net(msg.sender)) }

/-- `PayFirst.paidF` for `PayLast.withdraw`. -/
def PayLast.paidF : Fml Vault [] := dl!{ ∀ uint c; (credit == c → { oldNet := net }
  [ uint amt = credit; require(amt > 0); credit = 0; total -= amt;
    payable(msg.sender).transfer(amt); ]
    net(oldNet, msg.sender) - c <= net(msg.sender)) }

/-- **The claim refuted** (`PayFirst.keeps_not_staticOnly`): `PayFirst.withdraw` keeps `inv`. -/
def PayFirst.keepsF : Fml Vault [] := dl!{
  credit <= total ∧ total <= address(this).balance →
    [ uint amt = credit; require(amt > 0); payable(msg.sender).transfer(amt);
      credit = 0; total -= amt; ]
      (credit <= total ∧ total <= address(this).balance) }

/-- `PayLast.withdraw` keeps the invariant. -/
def PayLast.keepsF : Fml Vault [] := dl!{
  credit <= total ∧ total <= address(this).balance →
    [ uint amt = credit; require(amt > 0); credit = 0; total -= amt;
      payable(msg.sender).transfer(amt); ]
      (credit <= total ∧ total <= address(this).balance) }

/-- `deposit()` keeps the invariant: assumed before the value arrives, owed after the body. -/
def depositKeepsF : Fml Vault [] := dl!{
  credit <= total ∧ total <= address(this).balance →
    { selfBalance := selfBalance + msg.value }
    [ credit += msg.value; total += msg.value; ]
      (credit <= total ∧ total <= address(this).balance) }

/-- Each formula's program is the entry's body (under `paidF`'s binders, weakened). -/
theorem formulas_body :
    (∃ x a U φ, PayFirst.paidF =
      .all x .uint (.imp a (.upd .box U (.modal .box
        (PayFirst.withdraw.wk (.nilTo [.oldNet, .val .uint])).2.2 .nil φ)))) ∧
    (∃ x a U φ, PayLast.paidF =
      .all x .uint (.imp a (.upd .box U (.modal .box
        (PayLast.withdraw.wk (.nilTo [.oldNet, .val .uint])).2.2 .nil φ)))) ∧
    (∃ a φ, PayFirst.keepsF = .imp a (.modal .box PayFirst.withdraw .nil φ)) ∧
    (∃ a φ, PayLast.keepsF = .imp a (.modal .box PayLast.withdraw .nil φ)) ∧
    ∃ a U φ, depositKeepsF = .imp a (.upd .box U (.modal .box deposit .nil φ)) :=
  ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, _, _, _, rfl⟩

/-! ## Paying first -/

/-- `Vault`'s storage: `credit`, `total`. -/
def vaultSt (c t : PrimTy.uint.Denote) : Storage Vault :=
  .cons (.prim c) (.cons (.prim t) .nil)

/-- A credit of `5` in a total of `10`, all of it funded; `7` calls the vault at `1`. -/
def start : State Vault [] :=
  { storage := vaultSt ⟨5, rfl⟩ ⟨10, rfl⟩, H := [], heap := Heap.empty, env := (),
    selfBalance := ⟨10, rfl⟩, tx := { msgSender := ⟨7, rfl⟩, selfAddress := ⟨1, rfl⟩ } }

/-- The start state is a legal one: the invariant holds there. -/
theorem start_inv : holds start inv.fml := ⟨rfl, rfl⟩

/-- Without callbacks the caller is paid at most the credit. -/
theorem PayFirst.paid_noCallback : ⊨ᶠ dl!{ ∀ uint c; (credit == c → { oldNet := net }
    [ uint amt = credit; require(amt > 0); payable(msg.sender).transfer(amt);
      credit = 0; total -= amt; ]
      net(oldNet, msg.sender) - c <= net(msg.sender)) } := by
  sol_symex
  sol_close

/-- **The callback**: called back when the first payment of `5` is booked, `7` calls
`withdraw()` again.  The credit is still `5`, so it is paid `5` more; the inner callee
changes nothing. -/
theorem PayFirst.callback {g : State Vault []} (hs : g.storage = start.storage)
    (hn : g.net = [(⟨7, rfl⟩, -5)]) (hb : g.selfBalance = ⟨5, rfl⟩) (ht : g.tx = start.tx) :
    (entries PayFirst.withdraw).Reach (Invariant.top.fml.stateInv true) g
      (g.havoc (vaultSt ⟨0, rfl⟩ ⟨5, rfl⟩) [(⟨7, rfl⟩, -10)] ⟨0, rfl⟩) := by
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := g
  cases hs; cases hn; cases hb; cases ht
  refine .tail (.refl _) ⟨.withdraw, .inl rfl, start.tx, _, rfl, rfl,
    (ExecPM.cons (M := .any) (J := Invariant.top.fml.stateInv true) (.block rfl
      (.cons (NoLock.execOfRun rfl rfl)
      (.cons (NoLock.execOfRun rfl rfl)
        (.cons (ExecSM.transferResume (st := start.storage) (nt := [(⟨7, rfl⟩, -10)])
            (sb := ⟨0, rfl⟩) rfl rfl (by exact trivial) (by exact trivial) (by exact trivial))
          (.cons (NoLock.execOfRun rfl rfl) (.cons (NoLock.execOfRun rfl rfl) .nil))))))
      .nil).toExecP, rfl⟩

/-- **The property fails at `start`** when the callee may call the vault's entries: it is
paid `10` against a credit of `5`. -/
theorem PayFirst.paid_fails : ¬ holdsR (.nonReentrant (entries PayFirst.withdraw))
    Invariant.top.fml true start PayFirst.paidF := by
  intro h
  have H := (Upd.afterT_applyV _ _ _ _).1 (h ⟨5, rfl⟩ rfl)
    ((start.push (t := .val .uint) ⟨5, rfl⟩).push (t := .oldNet) start.net) rfl
    (fun i => by
      cases i with
      | here => rfl
      | there i => cases i with | here => rfl | there i => cases i) _
    (.cons (NoLock.execOfRun rfl rfl) (.cons (NoLock.execOfRun rfl rfl)
      (.cons (ExecSM.transferResume rfl rfl trivial trivial (PayFirst.callback rfl rfl rfl rfl))
        (.cons (NoLock.execOfRun rfl rfl) (.cons (NoLock.execOfRun rfl rfl) .nil)))))
    _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H
  exact absurd H (by with_unfolding_all decide)

/-- **Refuted when the callee may call the vault's entries.** -/
theorem PayFirst.paid_not_nonReentrant :
    ¬ ValidM (.nonReentrant (entries PayFirst.withdraw)) (.withCallback .top) PayFirst.paidF :=
  fun h => PayFirst.paid_fails (h start)

/-- **Control**: from `start`, where the invariant holds, control leaves for the callee with
the invariant broken, in the runs of every caller model: `5` is paid out and still in the total.
(`ValidM .none` reads the deterministic run instead, which owes nothing at the callback.) -/
theorem PayFirst.violated (M : CallerModel Vault) :
    ExecPM M (inv.fml.stateInv true) start PayFirst.withdraw .violated := by
  refine .cons (o := .violated) (NoLock.execOfRun rfl rfl) (.cons (o := .violated)
    (NoLock.execOfRun rfl rfl) (.violated (.transferViolated rfl rfl fun h => ?_)))
  exact absurd h.2 (by with_unfolding_all exact fun h => nomatch h)

/-- So paying first does not keep the invariant, even against a callee that only reads. -/
theorem PayFirst.keeps_not_staticOnly :
    ¬ ValidM .staticOnly (.withCallback inv) PayFirst.keepsF :=
  fun h => h start start_inv _ (PayFirst.violated _)

/-! ## Paying last -/

/-- Before the payment of `amt`, the balance covers the total and `amt`. -/
def funded : Fml Vault [.val .uint] := cdlIn[Vault | uint amt]{
  find(storage, credit) <= find(storage, total) ∧ amt <= selfBalance - find(storage, total) }

/-- A payment of `amt` from a `funded` state leaves the invariant. -/
theorem pay_funded (τ : State Vault [.val .uint]) (h : holds τ funded) :
    holds τ (.upd .box (Upd.nil.snoc (UpdElem.payTo (.env .msgSender rfl) (.local .here)))
      (Fml.closedAt inv.fml)) := by
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := τ
  cases st with
  | cons a rest =>
  cases rest with
  | cons b rest =>
  cases rest
  cases a with | prim c =>
  cases b with | prim t =>
  obtain ⟨amt, ⟨⟩⟩ := env
  simp only [holds]
  rw [Upd.afterT_applyV]
  intro σ' hg _
  obtain ⟨st', H', heap', env', net', sb', tx'⟩ := σ'
  have es : st' = vaultSt c t := congrArg State.storage hg
  have eb : sb' = if tx.msgSender.1 = tx.selfAddress.1 then sb
      else uintOfNat (sb.1 - amt.1).toNat := congrArg State.selfBalance hg
  have h2 : ((PrimTy.ofInt? .uint (sb.1 - t.1)).bind fun v : PrimTy.uint.Denote =>
      some (decide (amt.1 ≤ v.1))) = some true := h.2
  have goal : t.1 ≤ sb'.1 := by
    have := PrimTy.uint_nonneg amt
    have hb := sb.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at hb
    simp only [PrimTy.ofInt?] at h2
    split at h2
    · have h2 : amt.1 ≤ sb.1 - t.1 := by simpa using h2
      subst eb
      split
      · omega
      · rw [uintOfNat_val (by omega)]; omega
    · cases h2
  subst es
  refine (holdsC_iff_holds (I := inv.fml) (pay := true) _ rfl _).1
    ((holdsC_closedAt_iff inv.fo inv.noTransfer _).2 ⟨h.1, ?_⟩)
  show some (decide (t.1 ≤ sb'.1)) = some true
  simpa using goal

/-- `PayLast.keepsF` in the calculus with callbacks: the invariant is owed at the payment
(`pay_funded`), and after it nothing is left to run. -/
theorem PayLast.keepsC : ValidC inv dl!{
    credit <= total ∧ total <= address(this).balance →
      [ uint amt = credit; require(amt > 0); credit = 0; total -= amt;
        payable(msg.sender).transfer(amt); ]
        (credit <= total ∧ total <= address(this).balance) } := by
  apply ProvesC.fmlValid
  apply ProvesC.intro
  apply ProvesC.bind (.key .localValueDeclInitDrop) rfl rfl
  apply ProvesC.update (.key .storageRootReadSelect) rfl
  apply ProvesC.unfold (.key .requireConditionCapture) rfl rfl
  apply ProvesC.bind (.key .localValueDeclInitDrop) rfl rfl
  apply ProvesC.update (.key .binopAssignment) rfl
  apply ProvesC.split (.key .requireSimple)
  · apply ProvesC.updIntro
    apply ProvesC.updIntro
    apply ProvesC.update (.key .storageRootWriteStore) rfl
    apply ProvesC.update (.key .storageRootOpAssign) rfl
    apply ProvesC.callback .transferWithCallbackBox
    · refine ProvesC.plain (.closeHolds (fun σ =>
        Hyps.wrap_mono _ pay_funded σ (Proves.sound (R := .all) ?_ σ)) rfl) rfl
      sol_leaf
      sol_close
    · exact ProvesC.plain Proves.assumeInv rfl
  · apply ProvesC.done (.key .revertBox) rfl
    refine ProvesC.plain ?_ rfl
    sol_prove (steps := 128)

/-- **Paying last keeps the invariant, at the callback and after `withdraw()`**, for every
callee that keeps it. -/
theorem PayLast.keeps_any : ValidM .any (.withCallback inv) PayLast.keepsF :=
  validM_any.2 PayLast.keepsC

/-- `PayLast.keeps_any` read at the callback: control never leaves with the invariant broken. -/
theorem PayLast.not_violated {σ : State Vault []} (h : holds σ inv.fml) :
    ¬ ExecPM .any (inv.fml.stateInv true) σ PayLast.withdraw .violated :=
  fun hr => PayLast.keeps_any σ h _ hr

/-- **`deposit()` keeps the invariant.** -/
theorem deposit_valid : ⊨ᶠ dl!{
    credit <= total ∧ total <= address(this).balance →
      { selfBalance := selfBalance + msg.value }
      [ credit += msg.value; total += msg.value; ]
        (credit <= total ∧ total <= address(this).balance) } := by
  sol_symex
  sol_close

/-- **`deposit()` keeps the invariant** under every caller model: it calls nobody. -/
theorem deposit_keeps (M : CallerModel Vault) : ValidM M (.withCallback inv) depositKeepsF :=
  ValidM.of_validT rfl fun σ => (holdsC_iff_holds _ rfl σ).2 (deposit_valid σ)

/-! ### Paying last, the caller is paid at most the credit -/

/-- Without callbacks the caller is paid at most the credit. -/
theorem PayLast.paid_noCallback : ⊨ᶠ dl!{ ∀ uint c; (credit == c → { oldNet := net }
    [ uint amt = credit; require(amt > 0); credit = 0; total -= amt;
      payable(msg.sender).transfer(amt); ]
      net(oldNet, msg.sender) - c <= net(msg.sender)) } := by
  sol_symex
  sol_close

/-- A run of a sequence that completes, split after its first statement. -/
theorem ExecP.ok_split {C : Contract} {J : StateInv C} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}
    {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {o : Out C σ.H Γ₂}
    (h : ExecP J σ (.cons s P) (.ok o)) :
    ∃ (o₁ : Out C σ.H Γ₁) (o₂ : Out C o₁.st.H Γ₂),
      ExecS J σ s (.ok o₁) ∧ ExecP J o₁.st P (.ok o₂) ∧ o.st = o₂.st := by
  obtain ⟨o₁, b, hs, hP, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ := CallbackUnwk.cons_cases J σ s P h
  · cases b with
    | ok o₂ => cases e; exact ⟨o₁, o₂, hs, hP, rfl⟩
    | halt _ => cases e
    | violated => cases e
  · cases e
  · cases e

/-- The credit is cleared. -/
def cleared (st : Storage Vault) : Prop := ∃ t, st = vaultSt ⟨0, rfl⟩ t

/-- A compound assignment to `total` writes that slot only. -/
theorem total_op {Γ : Ctx} {op : BinOp} {r : Simple Vault Γ .uint} {σ : State Vault Γ}
    {c t : PrimTy.uint.Denote} (hs : σ.storage = vaultSt c t) :
    MappingSum.After σ (TRun.opAssign op (.root "total" rfl) (.simple r)) fun τ =>
      ∃ v, compoundT op .uint t.1 (r.evalT σ).1 = some v ∧
        τ = σ.withStorage (vaultSt c v) := by
  refine SumInvariants.Operations.rootOp fun v st hv hw => ?_
  rw [hs] at hv hw
  cases hw
  exact ⟨v, hv, rfl⟩

/-- A compound assignment to `credit` writes that slot only. -/
theorem credit_op {Γ : Ctx} {op : BinOp} {r : Simple Vault Γ .uint} {σ : State Vault Γ}
    {c t : PrimTy.uint.Denote} (hs : σ.storage = vaultSt c t) :
    MappingSum.After σ (TRun.opAssign op (.root "credit" rfl) (.simple r)) fun τ =>
      ∃ v, compoundT op .uint c.1 (r.evalT σ).1 = some v ∧
        τ = σ.withStorage (vaultSt v t) := by
  refine SumInvariants.Operations.rootOp fun v st hv hw => ?_
  rw [hs] at hv hw
  cases hw
  exact ⟨v, hv, rfl⟩

/-- Adding zero. -/
theorem add_zero {x y v : PrimTy.uint.Denote} (hy : y.1 = 0)
    (h : compoundT .add .uint x.1 y.1 = some v) : v = x := by
  rw [hy] at h
  have h : PrimTy.ofInt? .uint (x.1 + 0) = some v := h
  rw [Int.add_zero] at h
  simp only [PrimTy.ofInt?, x.2, dite_true, Option.some.injEq] at h
  exact h.symm

/-- **With the credit cleared, an entry that completes changes nothing**: `withdraw()` reverts at
`require(amt > 0)`, and `deposit()` gets no value. -/
theorem PayLast.call_cleared {f : Entry} {g g' : State Vault []}
    (hc : cleared g.storage)
    (h : (entries PayLast.withdraw).Call (Invariant.top.fml.stateInv true) f g g') : g' = g := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := g
  cases ht
  obtain ⟨tx', o, -, hv, hr, he⟩ := h
  obtain ⟨sender, self, value, time, ext⟩ := tx'
  obtain ⟨v, hv'⟩ := value
  cases hv
  cases f with
  | deposit =>
    obtain ⟨o₁, o₂, h₁, h₂, e⟩ := ExecP.ok_split hr
    obtain ⟨o₃, o₄, h₃, h₄, e'⟩ := ExecP.ok_split h₂
    cases h₄
    obtain ⟨v, hv, e₁⟩ := credit_op rfl o₁ (ofRes_eq_ok.1 (ExecS.eq_run h₁ rfl).symm)
    cases add_zero rfl hv
    obtain ⟨w, hw, e₃⟩ := total_op (by rw [e₁]; rfl) o₃
      (ofRes_eq_ok.1 (ExecS.eq_run h₃ rfl).symm)
    rw [e₁] at hw
    cases add_zero rfl hw
    rw [he, e, e']
    show State.havoc _ o₃.st.storage o₃.st.net o₃.st.selfBalance = _
    rw [e₃, e₁]
    rfl
  | withdraw =>
    obtain ⟨o₁, -, hb, -, -⟩ := ExecP.ok_split hr
    generalize hc : COut.ok o₁ = c at hb
    cases hb with
    | det hf => exact absurd hf (by decide)
    | @block _ _ _ _ o _ hP =>
      cases o with
      | halt _ => cases hc
      | violated => cases hc
      | ok o =>
      obtain ⟨o₂, o₃, h₂, h₃, -⟩ := ExecP.ok_split hP
      obtain ⟨o₄, h₄⟩ := Locked.ExecP.ok_head h₃
      cases ExecS.eq_run h₂ rfl
      have e := ExecS.eq_run h₄ rfl
      revert e
      with_unfolding_all exact fun h => nomatch h

/-- With the credit cleared, no sequence of re-entrant calls changes anything. -/
theorem PayLast.reach_cleared {g g' : State Vault []}
    (h : (entries PayLast.withdraw).Reach (Invariant.top.fml.stateInv true) g g')
    (hc : cleared g.storage) : g' = g := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    cases ih
    obtain ⟨f, -, hf⟩ := hs
    exact PayLast.call_cleared hc hf

/-- `PayLast.reach_cleared` as the caller model reads it. -/
theorem PayLast.inert : (CallerModel.nonReentrant (entries PayLast.withdraw)).InertAt
    (Invariant.top.fml.stateInv true) cleared := by
  intro Γ σ st nt sb hc h
  have e := PayLast.reach_cleared h hc
  exact ⟨congrArg State.storage e, congrArg State.net e, congrArg State.selfBalance e⟩

/-- **Paying last, the caller is paid at most the credit** when the callee may call
this vault's own entries: at the payment the credit is cleared, so they change nothing. -/
theorem PayLast.paid_nonReentrant :
    ValidM (.nonReentrant (entries PayLast.withdraw)) (.withCallback .top) PayLast.paidF := by
  intro σ c hc
  have h := PayLast.paid_noCallback σ c hc
  refine Upd.afterT_imp h fun τ hτ => ?_
  refine holdsR_box_inert (I := .top) PayLast.inert
    (fun _ => by simp only [Invariant.top, holds]) rfl ?_ (fun _ => Iff.rfl) hτ
  refine ⟨fun h => (nomatch h), fun o₁ h₁ => ⟨fun h => (nomatch h), fun o₂ h₂ =>
    ⟨fun h => (nomatch h), fun o₃ h₃ => ⟨fun h => (nomatch h), fun o₄ h₄ =>
      ⟨fun _ => ?_, fun _ _ => trivial⟩⟩⟩⟩⟩
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := τ
  cases st with
  | cons a rest =>
  cases rest with
  | cons b rest =>
  cases rest
  cases a with | prim c =>
  cases b with | prim t =>
  injection h₁ with h₁; subst h₁
  have e₂ : o₂.st.storage = vaultSt c t := by
    obtain ⟨b, hb, h₂⟩ := tbind_ok_inv h₂
    cases b <;> cases h₂
    rfl
  clear h₂
  obtain ⟨⟨st, H, heap, env, net, sb, tx⟩, e⟩ := o₂
  cases e₂
  injection h₃ with h₃; subst h₃
  obtain ⟨v, -, e⟩ := total_op rfl o₄ h₄
  rw [e]
  exact ⟨v, rfl⟩

/-- info: 'Solidity.Examples.Reentrancy.Vault.PayFirst.paid_noCallback' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PayFirst.paid_noCallback
/-- info: 'Solidity.Examples.Reentrancy.Vault.PayFirst.paid_not_nonReentrant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PayFirst.paid_not_nonReentrant
/-- info: 'Solidity.Examples.Reentrancy.Vault.PayFirst.violated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PayFirst.violated
/-- info: 'Solidity.Examples.Reentrancy.Vault.PayFirst.keeps_not_staticOnly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PayFirst.keeps_not_staticOnly
/-- info: 'Solidity.Examples.Reentrancy.Vault.PayLast.keeps_any' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PayLast.keeps_any
/-- info: 'Solidity.Examples.Reentrancy.Vault.PayLast.not_violated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PayLast.not_violated
/-- info: 'Solidity.Examples.Reentrancy.Vault.deposit_keeps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_keeps
/-- info: 'Solidity.Examples.Reentrancy.Vault.PayLast.paid_nonReentrant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PayLast.paid_nonReentrant

end Solidity.Examples.Reentrancy.Vault
