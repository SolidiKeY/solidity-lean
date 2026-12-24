import Solidity.Calculus.CheckedLinear
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the refund escrow

The port is `Benchmark/Defi/RefundEscrow.lean`, unchanged; its solvency is
`SumInvariants/RefundEscrow.lean`, whose run lemmas are used here.

* `close_total`, `enableRefunds_total`, `deposit_total`: `TotalSpec`s. Their diamond would also
  accept an exhausted run, but these bodies halt only by a revert. `deposit` is specified from
  its body on: `msg.value` is credited on entry, before it.
* `beneficiaryWithdraw_exact`, `withdraw_exact`: when the two paying bodies return, that they
  revert otherwise, and what they did, a payment to the contract itself included. They are
  theorems about `Prog.run`, not `TotalSpec`s: a transfer also needs its callee to take the
  payment (`State.canPay`, from the table `TTx.ext`). With the rest of the success condition as
  `requires`, the body does revert where it fails, but need not return where it holds, so there
  is no `TotalSpec` (`beneficiaryWithdraw_not_total`, `withdraw_not_total`). Any other `requires`
  that does not tell the callee's answers apart fails too (`not_total_of_same_requires`).
  `Prog.run` takes the callee to change nothing: no callback is modelled.
* `beneficiaryWithdraw_spec`: the obligation the port leaves open.
* `no_refund_after_close`, `no_release_after_enableRefunds`: one following call.
* `deposit_not_total_without_state`: the control.
-/

namespace Solidity.Examples.TotalSpecs.RefundEscrow

open Solidity.Examples.Benchmark.Defi.RefundEscrow MappingSum
open Solidity.Examples.SumInvariants.RefundEscrow (deposits phase owner accepts book
  withdraw_ends phaseIs phase_cell close_exact enableRefunds_exact)
open Solidity.Decide (ledgerAt)
open scoped Scoped
local instance : InContract := ⟨RefundEscrow⟩
attribute [local semireducible] Path.append Path.index

def closeCall : Fml RefundEscrow [] := dl!{ [ close(); ] true }
def enableCall : Fml RefundEscrow [] := dl!{ [ enableRefunds(); ] true }
def depositCall : Fml RefundEscrow [] := dl!{ [ deposit(p); ] true }
def releaseCall : Fml RefundEscrow [] := dl!{ [ beneficiaryWithdraw(); ] true }
def withdrawCall : Fml RefundEscrow [] := dl!{ [ withdraw(p); ] true }

/-! ## The state changes and the deposit -/

section General
variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-- An assignment to storage halts only by a revert (`Stmt.revOnly` leaves it out). -/
theorem assign_revertOnly {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

theorem cons_revertOnly {s : Stmt C Γ Γ'} {P : Prog C Γ' Γf}
    (hs : ∀ σ, (Stmt.run σ s).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have h : (s.runR σ).RevertOnly := hs σ
  unfold TRun.seq
  revert h
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e' => intro h e he; cases he; exact h _ rfl

/-- `require(a); require(b); l = r;` halts only by a revert. -/
theorem guarded_revertOnly {T : Ty} (a b : Val C Γ .bool) (l : Loc C Γ T) (r : Src C Γ T) :
    ∀ σ, (Prog.run σ (.cons (.require a) (.cons (.require b)
      (.cons (.assign l r) .nil)))).RevertOnly :=
  cons_revertOnly (Stmt.run_revertOnly _ rfl) (cons_revertOnly (Stmt.run_revertOnly _ rfl)
    (cons_revertOnly (assign_revertOnly l r) fun _ => .ok _))

/-- `TotalSpec.ofValid'` for a body shown to halt only by a revert. -/
theorem total_of_revertOnly {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hb : ∀ σ, (Prog.run σ body).RevertOnly)
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box))) :
    TotalSpec ret body req ens frame := by
  refine ⟨FunContract.ofValid' hn, fun σ hq => ?_⟩
  have h' := FunContract.ofValid' hr σ hq
  have hr := hb (ret.enterT σ).st
  revert h' hr
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- No total specification has a `requires` that reads the same in two frames, from one of which
the body returns and from the other of which it reverts. -/
theorem not_total_of_same_requires {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))} {σ τ : State C ps}
    (same : holds σ req ↔ holds τ req) (returns : ∃ o, Prog.run (ret.enterT σ).st body = .ok o)
    (reverts : Prog.run (ret.enterT τ).st body = .error .revert) :
    ¬ TotalSpec ret body req ens frame := by
  intro t
  by_cases hq : holds τ req
  · exact TotalSpec.not_of_reverts τ hq ⟨_, reverts, .inl rfl⟩ t
  · obtain ⟨_, he, _⟩ := t.revert σ (mt same.1 hq)
    obtain ⟨o, ho⟩ := returns
    rw [ho] at he; cases he
end General

/-- The owner calls, in state 0. -/
abbrev activeOwner : Fml RefundEscrow [] := cdlIn![]{ msg.sender == owner ∧ state == 0 }
/-- `owner`, `beneficiary` and every credit stay. -/
abbrev keepsAll : Fml RefundEscrow Olds :=
  cdlIn![old, oldNet]{ find(storage, owner) = find(old, owner) ∧
    find(storage, beneficiary) = find(old, beneficiary) ∧
      (∀ uint k; find(storage, deposits[k]) = find(old, deposits[k])) }

/-- `close` returns exactly when the owner calls it in state 0, in state 2, else it reverts. -/
theorem close_total :
    TotalSpec (call_part% 1 closeCall) (call_part% 2 closeCall) activeOwner
      cdlIn![old, oldNet]{ find(storage, state) = 2 } keepsAll := by
  refine total_of_revertOnly (args := call_part% 0 closeCall) (guarded_revertOnly _ _ _ _) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `enableRefunds` returns exactly when the owner calls it in state 0, in state 1, else it
reverts. -/
theorem enableRefunds_total :
    TotalSpec (call_part% 1 enableCall) (call_part% 2 enableCall) activeOwner
      cdlIn![old, oldNet]{ find(storage, state) = 1 } keepsAll := by
  refine total_of_revertOnly (args := call_part% 0 enableCall) (guarded_revertOnly _ _ _ _) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `deposit(payee)` returns exactly when the owner calls it in state 0 and the credit plus
`msg.value` is a `uint` (written with a subtraction that cannot underflow). -/
theorem deposit_total :
    TotalSpec (call_part% 1 depositCall) (call_part% 2 depositCall)
      cdlIn![uint se1]{ msg.sender == owner ∧ state == 0 ∧
        deposits[se1] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value }
      cdlIn![uint se1, old, oldNet]{ find(storage, state) = 0 ∧
        find(storage, deposits[se1]) = find(old, deposits[se1]) + msg.value }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = find(old, owner) ∧
        find(storage, beneficiary) = find(old, beneficiary) ∧
          (∀ uint k; (k != se1 → find(storage, deposits[k]) = find(old, deposits[k]))) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 depositCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `7`'s deposit from the owner `1` in state 1. -/
def refundingDeposit : State RefundEscrow [.val .uint] :=
  { storage := book ⟨1, rfl⟩ ⟨1, rfl⟩, H := [], heap := Heap.empty, env := (⟨7, rfl⟩, ()),
    tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩ } }

/-- **Control**: without the condition on the state, no `ensures` and frame make `deposit`'s
specification total. -/
theorem deposit_not_total_without_state (ens frame) :
    ¬ TotalSpec (call_part% 1 depositCall) (call_part% 2 depositCall)
      cdlIn![uint se1]{ msg.sender == owner ∧
        deposits[se1] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value }
      ens frame := by
  refine TotalSpec.not_of_reverts refundingDeposit
    ⟨by rw [holds_eq]; decide +kernel, by rw [holds_eq]; decide +kernel⟩
    (deposit_total.revert refundingDeposit fun h => absurd h.2.1 ?_)
  rw [holds_eq]; decide +kernel

/-! ## The payments, at run level -/

abbrev beneficiary : SRef RefundEscrow (.prim .uint) := .ofRoot "beneficiary" rfl
/-- What a `uint` slot holds, as a word. -/
def word (s : Storage RefundEscrow) (p : SRef RefundEscrow (.prim .uint)) : Word :=
  ⟨readWord s p, decide_eq_true (bounds s p)⟩
/-- `τ` is `σ` after a payment of `amt` to `k`: one to the contract itself moves nothing. -/
def Moved {Γ Δ : Ctx} (σ : State RefundEscrow Γ) (τ : State RefundEscrow Δ) (k amt : Word) : Prop :=
  τ.selfBalance.val = (if k = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - amt.val) ∧
  ∀ a, ledgerAt τ.net a = if a = k ∧ k ≠ σ.tx.selfAddress then ledgerAt σ.net a - amt.val else ledgerAt σ.net a

theorem moved_pay {Γ : Ctx} {σ : State RefundEscrow Γ} {k amt : Word}
    (h : amt.val ≤ σ.selfBalance.val) : Moved σ (σ.pay k amt.1) k amt := by
  refine ⟨pay_balance h, fun a => ?_⟩
  unfold State.pay ledgerAt; simp only [← Subtype.ext_iff]
  by_cases hs : k = σ.tx.selfAddress
  · simp [hs]
  · simp only [if_neg hs, Close.lookupBy_setBy_int]
    by_cases ha : a = k <;> simp [ha, hs]

theorem release_ends (σ : State RefundEscrow []) :
    Ends σ (Prog.runC (call_part% 2 releaseCall)) (decide (readWord σ.storage phase = 2) &&
      σ.canPay (word σ.storage beneficiary) σ.selfBalance) := by
  obtain ⟨b, hb, e⟩ := evalRoot (σ := σ) (C := RefundEscrow) (name := "beneficiary") rfl
  cases (Subtype.ext e : b = word σ.storage beneficiary)
  exact Ends.require phaseIs (Ends.last (Ends.transfer hb rfl))

/-- `Ends.callVoid` and `Ends.last` read backwards: how the only call of a program ends says how
its body does. -/
theorem ends_body {C : Contract} {Γ ps Γf : Ctx} {σ : State C Γ} {args : Args C Γ ps}
    {a : TEnv C σ.H ps} {ext : Ext ([] ++ ps) Γf} {body : TStep C ([] ++ ps) Γf} {c : Bool}
    (ha : args.evalT σ = .ok a)
    (h : Ends σ (TRun.seq (TRun.call args (.rets .nil) ext body) TRun.nil) c) :
    Ends (σ.withEnv a) body c := by
  unfold Ends TRun.seq TRun.call at *; rw [ha, ok_bind] at h
  dsimp only [CallRet.enterT, RetBinders.enterT] at h
  revert h; cases body (σ.withEnv a) <;> exact id

/-- `withdraw_ends`, of the body in its own frame. -/
theorem withdraw_body_ends (σ : State RefundEscrow [.val .uint]) :
    let p := deposits.entry σ.storage σ.env.1
    Ends σ (Prog.runC (call_part% 2 withdrawCall))
      (decide (σ.tx.msgSender.val = readWord σ.storage owner) &&
        (decide (readWord σ.storage phase = 1) &&
          (decide (p.val ≤ σ.selfBalance.val) && accepts σ σ.env.1 p))) :=
  ends_body (ps := [.val .uint])
    (σ := σ.withEnv (Δ := [.oldNet, .old, .val .uint]) (σ.net, σ.storage, σ.env.1, ()))
    (a := (σ.env.1, ())) rfl (withdraw_ends _)

private abbrev quiet : StateInv RefundEscrow := ⟨fun _ => True, false⟩
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))

/-- **`beneficiaryWithdraw`** returns exactly in state 2 with a callee that takes the payment,
otherwise it reverts; it writes no storage and pays the whole balance. -/
theorem beneficiaryWithdraw_exact (σ : State RefundEscrow []) :
    let run := Prog.run σ (call_part% 2 releaseCall)
    let b := word σ.storage beneficiary
    ((∃ o, run = .ok o) ↔ readWord σ.storage phase = 2 ∧ accepts σ b σ.selfBalance = true) ∧
    ((¬ ∃ o, run = .ok o) → run = .error .revert) ∧
    ∀ o, run = .ok o → o.st.storage = σ.storage ∧ Moved σ o.st b σ.selfBalance := by
  intro run b
  have h := release_ends σ
  rw [← Prog.runR_eq] at h
  refine ⟨h.iff.1.trans ?_, h.iff.2, AfterC.run (J := quiet)
    (Q := fun t => t.storage = σ.storage ∧ Moved σ t b σ.selfBalance) ?_⟩
  · have : σ.canPay b σ.selfBalance = accepts σ b σ.selfBalance := by
      show (decide _ && _) = _; rw [decide_eq_true (Int.le_refl _)]; rfl
    rw [Bool.and_eq_true, decide_eq_true_eq, this]
  · step requireTrue; intro _
    step transferPaid; intro addr amt hb ha hp; cases ha
    obtain ⟨v, hv, e⟩ := evalRoot (σ := σ) (C := RefundEscrow) (name := "beneficiary") rfl
    cases hb.symm.trans hv; cases (Subtype.ext e : addr = b)
    exact .nil ⟨rfl, moved_pay (Int.le_refl _)⟩

/-- What `withdraw(k)` did, from `σ` to `τ`: `k`'s credit is cleared and paid, and the state,
`owner`, `beneficiary` and every other credit stay. -/
structure Refunded {Γ Δ : Ctx} (σ : State RefundEscrow Γ) (τ : State RefundEscrow Δ) (k : Word) :
    Prop where
  cleared : readWord τ.storage (deposits.cell k) = 0
  others : ∀ j, j ≠ k →
    readWord τ.storage (deposits.cell j) = readWord σ.storage (deposits.cell j)
  phase : readWord τ.storage phase = readWord σ.storage phase
  owner : readWord τ.storage owner = readWord σ.storage owner
  beneficiary : readWord τ.storage beneficiary = readWord σ.storage beneficiary
  moved : Moved σ τ k (deposits.entry σ.storage k)

/-- **`withdraw(payee)`** returns exactly when the owner calls it in state 1, the balance covers
the credit and the callee takes it, and otherwise reverts; what it did is `Refunded`. -/
theorem withdraw_exact (σ : State RefundEscrow [.val .uint]) :
    let run := Prog.run σ (call_part% 2 withdrawCall)
    let k : Word := σ.env.1
    let p := deposits.entry σ.storage k
    ((∃ o, run = .ok o) ↔ σ.tx.msgSender.val = readWord σ.storage owner ∧
      readWord σ.storage phase = 1 ∧ p.val ≤ σ.selfBalance.val ∧ accepts σ k p = true) ∧
    ((¬ ∃ o, run = .ok o) → run = .error .revert) ∧ ∀ o, run = .ok o → Refunded σ o.st k := by
  intro run k p
  have h := withdraw_body_ends σ
  rw [← Prog.runR_eq] at h
  refine ⟨h.iff.1.trans ?_, h.iff.2, AfterC.run (J := quiet) (Q := (Refunded σ · k)) ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact Iff.rfl
  · step requireTrue; intro _
    step requireTrue; intro _
    step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
    step assignVal; intro r v t hr hv hs; cases hr; cases hv
    step transferPaid; intro addr amt hr ha hp; cases hr; cases ha
    replace hs : σ.storage.save (deposits.cell k) (.prim ⟨0, rfl⟩) = some t := hs
    have hm := moved_pay (k := k) (of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1)
    refine .nil ⟨(read_save hs : readWord t _ = _), fun j hj => ?_,
      (phase_cell hs : readWord t _ = _),
      (read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs : readWord t _ = _),
      (read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs : readWord t _ = _), hm⟩
    refine (read_frame ?_ hs : readWord t _ = _)
    unfold SRef.labels
    change Theory.diverges [.root "deposits", .key ⟨.uint, k⟩] [.root "deposits", .key ⟨.uint, j⟩]
      = true
    simp [Theory.diverges, Ne.symm hj]

/-! ### Why these two have no total specification -/

/-- State `n`, owner `1`, `5` recorded for `7`; the contract `9` holds `5`, and its external calls
end as `ext` says. -/
def called (n : Word) (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    State RefundEscrow [.val .uint] :=
  { storage := book ⟨1, rfl⟩ n, H := [], heap := Heap.empty, env := (⟨7, rfl⟩, ()),
    selfBalance := ⟨5, rfl⟩, tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩, ext } }

/-- `requires state == 2` makes no total specification of `beneficiaryWithdraw`: it reads the same
in two states that differ in `TTx.ext` alone, and in one of them the callee refuses. -/
theorem beneficiaryWithdraw_not_total (ens frame) :
    ¬ TotalSpec (call_part% 1 releaseCall) (call_part% 2 releaseCall) cdlIn![]{ state == 2 }
      ens frame := by
  refine not_total_of_same_requires (σ := (called ⟨2, rfl⟩ []).withEnv ())
    (τ := (called ⟨2, rfl⟩ [(sendKey ⟨0, rfl⟩ ⟨5, rfl⟩, .other [])]).withEnv ()) Iff.rfl
    ((beneficiaryWithdraw_exact _).1.2 (by decide +kernel))
    ((beneficiaryWithdraw_exact _).2.1 fun h =>
      absurd ((beneficiaryWithdraw_exact _).1.1 h) (by decide +kernel))

/-- The same for `withdraw`, its `requires` the success condition but for the callee's answer. -/
theorem withdraw_not_total (ens frame) :
    ¬ TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall)
      cdlIn![uint se1]{ msg.sender == owner ∧ state == 1 ∧ deposits[se1] <= selfBalance }
      ens frame := by
  refine not_total_of_same_requires (σ := called ⟨1, rfl⟩ [])
    (τ := called ⟨1, rfl⟩ [(sendKey ⟨7, rfl⟩ ⟨5, rfl⟩, .other [])]) Iff.rfl
    ((withdraw_exact _).1.2 (by decide +kernel))
    ((withdraw_exact _).2.1 fun h => absurd ((withdraw_exact _).1.1 h) (by decide +kernel))

/-! ## The port's open obligation -/

/-- The port's `beneficiaryWithdraw_obligation` is provable. `sol_prove` leaves one leaf, which
`sol_close` does not close: after `pay(beneficiary, selfBalance)`, `selfBalance = 0` unless the
beneficiary is the contract. It is read off `State.pay` here. -/
theorem beneficiaryWithdraw_spec : ⊢ beneficiaryWithdraw_obligation := by
  sol_prove
  sol_leaf
  sol_close_unwrap_th; intro σ; sol_close_eval; sol_close_landed
  intro _ _ _ _ _ _ _ _ _ x₁ x₂ x₃ hs x₄ x₅ _ _ _ x₆ _ _ _ _
  refine ⟨hs, fun hne => ?_⟩
  have e : x₆.val.glob = σ.glob := x₆.glob_eq.trans (x₅.glob_eq.trans (x₄.glob_eq.trans
    (x₃.glob_eq.trans (x₂.glob_eq.trans x₁.glob_eq))))
  have hb : x₆.val.selfBalance = σ.selfBalance := congrArg (·.selfBalance) e
  have ht : x₆.val.tx = σ.tx := congrArg (·.tx) e
  unfold State.pay
  dsimp only
  rw [hb, ht, if_neg hne, Int.sub_self]; rfl

/-! ## One call after another -/

/-- **After `close` no refund succeeds**: `withdraw` reverts from every state with the storage
`close` left, whoever calls, for any payee. -/
theorem no_refund_after_close {σ : State RefundEscrow _} {o}
    (run : Prog.run σ sumCall[RefundEscrow]{ close } = .ok o) (τ : State RefundEscrow _)
    (next : τ.storage = o.st.storage) :
    Prog.run τ (call_part% 2 withdrawCall) = .error .revert := by
  have h : readWord o.st.storage phase = 2 := (close_exact quiet σ).run o run
  refine (withdraw_exact τ).2.1 fun hr => ?_
  have := ((withdraw_exact τ).1.1 hr).2.1
  rw [next] at this; omega

/-- **After `enableRefunds` no `beneficiaryWithdraw` succeeds**, likewise. -/
theorem no_release_after_enableRefunds {σ : State RefundEscrow _} {o}
    (run : Prog.run σ sumCall[RefundEscrow]{ enableRefunds } = .ok o) (τ : State RefundEscrow _)
    (next : τ.storage = o.st.storage) :
    Prog.run τ (call_part% 2 releaseCall) = .error .revert := by
  have h := ((enableRefunds_exact quiet σ).run o run).1
  refine (beneficiaryWithdraw_exact τ).2.1 fun hr => ?_
  have := ((beneficiaryWithdraw_exact τ).1.1 hr).1
  rw [next] at this; omega

/-- Uses every result above, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @close_total; have := @enableRefunds_total; have := @deposit_total
  have := @deposit_not_total_without_state; have := @beneficiaryWithdraw_exact
  have := @withdraw_exact; have := @beneficiaryWithdraw_not_total; have := @withdraw_not_total
  have := @beneficiaryWithdraw_spec; have := @no_refund_after_close
  have := @no_release_after_enableRefunds; trivial
/-- info: 'Solidity.Examples.TotalSpecs.RefundEscrow.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned

end Solidity.Examples.TotalSpecs.RefundEscrow
