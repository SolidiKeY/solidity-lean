import Solidity.Calculus.TotalRecursion.Frames
import Solidity.Examples.Benchmark.SolkeyOz.OZReentrancyGuard
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the reentrancy guard mock

Total specifications (`TotalSpec`) of the functions of the `OZReentrancyGuard` port
(`Examples/Benchmark/SolkeyOz/OZReentrancyGuard.lean`): `callback_total`,
`countLocalRecursive_total`, `guardedCheckEntered_total`, `unguardedCheckNotEntered_total`.
`NOT_ENTERED` and `ENTERED` are storage roots, so each specification ranges over every
value of them; none assumes the port's invariants.

* `entered_no_return`: with `_status == ENTERED` no call of the four returns.
* `two_callbacks`: two callbacks in sequence, by `callback_total` at the diamond, where the
  constants differ.
* `equal_constants`, `two_callbacks_needs_distinct`: with equal constants the second
  callback reverts, so `two_callbacks` needs its hypothesis `NOT_ENTERED != ENTERED`.

`sol_symex` stops at a recursive call, and `TotalSpec.ofValid'` takes bodies of `Prog.revOnly`
statements only (no `if`, storage assignment or call).  So the exceptional halves are proved
from `TRes.RevertOnly` lemmas below, and `countLocalRecursive` through `cutBody`, its body
with `revert();` for the recursive call, which runs alike (`recBody_run`): the call is made
with `_status == ENTERED`, where every frame above the bottom one reverts (`frame_reverts`).
-/

namespace Solidity.Examples.TotalSpecs.OZReentrancyGuard

open Solidity.Examples.Benchmark.SolkeyOz.OZReentrancyGuard
open scoped Scoped

local instance : InContract := ⟨OZReentrancyGuard⟩

/-! The four calls, for `call_part%` to read their bodies off. -/

def callbackCall : Fml OZReentrancyGuard [] := dl!{ [ callback(); ] true }
def recCall : Fml OZReentrancyGuard [] := dl!{ [ countLocalRecursive(m); ] true }
def guardedCall : Fml OZReentrancyGuard [] := dl!{ [ guardedCheckEntered(); ] true }
def unguardedCall : Fml OZReentrancyGuard [] := dl!{ [ unguardedCheckNotEntered(); ] true }

open Lean Elab Term Meta in
/-- `prog_part% φ`: the program of the modality `φ`. -/
elab "prog_part% " φ:term : term => do
  let e ← whnf (← elabTerm φ none)
  unless e.isAppOf ``Fml.modal do throwError "prog_part%: expected a modality"
  return e.getAppArgs[e.getAppArgs.size - 3]!

/-- One frame of `countLocalRecursive`: `k` frames left below it, the body `t`. -/
def frame (k : Nat) (t : Unit → Prog OZReentrancyGuard [.val .uint] [.val .uint]) :
    Prog OZReentrancyGuard [.val .uint] [.val .uint] :=
  (rec_frame% recCall "countLocalRecursive" ["countLocalRecursive" ↦ ()] :
    (Unit → Nat) → (Unit → Unit → Prog OZReentrancyGuard [.val .uint] [.val .uint]) →
      Prog OZReentrancyGuard [.val .uint] [.val .uint]) (fun _ => k) fun _ => t

/-- The body of the call `countLocalRecursive(m)`, `recDepth` frames deep. -/
abbrev recBody : Prog OZReentrancyGuard ([] ++ [.val .uint]) ([] ++ [.val .uint]) :=
  recUnroll Prog.recBase frame recDepth

/-! ## Programs that halt only by a revert, past `Prog.revOnly` -/

section RevertOnly

variable {C : Contract} {Γ Γ₁ Γ₂ Γ' ps rs Γf : Ctx} {σ : State C Γ}

theorem cons_revertOnly {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (hs : (Stmt.run σ s).RevertOnly)
    (hP : ∀ o, Stmt.run σ s = .ok o → (Prog.run o.st P).RevertOnly) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  unfold TRun.seq
  cases h : s.runR σ with
  | ok o => exact (hP o h).map' _
  | error e => intro e' he; cases he; exact hs e h

theorem ite_revertOnly {c : Val C Γ .bool} {thn : Prog C Γ Γ₁} {els : Prog C Γ Γ₂}
    (ht : (Prog.run σ thn).RevertOnly) (he : (Prog.run σ els).RevertOnly) :
    (Stmt.run σ (.ite c thn els)).RevertOnly := by
  refine (Val.evalT_revertOnly σ c).bind fun v => ?_
  split
  · exact ht.map' _
  · exact he.map' _

theorem call_revertOnly {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (h : ∀ a, (Prog.run (ret.enterT (σ.withEnv a)).st body).RevertOnly) :
    (Stmt.run σ (.call f args ret body)).RevertOnly :=
  (Args.evalT_revertOnly σ args).bind fun a => (h a).bind fun _ => TRes.RevertOnly.ok _

theorem assign_revertOnly {T : Ty} {l : Loc C Γ T} {r : Src C Γ T} :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

theorem block_revertOnly {P : Prog C Γ Γ₁} (h : (Prog.run σ P).RevertOnly) :
    (Stmt.run σ (.block P)).RevertOnly := h.map' _

/-- A sequence halts as its first statement does. -/
theorem cons_error {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {e : THalt}
    (h : Stmt.run σ s = .error e) : Prog.run σ (.cons s P) = .error e := by
  show TRun.seq s.runR P.runR σ = _
  simp only [TRun.seq, show s.runR σ = _ from h]

theorem block_error {P : Prog C Γ Γ₁} {e : THalt} (h : Prog.run σ P = .error e) :
    Stmt.run σ (.block P) = .error e := by
  show (Prog.run σ P).map _ = _
  rw [h]
  rfl

/-- A statement alone runs as the statement. -/
theorem run_single {s : Stmt C Γ Γ₁} : Prog.run σ (.cons s .nil) = Stmt.run σ s := by
  show TRun.seq s.runR TRun.nil σ = s.runR σ
  simp only [TRun.seq]
  cases s.runR σ <;> rfl

/-- A statement that halts only by a revert and has no end reverts. -/
theorem reverts_of_box {s : Stmt C Γ Γ₁} (hs : (Stmt.run σ s).RevertOnly)
    (h : holds σ (.modal .box (.cons s .nil) .nil .ff)) : Stmt.run σ s = .error .revert := by
  cases hr : Stmt.run σ s with
  | error e => rw [hs e hr]
  | ok o =>
    rw [holds_modal_iff] at h
    unfold Prog.runSt at h
    rw [run_single, hr] at h
    exact absurd h.1 fun hf => hf trivial

/-- Statements that run alike from `σ`, in sequence. -/
theorem cons_congr {s s' : Stmt C Γ Γ₁} {P P' : Prog C Γ₁ Γ₂} (hs : Stmt.run σ s = Stmt.run σ s')
    (hP : ∀ o, Stmt.run σ s = .ok o → Prog.run o.st P = Prog.run o.st P') :
    Prog.run σ (.cons s P) = Prog.run σ (.cons s' P') := by
  show TRun.seq s.runR P.runR σ = TRun.seq s'.runR P'.runR σ
  simp only [TRun.seq, ← show s.runR σ = s'.runR σ from hs]
  cases h : s.runR σ with
  | ok o => simp only [show P.runR o.st = P'.runR o.st from hP o h]
  | error => rfl

/-- An `if` whose first branches run alike from `σ`. -/
theorem ite_congr {c : Val C Γ .bool} {thn thn' : Prog C Γ Γ₁} {els : Prog C Γ Γ₂}
    (hx : thn.ext = thn'.ext) (h : Prog.run σ thn = Prog.run σ thn') :
    Stmt.run σ (.ite c thn els) = Stmt.run σ (.ite c thn' els) := by
  show TRun.ite c thn.ext thn.runR _ _ σ = TRun.ite c thn'.ext thn'.runR _ _ σ
  simp only [TRun.ite, hx, show thn.runR σ = thn'.runR σ from h]

/-- A block that declares no local, alone, runs as its statements. -/
theorem block_run {P : Prog C Γ Γ} (hx : P.ext = .refl) :
    Prog.run σ (.cons (.block P) .nil) = Prog.run σ P := by
  show TRun.seq (TRun.block P.ext P.runR) TRun.nil σ = P.runR σ
  simp only [TRun.seq, TRun.block, hx]
  cases P.runR σ <;> rfl

/-- A recursive call whose body reverts wherever it is entered reverts. -/
theorem callRec_error {f : Name} {d : Nat} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Unit → Prog C (rs ++ ps) (rs ++ ps)}
    (h : ∀ a, Prog.run (ret.enterT (σ.withEnv a)).st (body ()) = .error .revert) :
    Stmt.run σ (.callRec f d args ret body) = .error .revert := by
  show TRun.call args ret (body ()).ext (body ()).runR σ = _
  rw [TRun.call_eq]
  cases ha : args.evalT σ with
  | error e => rw [Args.evalT_revertOnly σ args e ha]; rfl
  | ok a =>
    show TRun.callFrom ret (body ()).ext (body ()).runR σ (ret.enterT (σ.withEnv a)) = _
    unfold TRun.callFrom
    rw [show (body ()).runR (ret.enterT (σ.withEnv a)).st = _ from h a]
    rfl

/-- A total specification of a call that returns nothing, for every caller, from
its obligations at the empty context: the diamond contract, a body that halts
only by a revert, and the box contract `¬requires → [ body ] false`. -/
theorem totalSpec_of {body : Prog C ([] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([] ++ (Olds ++ ps))}
    (hn : FunContract (Γ := []) .none body req (.and ens frame) .diamond)
    (hb : ∀ σ : State C ([] ++ ps), (Prog.run σ body).RevertOnly)
    (hr : FunContract (Γ := []) .none body (.not req) .ff .box) :
    TotalSpec (CallRet.none (Γ := Γ)) body req ens frame := by
  refine ⟨FunContract.forall_none hn _, fun σ hσ => ?_⟩
  have h' := hr σ hσ
  have hb := hb ((CallRet.none (Γ := [])).enterT σ).st
  show ∃ e, Prog.run ((CallRet.none (Γ := [])).enterT σ).st body = _ ∧ _
  revert h' hb
  cases Prog.run ((CallRet.none (Γ := [])).enterT σ).st body with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hb => ⟨e, rfl, .inl (hb e rfl)⟩

/-- A program that halts only by a revert returns where a diamond holds of it. -/
theorem returns_of_diamond {P : Prog C Γ Γ₁} {φ : Fml C Γ₁} (hP : (Prog.run σ P).RevertOnly)
    (h : holds σ (.modal .diamond P .nil φ)) : ∃ o, Prog.run σ P = .ok o ∧ holds o.st φ := by
  rw [holds_modal_iff] at h
  unfold Prog.runSt at h
  revert h hP
  cases Prog.run σ P with
  | ok o => exact fun _ h => ⟨o, rfl, h.1⟩
  | error e => exact fun hr h => nomatch (hr e rfl).symm.trans h.1

/-- What a box of two statements says of the state they end in. -/
theorem holds_after_two {s₁ : Stmt C Γ Γ₁} {s₂ : Stmt C Γ₁ Γ₂} {φ : Fml C Γ₂}
    (h : holds σ (.modal .box (.cons s₁ (.cons s₂ .nil)) .nil φ)) {o : Out C σ.H Γ₁}
    (h₁ : Stmt.run σ s₁ = .ok o) {o' : Out C o.st.H Γ₂} (h₂ : Stmt.run o.st s₂ = .ok o') :
    holds o'.st φ := by
  have hr : Prog.run σ (.cons s₁ (.cons s₂ .nil)) = .ok ⟨o'.st, o.ext.trans o'.ext⟩ := by
    show TRun.seq s₁.runR (TRun.seq s₂.runR TRun.nil) σ = _
    simp only [TRun.seq, show s₁.runR σ = _ from h₁, show s₂.runR o.st = _ from h₂]
    rfl
  rw [holds_modal_iff] at h
  unfold Prog.runSt at h
  rw [hr] at h
  exact h.1

end RevertOnly

/-- `revert_only`: a program of `if`s, calls, assignments and `Prog.revOnly` statements halts
only by a revert. -/
macro "revert_only" : tactic => `(tactic| repeat first
  | exact TRes.RevertOnly.ok _
  | exact Stmt.run_revertOnly _ rfl _
  | exact assign_revertOnly
  | refine cons_revertOnly ?_ fun _ _ => ?_
  | refine ite_revertOnly ?_ ?_
  | refine call_revertOnly fun _ => ?_)

/-- `_status == ENTERED`, whatever the locals. -/
def Entered {Γ : Ctx} (σ : State OZReentrancyGuard Γ) : Prop :=
  holds (σ.withEnv (Δ := []) ()) cdlIn![]{ _status = ENTERED }

/-! ## The recursive body -/

/-- Where `_status == ENTERED` the guard's test does not return. -/
theorem entered_test (σ : State OZReentrancyGuard [.val .uint]) :
    holds σ cdlIn![uint n]{
      _status = ENTERED → [ if (_status == ENTERED) { revert(); }; ] false } :=
  holds_allCtx [.val .uint] [.user "n"] (by sol_prove) σ

/-- `_status = ENTERED; _count();` leaves `_status == ENTERED`. -/
theorem entered_after (σ : State OZReentrancyGuard [.val .uint]) :
    holds σ cdlIn![uint n]{ [ _status = ENTERED; _count(); ] _status = ENTERED } :=
  holds_allCtx [.val .uint] [.user "n"] (by sol_prove) σ

/-- A frame entered with `_status == ENTERED` reverts. -/
theorem frame_reverts (k : Nat) (t) (σ : State OZReentrancyGuard ([] ++ [.val .uint]))
    (h : Entered σ) :
    Prog.run σ (frame k t) = .error .revert :=
  cons_error (block_error (cons_error (reverts_of_box (by revert_only) (entered_test σ h))))

/-- `countLocalRecursive`'s body with its recursive call replaced by `revert();`. -/
def cutBody : Prog OZReentrancyGuard ([] ++ [.val .uint]) ([] ++ [.val .uint]) := prog_part%
  cdlIn![uint n]{ [
    if (_status == ENTERED) { revert(); };
    _status = ENTERED;
    if (n > 0) { _count(); revert(); };
    _status = NOT_ENTERED; ] true }

/-- A frame runs as `cutBody` where the frame below reverts under the lock. -/
theorem frame_run (k : Nat) (t) (ht : ∀ τ, Entered τ → Prog.run τ (t ()) = .error .revert)
    (σ : State OZReentrancyGuard ([] ++ [.val .uint])) :
    Prog.run σ (frame k t) = Prog.run σ cutBody := by
  unfold frame cutBody
  refine (block_run rfl).trans ?_
  refine cons_congr rfl fun o₀ _ => cons_congr rfl fun o₁ h₁ =>
    cons_congr (ite_congr rfl ?_) fun _ _ => rfl
  refine cons_congr rfl fun o₂ h₂ => ?_
  have he : Entered o₂.st := holds_after_two (entered_after o₀.st) h₁ h₂
  exact (cons_error (callRec_error fun a => ht (o₂.st.withEnv a) he)).trans rfl

/-- `countLocalRecursive`'s body runs as `cutBody`, from every state. -/
theorem recBody_run (σ : State OZReentrancyGuard ([] ++ [.val .uint])) :
    Prog.run σ recBody = Prog.run σ cutBody :=
  frame_run 1023 (fun _ => recUnroll Prog.recBase frame 1023) (frame_reverts 1022 _) σ

/-- `cutBody` returns where the status is not `ENTERED` and `n` is `0`. -/
theorem cut_normal : FunContract (CallRet.none (Γ := [])) cutBody
    cdlIn![uint n]{ _status != ENTERED ∧ n = 0 }
    (.and
      cdlIn![uint n, old, oldNet]{
        find(storage, counter) = find(old, counter) ∧
          find(storage, _status) = find(old, NOT_ENTERED) }
      cdlIn![uint n, old, oldNet]{
        find(storage, NOT_ENTERED) = find(old, NOT_ENTERED) ∧
          find(storage, ENTERED) = find(old, ENTERED) }) .diamond :=
  FunContract.ofValidCtx [.user "n"] (by unfold cutBody; sol_prove)

/-- `cutBody` does not return elsewhere. -/
theorem cut_never : FunContract (CallRet.none (Γ := [])) cutBody
    (.not cdlIn![uint n]{ _status != ENTERED ∧ n = 0 }) .ff .box :=
  FunContract.ofValidCtx [.user "n"] (by unfold cutBody; sol_auto)

/-! ## The total specifications -/

/-- `requires _status != ENTERED && n == 0; ensures counter == \old(counter) &&
_status == NOT_ENTERED;`, both constants kept, a revert otherwise. -/
theorem countLocalRecursive_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) recBody
      cdlIn![uint n]{ _status != ENTERED ∧ n = 0 }
      cdlIn![uint n, old, oldNet]{
        find(storage, counter) = find(old, counter) ∧
          find(storage, _status) = find(old, NOT_ENTERED) }
      cdlIn![uint n, old, oldNet]{
        find(storage, NOT_ENTERED) = find(old, NOT_ENTERED) ∧
          find(storage, ENTERED) = find(old, ENTERED) } := by
  refine totalSpec_of (fun σ hσ => ?_)
    (fun σ => by rw [recBody_run]; unfold cutBody; revert_only) fun σ hσ => ?_
  · show Modality.diamond.afterRunTR _ ((Prog.run σ recBody).map _)
    rw [recBody_run]
    exact cut_normal σ hσ
  · show Modality.box.afterRunTR _ ((Prog.run σ recBody).map _)
    rw [recBody_run]
    exact cut_never σ hσ

/-- `requires _status != ENTERED && counter < type(uint).max; ensures counter ==
\old(counter) + 1 && _status == NOT_ENTERED;`, both constants kept, a revert otherwise. -/
theorem callback_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 callbackCall)
      cdlIn![]{ _status != ENTERED ∧ counter < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![old, oldNet]{
        find(storage, counter) = find(old, counter) + 1 ∧
          find(storage, _status) = find(old, NOT_ENTERED) }
      cdlIn![old, oldNet]{
        find(storage, NOT_ENTERED) = find(old, NOT_ENTERED) ∧
          find(storage, ENTERED) = find(old, ENTERED) } := by
  refine totalSpec_of ?_ (fun _ => by revert_only) ?_ <;>
    exact FunContract.ofValid' (args := .nil) (by sol_auto)

/-- `requires _status != ENTERED; ensures counter == \old(counter) && _status ==
NOT_ENTERED;`, both constants kept, a revert otherwise. -/
theorem guardedCheckEntered_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 guardedCall)
      cdlIn![]{ _status != ENTERED }
      cdlIn![old, oldNet]{
        find(storage, counter) = find(old, counter) ∧
          find(storage, _status) = find(old, NOT_ENTERED) }
      cdlIn![old, oldNet]{
        find(storage, NOT_ENTERED) = find(old, NOT_ENTERED) ∧
          find(storage, ENTERED) = find(old, ENTERED) } := by
  refine totalSpec_of ?_ (fun _ => by revert_only) ?_ <;>
    exact FunContract.ofValid' (args := .nil) (by sol_prove)

/-- `requires _status != ENTERED; ensures counter == \old(counter) && _status ==
\old(_status);`, both constants kept, a revert otherwise. -/
theorem unguardedCheckNotEntered_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 unguardedCall)
      cdlIn![]{ _status != ENTERED }
      cdlIn![old, oldNet]{
        find(storage, counter) = find(old, counter) ∧
          find(storage, _status) = find(old, _status) }
      cdlIn![old, oldNet]{
        find(storage, NOT_ENTERED) = find(old, NOT_ENTERED) ∧
          find(storage, ENTERED) = find(old, ENTERED) } := by
  refine totalSpec_of ?_ (fun _ => by revert_only) ?_ <;>
    exact FunContract.ofValid' (args := .nil) (by sol_prove)

/-- `m`, the argument of `countLocalRecursive(m)`. -/
def recArg : Args OZReentrancyGuard [.val .uint] [.val .uint] :=
  Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))

/-- `recBody` is the body of the source's call. -/
example : recCall = .all (.user "m") .uint (.modal .box (.cons
    (.callRec "countLocalRecursive" recDepth recArg .none fun _ => recBody) .nil) .nil .tt) := rfl

/-! ## Under the lock -/

/-- A call does not return from a state where the callee's `requires` fails at every argument. -/
theorem no_return {C : Contract} {Γ Γ' ps rs Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} (h : RevertSpec ret body req) (f : Name)
    (args : Args C Γ ps) (σ : State C Γ) (hq : ∀ a, ¬ holds (σ.withEnv a) req)
    (o : Out C σ.H Γ') : Stmt.run σ (.call f args ret body) ≠ .ok o := by
  intro ho
  cases ha : args.evalT σ with
  | ok a =>
    obtain ⟨e, he, _⟩ := h.call_reverts f ha (hq a)
    exact nomatch ho.symm.trans he
  | error e =>
    have : Stmt.run σ (.call f args ret body) = .error e := by
      show TRun.call args ret body.ext body.runR σ = _
      rw [TRun.call_eq, ha]
      rfl
    exact nomatch ho.symm.trans this

/-- **From a state with `_status == ENTERED` no call of the four functions returns**,
whatever the caller's locals and the recursive function's argument. -/
theorem entered_no_return {Γ : Ctx} (σ : State OZReentrancyGuard Γ) (h : Entered σ) :
    (∀ o, Stmt.run σ (.call "callback" .nil .none (call_part% 2 callbackCall)) ≠ .ok o) ∧
    (∀ args o, Stmt.run σ (.callRec "countLocalRecursive" recDepth args .none fun _ => recBody) ≠
      .ok o) ∧
    (∀ o, Stmt.run σ (.call "guardedCheckEntered" .nil .none (call_part% 2 guardedCall)) ≠ .ok o) ∧
    ∀ o, Stmt.run σ (.call "unguardedCheckNotEntered" .nil .none (call_part% 2 unguardedCall)) ≠
      .ok o :=
  ⟨no_return callback_total.revert _ _ σ fun _ hq => hq.1 h,
    fun args => no_return countLocalRecursive_total.revert "countLocalRecursive" args σ
      fun _ hq => hq.1 h,
    no_return guardedCheckEntered_total.revert _ _ σ fun _ hq => hq h,
    no_return unguardedCheckNotEntered_total.revert _ _ σ fun _ hq => hq h⟩

/-! ## Two callbacks -/

/-- **Two callbacks return** where the constants differ, the status is not `ENTERED` and the
counter is at least two below its maximum, each by `callback_total` at the diamond. -/
theorem two_callbacks : ⊨ᶠ dl!{ c == counter → NOT_ENTERED != ENTERED → _status != ENTERED →
    counter + 2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
      ⟨ callback(); callback(); ⟩ (counter == c + 2 ∧ _status == NOT_ENTERED) } := by
  total_contract .nonpayable callback_total
  case pre => sol_symex; sol_close
  case post =>
    iterate 2 sol_step
    total_contract .nonpayable callback_total
    all_goals (sol_symex; sol_close)

/-- `callback();` -/
def callbackStmt : Stmt OZReentrancyGuard [] [] :=
  .call "callback" .nil .none (call_part% 2 callbackCall)

example : (sol{ callback(); callback(); }) = .cons callbackStmt (.cons callbackStmt .nil) := rfl

/-- With equal constants a callback leaves the lock taken. -/
theorem callback_leaves : ⊨ᶠ dl!{ NOT_ENTERED == ENTERED → [ callback(); ] _status = ENTERED } := by
  total_contract .nonpayable callback_total
  all_goals (sol_symex; sol_close)

/-- **With equal constants a second callback reverts**, from every typed state. -/
theorem second_fails (σ : State OZReentrancyGuard []) (h : holds σ dl!{ NOT_ENTERED == ENTERED })
    {o : Out OZReentrancyGuard σ.H []} (ho : Stmt.run σ callbackStmt = .ok o) :
    Stmt.run o.st callbackStmt = .error .revert := by
  have he := (holds_modal_iff σ (.cons callbackStmt .nil) .nil _).1 (callback_leaves σ h)
  unfold Prog.runSt at he
  rw [run_single, ho] at he
  have hr : (Stmt.run o.st callbackStmt).RevertOnly := by unfold callbackStmt; revert_only
  cases h₂ : Stmt.run o.st callbackStmt with
  | ok o' => exact absurd h₂ ((entered_no_return o.st he.1).1 o')
  | error e => rw [hr e h₂]

/-- The first callback returns, whatever the constants. -/
theorem callback_returns : ⊨ᶠ dl!{ _status != ENTERED →
    counter + 2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
      ⟨ callback(); ⟩ true } := by
  total_contract .nonpayable callback_total
  all_goals (sol_symex; sol_close)

/-- `_status = 1;` from zero constants and counter leaves equal constants, the lock free. -/
theorem equal_witness : ⊨ᶠ dl!{ NOT_ENTERED = 0 → ENTERED = 0 → counter = 0 → ⟨ _status = 1; ⟩
    (NOT_ENTERED == ENTERED ∧ _status != ENTERED ∧ counter + 2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) } := by
  sol_prove

/-- **The control**: a typed state with equal constants, and `two_callbacks`' other hypotheses,
where the first callback returns and the second reverts. -/
theorem equal_constants : ∃ σ : State OZReentrancyGuard [],
    holds σ dl!{ NOT_ENTERED == ENTERED ∧ _status != ENTERED ∧ counter + 2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 } ∧
      ∃ o, Stmt.run σ callbackStmt = .ok o ∧ Stmt.run o.st callbackStmt = .error .revert := by
  obtain ⟨τ, _, h⟩ := returns_of_diamond (by revert_only) (equal_witness (State.init _) rfl rfl rfl)
  obtain ⟨o, ho, _⟩ := returns_of_diamond (P := .cons callbackStmt .nil)
    (by unfold callbackStmt; revert_only) (callback_returns τ.st h.2.1 h.2.2)
  rw [run_single] at ho
  exact ⟨τ.st, h, o, ho, second_fails τ.st h.1 ho⟩

/-- So `two_callbacks` fails without `NOT_ENTERED != ENTERED`, whatever it ensures. -/
theorem two_callbacks_needs_distinct : ¬ (⊨ᶠ dl!{ _status != ENTERED →
    counter + 2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
      ⟨ callback(); callback(); ⟩ true }) := by
  intro hv
  obtain ⟨σ, h, o, ho, hr⟩ := equal_constants
  obtain ⟨o₂, h₂, _⟩ := returns_of_diamond (P := .cons callbackStmt (.cons callbackStmt .nil))
    (by unfold callbackStmt; revert_only) (hv σ h.2.1 h.2.2)
  have hs : Prog.run σ (.cons callbackStmt (.cons callbackStmt .nil)) = .error .revert := by
    show TRun.seq callbackStmt.runR (Prog.runR (.cons callbackStmt .nil)) σ = _
    simp only [TRun.seq, show callbackStmt.runR σ = _ from ho,
      show Prog.runR (.cons callbackStmt .nil) o.st = _ from run_single.trans hr]
    rfl
  exact nomatch h₂.symm.trans hs

/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.callback_total' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callback_total
/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.countLocalRecursive_total' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms countLocalRecursive_total
/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.guardedCheckEntered_total' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms guardedCheckEntered_total
/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.unguardedCheckNotEntered_total' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unguardedCheckNotEntered_total
/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.entered_no_return' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entered_no_return
/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.two_callbacks' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_callbacks
/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.equal_constants' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms equal_constants
/-- info: 'Solidity.Examples.TotalSpecs.OZReentrancyGuard.two_callbacks_needs_distinct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_callbacks_needs_distinct

end Solidity.Examples.TotalSpecs.OZReentrancyGuard
