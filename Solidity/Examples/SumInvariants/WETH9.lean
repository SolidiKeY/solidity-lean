import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.Benchmark.SolkeyMisc.WETH9

/-!
# WETH9: transfers conserve `sum(balanceOf)`, and the contract's Ether covers it

Facts about the calls of `Benchmark/SolkeyMisc/WETH9.lean`, unchanged. It has no supply counter.
* `sum_kept`: every committed `transferFrom`, `transfer` and `approve` keeps the sum.
* `deposit_exact`: a committed `deposit` raises it by exactly `msg.value`.
* `Solvent`: the sum is at most the contract's own balance. It holds of the initial storage
  (`initial_solvent`) and is kept (`keeps_solvent`, `keeps_world`, `deposit_keeps`).
* Under it the balance covers each holder (`balance_covers`), and the credit of `transferFrom`
  cannot overflow (`credit_fits`, `transferFrom_commits`). Without it, it can (`credit_reverts`).

**`withdraw` is outside these theorems.** As the port records, its specified call does not
elaborate: the contract's own `transfer(dst, wad)` shadows the built-in in
`msg.sender.transfer(wad)`. So nothing here says that `withdraw` keeps the sum or the invariant.

**When `msg.value` is credited.** On entry, not in the body. `World.enter` credits every sender
alike, so `deposit_keeps` needs no premise on the sender; for the contract itself, whose payment
moves no Ether (`State.pay`), that credit would be wrong, and `World.accepts` excludes it
(`accepted_sender`). However the body is entered, `deposit_solvent_iff` is the exact premise, and
`selfCall_breaks` is an uncredited self-call. The other functions need no premise on the caller.

The theorems are about one call each, in `Prog.run`. Not covered: the state after deployment
(`decimals = 18` is written after `Storage.init`) and `transferFrom_obligation`.
-/

namespace Solidity.Examples.SumInvariants.WETH9
open MappingSum Lifetime Benchmark.SolkeyMisc.WETH9
open Accounting (checked)
open FeeOnTransfer (Adds Runs runs_seq runs_nil runs_none runs_decl runs_set runs_require runs_ite
  runs_write simple_ok eval_ok read_ok ge_ok ne_ok and_ok read_root save_iff word)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
local macro "roots!" : term => `(by exact of_decide_eq_true (rfl : decide ((_ : String) ≠ _) = true))

/-! ## Any contract: two more exact rules for `Runs` -/
section General
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ}
/-- Checked `p += a` and `p -= a`, `x` being the integer result. -/
theorem runs_op {step : TStep C Γ Γ} {Q : State C Γ → Prop} {op : BinOp} {p : SRef C (.prim .uint)}
    {a : Word} {x : Int} (hs : step σ = opStoreT σ op p a) (hf : (σ.storage.find p).isSome = true)
    (hx : ∀ v : Word, compoundT op .uint (readWord σ.storage p) a.val = some v ↔ v.val = x) :
    Runs σ step Q ↔ ∃ t, (∃ v : Word, v.val = x ∧ σ.storage.save p (.prim v) = some t) ∧
      Q (σ.withStorage t) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hf
  cases w with | prim w => ?_
  have e : readWord σ.storage p = w.val := by unfold readWord; rw [hw]
  rw [e] at hx; simp only [← hx]; unfold Runs; rw [hs]; unfold opStoreT; rw [hw]
  change (∃ o, (TRes.ofOpt (compoundT op .uint w.val a.val) >>= _) = _ ∧ _) ↔ _
  cases compoundT op .uint w.val a.val with
  | none => simp [TRes.ofOpt, bind, Except.bind]
  | some v => cases h : σ.storage.save p (.prim v) <;>
      simp [TRes.ofOpt, bind, Except.bind, h, pure, Except.pure]
/-- `FeeOnTransfer.runs_call` for a continuation that reads more than the storage. -/
theorem runs_callGlob {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {R : State C Δ → Prop}
    {I : State C [] → Prop} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    (hR : ∀ t, R t ↔ I t.glob) :
    Runs σ (TRun.call args ret ext body) R ↔ Runs (ret.enterT (σ.withEnv a)).st body fun t => I t.glob := by
  unfold Runs TRun.call; rw [ha]
  cases h : body (ret.enterT (σ.withEnv a)).st <;> simp [bind, Except.bind, h, pure, Except.pure, hR]
  rfl
/-- A property of a committed run, through its steps. -/
theorem run_iff {P : Prog C Γ Δ} {Q : State C Δ → Prop} :
    (∃ o, Prog.run σ P = .ok o ∧ Q o.st) ↔ Runs σ P.runC Q := by
  unfold Prog.run Runs; rw [Prog.runR_eq]
end General

/-! ## The contract's storage -/
/-- `balanceOf`. -/ abbrev balances : MapSlot WETH9 := ⟨"balanceOf", rfl⟩
/-- Its sum. -/ abbrev total (s : Storage WETH9) : Int := balances.sum s
/-- Its entries. -/ abbrev bal (s : Storage WETH9) (k : Word) : Int := readWord s (balances.cell k)
/-- `allowance[k][c]`, as a location. -/
def allowCell (k c : Word) : SRef WETH9 (.prim .uint) := ⟨"allowance", rfl, .key k (.key c .nil)⟩
/-- Its word. -/ abbrev allow (s : Storage WETH9) (k c : Word) : Int := readWord s (allowCell k c)
local macro "arith" : tactic => `(tactic| (dsimp only [bal, allow] at *; omega))
/-- `transferFrom` called by `c` checks and decreases the allowance of `src`: `c` is another
account, and the allowance is not the largest `uint`. -/
abbrev Limited (s : Storage WETH9) (c src : Word) : Prop := src ≠ c ∧ allow s src c ≠
  115792089237316195423570985008687907853269984665640564039457584007913129639935
variable {s t u : Storage WETH9} {c src dst wad : Word}
/-- The allowance step of `transferFrom`. -/
def Spent (s : Storage WETH9) (c src wad : Word) (t : Storage WETH9) : Prop :=
  if Limited s c src then wad.val ≤ allow s src c ∧ ∃ v : Word, v.val = allow s src c - wad.val ∧
    s.save (allowCell src c) (.prim v) = some t
  else t = s
/-- The writes of `transferFrom` called by `c`, from `s`, end in `R`. The second balance is read
after the first is written, so `src = dst` is allowed. -/
def Paid (s : Storage WETH9) (c src dst wad : Word) (R : Storage WETH9 → Prop) : Prop :=
  wad.val ≤ bal s src ∧ ∃ a, Spent s c src wad a ∧ ∃ u, Adds balances a src (-wad.val) u ∧
    ∃ t, Adds balances u dst wad.val t ∧ R t

section Reads
variable {Γ : Ctx} {σ : State WETH9 Γ} {i j w : Simple WETH9 Γ .uint}
theorem bal_ok {h} : (Val.read (.index .map (.loc (.root "balanceOf" h)) (.simple i))).evalT σ =
    .ok (word σ.storage (balances.cell (i.evalT σ))) := read_ok rfl (balances.total ..)
theorem allow_total (s : Storage WETH9) (k c : Word) : (s.find (allowCell k c)).isSome = true :=
  Option.isSome_iff_ne_none.2 (Storage.find_ne_none_total s (allowCell k c) rfl)
theorem allowLoc_ok {h} : (Loc.index .map (.loc (.index .map (.loc (.root "allowance" h))
    (.simple i))) (.simple j)).resolveT σ = .ok (allowCell (i.evalT σ) (j.evalT σ)) := by
  have c := CloseS.checkIndex_map_total (C := WETH9) σ.storage "allowance" rfl
    (.key (i.evalT σ) .nil) rfl (j.evalT σ)
  simp only [Loc.resolveT, SPath.resolveT, Val.evalT]
  change (TRes.ofOpt (Storage.checkIndex _ _ _ _) >>= fun _ => _) = _
  erw [c]; rfl
theorem allow_ok {h} : (Val.read (.index .map (.loc (.index .map (.loc (.root "allowance" h))
    (.simple i))) (.simple j))).evalT σ =
    .ok (word σ.storage (allowCell (i.evalT σ) (j.evalT σ))) := read_ok allowLoc_ok (allow_total ..)
theorem sub_val {x : Int} {a v : Word} : compoundT .sub .uint x a.val = some v ↔ v.val = x + -a.val :=
  ⟨fun h => checked (x := x - a.val) h, fun h => by
    rw [← Int.sub_eq_add_neg] at h
    show PrimTy.uint.ofInt? _ = _; rw [← h]; exact dif_pos v.property⟩
theorem add_val {x : Int} {a v : Word} : compoundT .add .uint x a.val = some v ↔ v.val = x + a.val :=
  ⟨fun h => checked (x := x + a.val) h, fun h => by
    show PrimTy.uint.ofInt? (x + a.val) = _; rw [← h]; exact dif_pos v.property⟩
/-- `balanceOf[i] -= w`. -/ theorem runs_debit {Q : State WETH9 Γ → Prop} {h} :
    Runs σ (TRun.opAssign .sub (.index .map (.loc (.root "balanceOf" h)) i) (.simple w)) Q ↔
      ∃ t, Adds balances σ.storage (i.evalT σ) (-(w.evalT σ).val) t ∧ Q (σ.withStorage t) :=
  runs_op (op := .sub) (p := balances.cell _) (a := w.evalT σ) rfl (balances.total ..) fun _ => sub_val
/-- `balanceOf[i] += w`. -/ theorem runs_credit {Q : State WETH9 Γ → Prop} {h} :
    Runs σ (TRun.opAssign .add (.index .map (.loc (.root "balanceOf" h)) i) (.simple w)) Q ↔
      ∃ t, Adds balances σ.storage (i.evalT σ) (w.evalT σ).val t ∧ Q (σ.withStorage t) :=
  runs_op (op := .add) (p := balances.cell _) (a := w.evalT σ) rfl (balances.total ..) fun _ => add_val
/-- The conditional of `transferFrom` commits exactly along `Spent`. -/
theorem runs_spent {a b : Ext Γ Γ} {Q : State WETH9 Γ → Prop} {h}
    (ha : ∀ t : State WETH9 Γ, t.drop a = t) (hb : ∀ t : State WETH9 Γ, t.drop b = t) :
    Runs σ (TRun.ite (.binop .and rfl rfl (.binop .neB rfl rfl (.simple i)
        (.simple (.env .msgSender rfl))) (.binop .neB rfl rfl (.read (.index .map (.loc (.index .map
          (.loc (.root "allowance" h)) (.simple i))) (.simple (.env .msgSender rfl)))) (.simple (.lit
          115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl)))) a
      (TRun.seq (TRun.require (.binop .ge rfl rfl (.read (.index .map (.loc (.index .map
          (.loc (.root "allowance" h)) (.simple i))) (.simple (.env .msgSender rfl)))) (.simple w)))
        (TRun.seq (TRun.opAssign .sub (.index .map (.loc (.index .map (.loc (.root "allowance" h))
          (.simple i))) (.env .msgSender rfl)) (.simple w)) TRun.nil)) b TRun.nil) Q ↔
      ∃ t, Spent σ.storage σ.tx.msgSender (i.evalT σ) (w.evalT σ) t ∧ Q (σ.withStorage t) := by
  have e₀ : (i.evalT σ).val = σ.tx.msgSender.val ↔ i.evalT σ = σ.tx.msgSender := ⟨Subtype.ext, congrArg _⟩
  have e : (!decide ((i.evalT σ).val = σ.tx.msgSender.val) && !decide (allow σ.storage (i.evalT σ)
      σ.tx.msgSender = 115792089237316195423570985008687907853269984665640564039457584007913129639935))
      = decide (Limited σ.storage σ.tx.msgSender (i.evalT σ)) := by simp [Limited, e₀]
  refine (runs_ite ((and_ok (ne_ok rfl rfl) (ne_ok allow_ok rfl)).trans (congrArg _ e))).trans ?_
  simp only [ha, hb, decide_eq_true_eq]; unfold Spent
  by_cases hl : Limited σ.storage σ.tx.msgSender (i.evalT σ)
  · simp only [if_pos hl]
    refine runs_seq.trans <| (runs_require (ge_ok allow_ok rfl)).trans ?_
    rw [decide_eq_true_eq]
    refine (and_congr_right' <| runs_seq.trans <| (runs_op (op := .sub)
      (p := allowCell (i.evalT σ) σ.tx.msgSender) (a := w.evalT σ) ?_ (allow_total ..)
      fun _ => sub_val).trans <| exists_congr fun t => and_congr_right' runs_nil).trans
      ⟨fun ⟨h, t, h', q⟩ => ⟨t, ⟨h, h'⟩, q⟩, fun ⟨t, ⟨h, h'⟩, q⟩ => ⟨h, t, h', q⟩⟩
    show (Loc.resolveT σ _ >>= _) = _; rw [allowLoc_ok]; rfl
  · simp only [if_neg hl, exists_eq_left]; exact runs_nil
end Reads
/-- The body of the function called `f` in a program that calls it. -/
local syntax "bodyOf% " str term : term
open Lean Elab Term Meta in
elab_rules : term
  | `(bodyOf% $f:str $p:term) => do
    let e ← instantiateMVars (← elabTerm p none)
    let some c := e.find? fun x => x.isAppOf ``Stmt.call && x.getAppArgs.any (· == toExpr f.getString)
      | throwError "no call"
    return c.appArg!
/-- The body of `transferFrom`, in the calls of `transferFrom` and of `transfer`. -/
def transferBody := bodyOf% "transferFrom" sumCall[WETH9]{ transferFrom }
/-- Its frame: the result, `wad`, `dst` and `src`. -/
abbrev Frame := State WETH9 [.val .bool, .val .uint, .val .uint, .val .uint]
/-- **The body of `transferFrom` commits exactly along `Paid`**, for an arbitrary typed store, and
changes nothing but the storage. -/
theorem body_runs (σ : Frame) (I : State WETH9 [] → Prop) :
    Runs σ transferBody.runC (fun t => I t.glob) ↔ Paid σ.storage σ.tx.msgSender
      σ.env.2.2.2.1 σ.env.2.2.1 σ.env.2.1 fun t => I (σ.glob.withStorage t) := by
  unfold transferBody; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| (runs_require (ge_ok bal_ok rfl)).trans ?_
  rw [decide_eq_true_eq]
  refine and_congr_right' <| runs_seq.trans <| (runs_spent (fun _ => rfl) fun _ => rfl).trans <|
    exists_congr fun a => and_congr_right' ?_
  refine runs_seq.trans <| runs_debit.trans <| exists_congr fun u => and_congr_right' ?_
  exact runs_seq.trans <| runs_credit.trans <| exists_congr fun t => and_congr_right' runs_set

/-! ## Exactly which runs commit, and where they end -/
/-- `transferFrom(src, dst, wad);`. -/ abbrev fromCall := sumCall[WETH9]{ transferFrom }
/-- Its entry: a snapshot, `wad`, `dst`, `src`. -/
abbrev FromState := State WETH9 [.old, .val .uint, .val .uint, .val .uint]
/-- `transfer(dst, wad);`. -/ abbrev sendCall := sumCall[WETH9]{ transfer }
/-- `approve(guy, wad);`. -/ abbrev approveCall := sumCall[WETH9]{ approve }
/-- Theirs: `wad`, and `dst` or `guy`. -/ abbrev SendState := State WETH9 [.val .uint, .val .uint]
/-- `deposit();`. -/ abbrev depositCall := sumCall[WETH9]{ deposit }
/-- Its entry: two snapshots. -/ abbrev DepositState := State WETH9 [.oldNet, .old]
theorem transferFrom_runs (σ : FromState) (I : State WETH9 [] → Prop) :
    (∃ o, Prog.run σ fromCall = .ok o ∧ I o.st.glob) ↔ Paid σ.storage σ.tx.msgSender
      σ.env.2.2.2.1 σ.env.2.2.1 σ.env.2.1 fun t => I (σ.glob.withStorage t) := by
  refine (run_iff (Q := fun t => I t.glob)).trans ?_; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| runs_none.trans <| runs_seq.trans <|
    (runs_callGlob (I := I) rfl fun t => runs_set).trans ?_
  exact body_runs _ I
theorem transfer_runs (σ : SendState) (I : State WETH9 [] → Prop) :
    (∃ o, Prog.run σ sendCall = .ok o ∧ I o.st.glob) ↔ Paid σ.storage σ.tx.msgSender
      σ.tx.msgSender σ.env.2.1 σ.env.1 fun t => I (σ.glob.withStorage t) := by
  refine (run_iff (Q := fun t => I t.glob)).trans ?_; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| runs_none.trans <| runs_seq.trans <|
    (runs_callGlob (I := I) rfl fun t => runs_set).trans ?_
  refine runs_seq.trans <| (runs_decl fun _ => simple_ok).trans <| exists_eq_left.trans ?_
  refine runs_seq.trans <| (runs_callGlob (I := I)
    (R := fun t => Runs t TRun.nil fun t => I t.glob) rfl fun t => runs_nil).trans ?_
  exact body_runs _ I
theorem approve_runs (σ : SendState) (I : State WETH9 [] → Prop) :
    (∃ o, Prog.run σ approveCall = .ok o ∧ I o.st.glob) ↔ ∃ t, (∃ v, v = σ.env.1 ∧
      σ.storage.save (allowCell σ.tx.msgSender σ.env.2.1) (.prim v) = some t) ∧
        I (σ.glob.withStorage t) := by
  refine (run_iff (Q := fun t => I t.glob)).trans ?_; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| runs_none.trans <| runs_seq.trans <|
    (runs_callGlob (I := I) rfl fun t => runs_set).trans ?_
  exact runs_seq.trans <| (runs_write allowLoc_ok fun _ => simple_ok).trans <|
    exists_congr fun t => and_congr_right' runs_set
theorem deposit_runs (σ : DepositState) (I : State WETH9 [] → Prop) :
    (∃ o, Prog.run σ depositCall = .ok o ∧ I o.st.glob) ↔ ∃ t, Adds balances σ.storage
      σ.tx.msgSender σ.tx.msgValue.val t ∧ I (σ.glob.withStorage t) := by
  refine (run_iff (Q := fun t => I t.glob)).trans ?_; simp only [Prog.runC, Stmt.runC]
  refine runs_seq.trans <| (runs_callGlob (I := I)
    (R := fun t => Runs t TRun.nil fun t => I t.glob) rfl fun t => runs_nil).trans ?_
  exact runs_seq.trans <| runs_credit.trans <| exists_congr fun t => and_congr_right' runs_nil

/-! ## The sum -/
/-- What a committed `transferFrom` called by `c` does to the storage, for a self-transfer and for
distinct accounts, and for a limited and an unlimited (or unused) allowance. -/
structure Moved (c src dst wad : Word) (s t : Storage WETH9) : Prop where
  sum : total t = total s
  self : src = dst → bal t src = bal s src
  distinct : src ≠ dst → bal t src = bal s src - wad.val ∧ bal t dst = bal s dst + wad.val
  limited : Limited s c src → allow t src c = allow s src c - wad.val
  unlimited : ¬ Limited s c src → allow t src c = allow s src c
/-- When it commits, for an arbitrary typed store. For distinct accounts the credited balance must
be a `uint`; for a self-transfer it always is. -/
structure Passes (s : Storage WETH9) (c src dst wad : Word) : Prop where
  funded : wad.val ≤ bal s src
  allowed : Limited s c src → wad.val ≤ allow s src c
  fits : src ≠ dst → bal s dst + wad.val < Semantics.uintBound
theorem Spent.sum (h : Spent s c src wad t) : total t = total s := by
  unfold Spent at h; split at h
  · obtain ⟨_, _, _, hs⟩ := h; exact balances.frame roots! hs
  · rw [h]
theorem Spent.bal (h : Spent s c src wad t) (k : Word) : WETH9.bal t k = WETH9.bal s k := by
  unfold Spent at h; split at h
  · obtain ⟨_, _, _, hs⟩ := h; exact read_root roots! hs
  · rw [h]
theorem Adds.own {k : Word} {d : Int} (h : Adds balances s k d t) : bal t k = bal s k + d := by
  obtain ⟨v, hv, hs⟩ := h; exact (read_save hs).trans hv
theorem adds_iff {k : Word} {d : Int} : (∃ t, Adds balances s k d t) ↔
    0 ≤ bal s k + d ∧ bal s k + d < Semantics.uintBound := save_iff (balances.total s k)
/-- The balance that is credited, read after the debit. -/
theorem credited (h : Spent s c src wad t) (hu : Adds balances t src (-wad.val) u) :
    bal u dst = if src = dst then bal s src - wad.val else bal s dst := by
  split
  · next e => rw [← e, Adds.own hu, h.bal]; rfl
  · next e => exact (hu.other (Ne.symm e)).trans (h.bal dst)
theorem Paid.moved {R : Storage WETH9 → Prop} (h : Paid s c src dst wad R) :
    ∃ t, Moved c src dst wad s t ∧ R t := by
  obtain ⟨_, a, ha, u, hu, t, ht, r⟩ := h
  have hs : total t = total s := by rw [total, ht.sum, hu.sum, show balances.sum a = _ from ha.sum]; omega
  have hd := Adds.own ht; rw [credited ha hu] at hd
  have hc : allow t src c = allow a src c := (ht.frame roots!).trans (hu.frame roots!)
  refine ⟨t, ⟨hs, fun e => ?_, fun e => ⟨?_, by rw [hd, if_neg e]⟩, fun l => ?_, fun l => ?_⟩, r⟩
  · subst e; rw [hd, if_pos rfl]; omega
  · have := ht.other e; have := Adds.own hu; have := ha.bal src; arith
  · rw [hc]; unfold Spent at ha; rw [if_pos l] at ha
    obtain ⟨_, v, hv, hs⟩ := ha; exact (read_save hs).trans hv
  · rw [hc]; unfold Spent at ha; rw [if_neg l] at ha; rw [ha]
theorem paid_iff : (Paid s c src dst wad fun _ => True) ↔ Passes s c src dst wad := by
  have h0 := PrimTy.uint_nonneg wad; have hb := bounds s (balances.cell src)
  have hd := bounds s (balances.cell dst)
  constructor
  · rintro ⟨hf, a, ha, u, hu, t, ht, -⟩
    refine ⟨hf, fun l => ?_, fun e => ?_⟩
    · unfold Spent at ha; rw [if_pos l] at ha; exact ha.1
    · have := (adds_iff.1 ⟨t, ht⟩).2; rwa [credited ha hu, if_neg e] at this
  · intro h; have hf := h.funded
    obtain ⟨a, ha⟩ : ∃ a, Spent s c src wad a := by
      unfold Spent; split
      · next l =>
        have := bounds s (allowCell src c); have := h.allowed l
        obtain ⟨a, v, hv, hs⟩ := (save_iff (allow_total s src c)
          (x := allow s src c - wad.val)).2 (by arith)
        exact ⟨a, h.allowed l, v, hv, hs⟩
      · exact ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := adds_iff.2 (show 0 ≤ bal a src + -wad.val ∧ _ by rw [ha.bal]; arith)
    obtain ⟨t, ht⟩ := adds_iff.2 (show 0 ≤ bal u dst + wad.val ∧ _ by
      rw [credited ha hu]; split
      · arith
      · next e => have := h.fits e; arith)
    exact ⟨hf, a, ha, u, hu, t, ht, trivial⟩

section Calls
variable {σ : FromState} {τ : SendState} {δ : DepositState}
theorem Paid.ends {Γ : Ctx} {σ : State WETH9 Γ} {g : State WETH9 []}
    (h : Paid s c src dst wad (σ.glob.withStorage · = g)) :
    Moved c src dst wad s g.storage ∧ g.selfBalance = σ.selfBalance := by
  obtain ⟨t, hm, rfl⟩ := h.moved; exact ⟨hm, rfl⟩
/-- A committed `transferFrom` moves `wad` and leaves the Ether balance. -/
theorem transferFrom_moved {o} (run : Prog.run σ fromCall = .ok o) :
    Moved σ.tx.msgSender σ.env.2.2.2.1 σ.env.2.2.1 σ.env.2.1 σ.storage o.st.storage ∧
      o.st.selfBalance = σ.selfBalance :=
  ((transferFrom_runs σ (· = o.st.glob)).1 ⟨o, run, rfl⟩).ends
/-- A committed `transfer` moves `wad` from the sender and leaves the Ether balance. -/
theorem transfer_moved {o} (run : Prog.run τ sendCall = .ok o) :
    Moved τ.tx.msgSender τ.tx.msgSender τ.env.2.1 τ.env.1 τ.storage o.st.storage ∧
      o.st.selfBalance = τ.selfBalance :=
  ((transfer_runs τ (· = o.st.glob)).1 ⟨o, run, rfl⟩).ends
/-- A committed `approve` leaves the sum and the Ether balance. -/
theorem approve_exact {o} (run : Prog.run τ approveCall = .ok o) :
    total o.st.storage = total τ.storage ∧ o.st.selfBalance = τ.selfBalance := by
  obtain ⟨t, ⟨_, _, hs⟩, e⟩ := (approve_runs τ (· = o.st.glob)).1 ⟨o, run, rfl⟩
  rw [show o.st.storage = t from (congrArg State.storage e).symm]
  exact ⟨balances.frame roots! hs, (congrArg State.selfBalance e).symm⟩
/-- **A committed `deposit` raises the sum by exactly `msg.value`.** Its body leaves the Ether
balance: the payment is credited on entry. -/
theorem deposit_exact {o} (run : Prog.run δ depositCall = .ok o) :
    total o.st.storage = total δ.storage + δ.tx.msgValue.val ∧ o.st.selfBalance = δ.selfBalance := by
  obtain ⟨t, h, e⟩ := (deposit_runs δ (· = o.st.glob)).1 ⟨o, run, rfl⟩
  rw [show o.st.storage = t from (congrArg State.storage e).symm]
  exact ⟨h.sum, (congrArg State.selfBalance e).symm⟩
/-- **`transferFrom`, `transfer` and `approve` keep `sum(balanceOf)`** on every committed run: any
caller, arguments (`src = dst` too), allowance and typed store. `transferFrom_moved` tells the
cases apart, `every_case_commits` runs each. -/
theorem sum_kept {x : Int} : Keeps (total · = x) fromCall ∧ Keeps (total · = x) sendCall ∧
    Keeps (total · = x) approveCall :=
  ⟨fun _ _ h r => (transferFrom_moved r).1.sum.trans h, fun _ _ h r => (transfer_moved r).1.sum.trans h,
    fun _ _ h r => (approve_exact r).1.trans h⟩
end Calls

/-! ## Solvency -/
/-- **The invariant** of a running state: the contract's Ether covers `sum(balanceOf)`. -/
def Solvent {Γ : Ctx} (σ : State WETH9 Γ) : Prop := total σ.storage ≤ σ.selfBalance.val
/-- **The invariant** between transactions. -/
def WorldSolvent (w : World WETH9) : Prop := total w.storage ≤ w.balance.val
variable {Γ Δ : Ctx} {σ : State WETH9 Γ}
theorem WorldSolvent.ofState : WorldSolvent (World.ofState σ) ↔ Solvent σ := by
  unfold WorldSolvent World.ofState Solvent; rw [Storage.resetTransient_none _ rfl]
/-- The initial storage is solvent, with any balance. -/
theorem initial_solvent (h : σ.storage = Storage.init WETH9) : Solvent σ := by
  unfold Solvent; rw [h, total, balances.initial]; exact PrimTy.uint_nonneg _
theorem Solvent.of_eq {τ : State WETH9 Δ} (h : Solvent σ) (e : total τ.storage = total σ.storage)
    (b : τ.selfBalance = σ.selfBalance) : Solvent τ := by unfold Solvent; rw [e, b]; exact h
/-- `transferFrom`, `transfer` and `approve` keep the invariant, for every caller, the contract
included. -/
theorem keeps_solvent : KeepsState Solvent fromCall ∧ KeepsState Solvent sendCall ∧
    KeepsState Solvent approveCall :=
  ⟨fun _ _ h r => h.of_eq (transferFrom_moved r).1.sum (transferFrom_moved r).2,
    fun _ _ h r => h.of_eq (transfer_moved r).1.sum (transfer_moved r).2,
    fun _ _ h r => h.of_eq (approve_exact r).1 (approve_exact r).2⟩
/-- What `World.enter` does: it credits `msg.value` to the balance and leaves the storage. -/
theorem enter_credits {w : World WETH9} {tx : TTx} {σ : State WETH9 []} (h : w.enter tx = .ok σ) :
    σ.storage = w.storage ∧ σ.selfBalance.val = w.balance.val + tx.msgValue.val ∧ σ.tx = tx := by
  obtain ⟨b, hb, rfl⟩ := World.enter_ok h; exact ⟨Storage.resetTransient_none _ rfl, hb, rfl⟩
/-- A call that keeps `Solvent` keeps it from world to world, whatever `msg.value` is credited. -/
theorem keeps_world {P : Prog WETH9 Γ Δ} (h : KeepsState Solvent P) {w w' : World WETH9} {tx : TTx}
    (hs : WorldSolvent w) (run : Transacts w tx P w') : WorldSolvent w' := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨h₁, h₂, _⟩ := enter_credits he
  refine WorldSolvent.ofState.2 (h _ _ ?_ hr)
  show total σ.storage ≤ σ.selfBalance.val
  unfold WorldSolvent at hs; have := PrimTy.uint_nonneg tx.msgValue; rw [h₁, h₂]; omega
/-- **The exact premise of `deposit`**, for every caller: when the body starts, the balance covers
the sum and `msg.value`. -/
theorem deposit_solvent_iff {δ : DepositState} {o} (run : Prog.run δ depositCall = .ok o) :
    Solvent o.st ↔ total δ.storage + δ.tx.msgValue.val ≤ δ.selfBalance.val := by
  unfold Solvent; rw [(deposit_exact run).1, (deposit_exact run).2]
/-- **`deposit` keeps the invariant**, from the world before the payment, which `World.enter`
credits, to the world after the call. -/
theorem deposit_keeps {w w' : World WETH9} {tx : TTx} (hs : WorldSolvent w)
    (run : Transacts w tx depositCall w') : WorldSolvent w' := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨h₁, h₂, h₃⟩ := enter_credits he
  refine WorldSolvent.ofState.2 ((deposit_solvent_iff hr).2 ?_)
  show total σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val
  unfold WorldSolvent at hs; rw [h₁, h₂, h₃]; omega

/-! ## What solvency gives -/
/-- **The contract's Ether covers every single holder.** -/
theorem balance_covers (h : Solvent σ) (k : Word) : bal σ.storage k ≤ σ.selfBalance.val :=
  Int.le_trans (balances.le_sum _ k) h
/-- **The checked credit of `transferFrom` cannot overflow**: after the allowance step and the debit
the credited balance, for a self-transfer too, has room for `wad`. -/
theorem credit_fits (h : Solvent σ) (ha : Spent σ.storage c src wad t)
    (hu : Adds balances t src (-wad.val) u) (dst : Word) :
    bal u dst + wad.val < Semantics.uintBound := by
  have h₁ : total u = total σ.storage + -wad.val := hu.sum.trans (congrArg (· + -wad.val) ha.sum)
  have h₂ : bal u dst ≤ total u := balances.le_sum u dst
  have := (word_bounds σ.selfBalance).2; unfold Solvent at h; omega
theorem Solvent.passes (h : Solvent σ) : Passes σ.storage c src dst wad ↔
    wad.val ≤ bal σ.storage src ∧ (Limited σ.storage c src → wad.val ≤ allow σ.storage src c) := by
  refine ⟨fun p => ⟨p.funded, p.allowed⟩, fun ⟨hf, hl⟩ => ⟨hf, hl, fun e => ?_⟩⟩
  obtain ⟨u, hu⟩ := (adds_iff (s := σ.storage) (k := src) (d := -wad.val)).2 (by
    have := bounds σ.storage (balances.cell src); have := PrimTy.uint_nonneg wad; arith)
  have ha : Spent σ.storage src src wad σ.storage := by unfold Spent; rw [if_neg fun l => l.1 rfl]
  have h₁ := credit_fits h ha hu dst
  rwa [show bal u dst = bal σ.storage dst from hu.other (Ne.symm e)] at h₁
/-- When `transferFrom` commits, for an arbitrary typed store. -/
theorem transferFrom_commits_iff (σ : FromState) : (∃ o, Prog.run σ fromCall = .ok o) ↔
    Passes σ.storage σ.tx.msgSender σ.env.2.2.2.1 σ.env.2.2.1 σ.env.2.1 := by
  rw [← paid_iff, ← transferFrom_runs σ fun _ => True]; simp only [and_true]
/-- **Under the invariant a funded and allowed `transferFrom` commits**, so no credit fails. -/
theorem transferFrom_commits {σ : FromState} (h : Solvent σ) : (∃ o, Prog.run σ fromCall = .ok o) ↔
    σ.env.2.1.val ≤ bal σ.storage σ.env.2.2.2.1 ∧
      (Limited σ.storage σ.tx.msgSender σ.env.2.2.2.1 →
        σ.env.2.1.val ≤ allow σ.storage σ.env.2.2.2.1 σ.tx.msgSender) :=
  (transferFrom_commits_iff σ).trans h.passes
/-- **Under the invariant a funded `transfer` commits.** -/
theorem transfer_commits {σ : SendState} (h : Solvent σ) : (∃ o, Prog.run σ sendCall = .ok o) ↔
    σ.env.1.val ≤ bal σ.storage σ.tx.msgSender := by
  have p := h.passes (c := σ.tx.msgSender) (src := σ.tx.msgSender) (dst := σ.env.2.1) (wad := σ.env.1)
  rw [← paid_iff, ← transfer_runs σ fun _ => True] at p; simp only [and_true] at p
  exact p.trans (and_iff_left_of_imp fun _ l => absurd rfl l.1)

/-! ## Controls -/
/-- `1` holds 5, `2` holds `b`, and `1` allows `3` to take `a`. -/
def book (b a : Word) : Storage WETH9 :=
  let put s (p : SRef WETH9 (.prim .uint)) v := (s.save p (.prim v)).getD s
  put (put (put (Storage.init WETH9) (balances.cell ⟨1, rfl⟩) ⟨5, rfl⟩) (balances.cell ⟨2, rfl⟩) b)
    (allowCell ⟨1, rfl⟩ ⟨3, rfl⟩) a
/-- The largest `uint`. -/ def top : Word :=
  ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, rfl⟩
/-- `caller` calls `transferFrom(1, dst, 5)`; the contract at `9` holds `ether`. -/
def pull (s : Storage WETH9) (caller dst ether : Word) : FromState :=
  { storage := s, H := [], heap := Heap.empty, env := (s, ⟨5, rfl⟩, dst, ⟨1, rfl⟩, ()),
    selfBalance := ether, tx := { msgSender := caller, selfAddress := ⟨9, rfl⟩ } }
/-- `1` calls `transfer(dst, 5)`. -/
def push (s : Storage WETH9) (dst ether : Word) : SendState :=
  { storage := s, H := [], heap := Heap.empty, env := (⟨5, rfl⟩, dst, ()),
    selfBalance := ether, tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩ } }
/-- The run reverts without data. -/
def reverts {α : Type} (x : TRes α) : Bool := match x with | .error .revert => true | _ => false
theorem reverts_eq {α : Type} {x : TRes α} (h : reverts x = true) : x = .error .revert := by
  unfold reverts at h; split at h
  · rfl
  · cases h
/-- **Every case of `transferFrom` commits somewhere**: a self-transfer (`dst` is 1) and distinct
accounts, each with a limited allowance, with the unlimited one, and by the holder. So does `transfer`. -/
theorem every_case_commits : let limited := book ⟨0, rfl⟩ ⟨7, rfl⟩; let unlimited := book ⟨0, rfl⟩ top
    Limited limited ⟨3, rfl⟩ ⟨1, rfl⟩ ∧ allow unlimited ⟨1, rfl⟩ ⟨3, rfl⟩ = top.val ∧
    (∀ p ∈ [(limited, (⟨3, rfl⟩ : Word)), (unlimited, ⟨3, rfl⟩), (limited, ⟨1, rfl⟩)],
      ∀ dst ∈ [(⟨1, rfl⟩ : Word), ⟨2, rfl⟩],
        (Prog.run (pull p.1 p.2 dst ⟨5, rfl⟩) fromCall).isOk = true) ∧
    ∀ dst ∈ [⟨1, rfl⟩, ⟨2, rfl⟩], (Prog.run (push limited dst ⟨5, rfl⟩) sendCall).isOk = true :=
  ⟨⟨fun e => absurd (congrArg Subtype.val e) (by decide), by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
/-- **The invariant is needed.** In this typed store `1` holds 5 and `2` the largest `uint`, and no
Ether balance covers the sum. The transfer of 5 from `1` to `2` is funded, needs no allowance and
its debit is in range; the credit is not, and with the largest balance both functions revert. -/
theorem credit_reverts : let s := book top ⟨0, rfl⟩
    (∀ ether, ¬ Solvent (push s ⟨2, rfl⟩ ether)) ∧ bal s ⟨1, rfl⟩ = 5 ∧
    ¬ Limited s ⟨1, rfl⟩ ⟨1, rfl⟩ ∧
    (∃ u, Adds balances s ⟨1, rfl⟩ (-5) u ∧ ¬ bal u ⟨2, rfl⟩ + 5 < Semantics.uintBound) ∧
    Prog.run (push s ⟨2, rfl⟩ top) sendCall = .error .revert ∧
    Prog.run (pull s ⟨1, rfl⟩ ⟨2, rfl⟩ top) fromCall = .error .revert := by
  intro s
  have h₁ : bal s ⟨1, rfl⟩ = 5 := by decide +kernel
  have h₂ : bal s ⟨2, rfl⟩ = top.val := by decide +kernel
  have r₁ : Prog.run (push s ⟨2, rfl⟩ top) sendCall = .error .revert := reverts_eq (by decide +kernel)
  refine ⟨fun e h => ?_, h₁, fun l => l.1 rfl, ?_, r₁, reverts_eq (by decide +kernel)⟩
  · have h : Solvent (push s ⟨2, rfl⟩ top) := Int.le_trans h (Int.le_of_lt_add_one (word_bounds e).2)
    obtain ⟨o, h⟩ := (transfer_commits h).2 (show (5 : Int) ≤ bal s ⟨1, rfl⟩ by rw [h₁]; decide)
    rw [r₁] at h; cases h
  · obtain ⟨u, hu⟩ := (adds_iff (s := s) (k := ⟨1, rfl⟩) (d := -5)).2 (by rw [h₁]; decide)
    refine ⟨u, hu, ?_⟩
    rw [show bal u ⟨2, rfl⟩ = _ from (hu.other fun e =>
      absurd (congrArg Subtype.val e) (by decide)).trans h₂]; decide
/-- **`deposit_solvent_iff`'s premise is needed for a caller equal to the contract.** The contract
holds 5, all recorded, and calls its own `deposit` with 5. A payment to oneself moves no Ether
(`State.pay`), so nothing is credited, and the invariant breaks. -/
theorem selfCall_breaks : ∃ δ : DepositState, δ.tx.msgSender = δ.tx.selfAddress ∧
    δ.tx.msgValue.val ≤ δ.selfBalance.val ∧ Solvent δ ∧
    ∃ o, Prog.run δ depositCall = .ok o ∧ ¬ Solvent o.st := by
  obtain ⟨t, ht⟩ := (adds_iff (s := Storage.init WETH9) (k := ⟨9, rfl⟩) (d := 5)).2 (by decide +kernel)
  have e : total t = 5 := ht.sum.trans (congrArg (· + 5) balances.initial)
  let δ : DepositState :=
    { storage := t, H := [], heap := Heap.empty, env := ([], t, ()), selfBalance := ⟨5, rfl⟩,
      tx := { msgSender := ⟨9, rfl⟩, selfAddress := ⟨9, rfl⟩, msgValue := ⟨5, rfl⟩ } }
  have h₁ : bal t ⟨9, rfl⟩ ≤ total t := balances.le_sum t _
  have h₂ : 0 ≤ bal t ⟨9, rfl⟩ := (bounds _ _).1
  obtain ⟨u, hu⟩ := (adds_iff (s := t) (k := ⟨9, rfl⟩) (d := 5)).2 (by unfold Semantics.uintBound; omega)
  obtain ⟨o, r, -⟩ := (deposit_runs δ fun _ => True).2 ⟨u, hu, trivial⟩
  refine ⟨δ, rfl, Int.le_refl _, Int.le_of_eq e, o, r, fun h => ?_⟩
  have h : total t + 5 ≤ 5 := (deposit_solvent_iff r).1 h
  omega
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @sum_kept; have := @deposit_exact; have := @initial_solvent; have := @keeps_solvent
  have := @keeps_world; have := @deposit_solvent_iff; have := @deposit_keeps
  have := @balance_covers; have := @credit_fits; have := @transferFrom_commits
  have := @transfer_commits; have := every_case_commits; have := credit_reverts
  have := selfCall_breaks; trivial
/-- info: 'Solidity.Examples.SumInvariants.WETH9.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.WETH9
