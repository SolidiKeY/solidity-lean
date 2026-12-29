import Solidity.Examples.Benchmark.Patterns.RateLimiter
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.TotalSpecs.Support

/-!
# RateLimiter: a total specification of `withdraw(amount)`
**When the payment fails.** `transfer` reverts exactly if the contract holds less than `amount`, or
the transaction's oracle records a recipient response that is not `ok` (`payment_fails_iff`); no
recorded response counts as acceptance. A payment to the contract itself moves nothing but still
needs the funds. The oracle is not a term of the logic, so `requires` states acceptance as
`⟨ bool ok = payable(msg.sender).send(amount); ⟩ ok`, run in the entry state: `send` succeeds there
exactly when the later `transfer` does (`pays_iff`), since nothing before it changes the balance or
the transaction.
**No premise on callbacks.** `TotalSpec` is about `Prog.run`, in which the recipient of a transfer
changes no state. Runs in which it may (`ExecP`) are not treated here. It is also about the body
alone: the entry check that `msg.value` is 0 and gas are outside.
**Why the proof is about runs.** The calculus closes a diamond over a `transfer` to `false`
(`LeanTaclet.transferDiamond`), so `sol_symex` cannot prove that the call returns. `withdraw_ends`
describes every run of the body instead; the port's box obligation then follows by `sol_close`.
-/
namespace Solidity.Examples.TotalSpecs.RateLimiter
open scoped Scoped
open Solidity.Examples.Benchmark.Patterns.RateLimiter
open MappingSum MappingSum.Runs PaymentConditions
open Solidity.Examples.SumInvariants.Withdrawal
open Solidity.Examples.SumInvariants.Burnable (root_frame)
local instance : InContract := ⟨RateLimiter⟩
/-! ## The specification -/
def withdrawCall : Fml RateLimiter [] := dl!{ [ withdraw(amount); ] true }
/-- The body of `withdraw`, `updatePeriod()` a call in it. -/
abbrev withdrawBody := call_part% 2 withdrawCall
/-- The new period end, or the period's amount plus `amount`, fits in a word. The bounds are written
as subtractions, which cannot overflow. -/
abbrev fitsReq : Fml RateLimiter [.val .uint] := cdlIn![uint se1]{
  (currentPeriodEnd < block.timestamp → block.timestamp <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - period) ∧
  (currentPeriodEnd >= block.timestamp → currentPeriodAmount <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - se1) }
/-- The period's new amount, `amount` alone after a rollover, is below the limit. -/
abbrev limitReq : Fml RateLimiter [.val .uint] := cdlIn![uint se1]{
  (currentPeriodEnd < block.timestamp → se1 < limit) ∧
  (currentPeriodEnd >= block.timestamp → currentPeriodAmount + se1 < limit) }
/-- The contract has the funds and the caller accepts the payment. -/
abbrev paysReq : Fml RateLimiter [.val .uint] := cdlIn![uint se1]{
  se1 <= selfBalance ∧ ⟨ bool ok = payable(msg.sender).send(se1); ⟩ ok == true }
/-- `requires`: the three together. `limitReq` is read under `fitsReq`, where its sum is exact. -/
abbrev withdrawReq : Fml RateLimiter [.val .uint] := .and fitsReq (.and limitReq paysReq)
/-- `ensures`: the amount is below the limit; the new period end and amount, after a rollover and
within the period; the caller's ledger entry falls by `amount`, or stays if the caller is the
contract itself; every other entry stays. -/
abbrev withdrawEns : Fml RateLimiter ([] ++ (Olds ++ [.val .uint])) :=
  cdlIn![uint se1, old, oldNet]{
  find(storage, currentPeriodAmount) < find(storage, limit) ∧
  (find(old, currentPeriodEnd) < block.timestamp →
    find(storage, currentPeriodEnd) = block.timestamp + find(old, period) ∧
      find(storage, currentPeriodAmount) = se1) ∧
  (find(old, currentPeriodEnd) >= block.timestamp →
    find(storage, currentPeriodEnd) = find(old, currentPeriodEnd) ∧
      find(storage, currentPeriodAmount) = find(old, currentPeriodAmount) + se1) ∧
  (msg.sender != this → net(msg.sender) = net(oldNet, msg.sender) - toInt(se1)) ∧
  (msg.sender = this → net(msg.sender) = net(oldNet, msg.sender)) ∧
  (∀ uint k; (k != msg.sender → net(k) = net(oldNet, k))) }
/-- The frame: `period` and `limit` stay. -/
abbrev withdrawFrame : Fml RateLimiter ([] ++ (Olds ++ [.val .uint])) :=
  cdlIn![uint se1, old, oldNet]{
  find(storage, period) = find(old, period) ∧ find(storage, limit) = find(old, limit) }
/-! ## Steps of a run -/
section Steps
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {b b₁ : Prop} {Q : State C Δ → Prop}
/-- A step whose outcomes are described by `h₁`, then the rest from where it ends. -/
theorem Ends.bind {step : TStep C Γ Ξ} {next : TStep C Ξ Δ} {R : State C Ξ → Prop}
    (h₁ : Ends σ (TRun.seq step TRun.nil) b₁ R) (hb : b → b₁)
    (h : ∀ t, b₁ → R t → Ends t next b Q) : Ends σ (TRun.seq step next) b Q := by
  unfold Ends TRun.seq at h₁
  cases hr : step σ <;> rw [hr] at h₁
  · exact .stop (h₁.2 ▸ hr) (mt hb h₁.1)
  · exact .seq hr (h _ h₁.1 h₁.2)
/-- A binary operator on two `uint` operands that evaluate. -/
theorem eval_bin {op : BinOp} {x y : Val C Γ .uint} {v w : Word} {ha hq} (hx : x.evalT σ = .ok v)
    (hy : y.evalT σ = .ok w) (hs : op.shortT (p := .uint) v = none := by rfl) :
    (Val.binop op ha hq x y).evalT σ = TRes.ofOpt (op.evalT ha v w) := by
  show (x.evalT σ >>= _) = _; rw [hx, ok_bind, hs]
  show (y.evalT σ >>= _) = _; rw [hy]; rfl
/-- A nonnegative integer is a word, or it is too large and a checked operation fails. -/
theorem checked {n : Int} (h₀ : 0 ≤ n) :
    (∃ v : Word, PrimTy.uint.ofInt? n = some v ∧ v.val = n ∧ n < Semantics.uintBound) ∨
      PrimTy.uint.ofInt? n = none ∧ ¬ n < Semantics.uintBound := by
  by_cases h : n < Semantics.uintBound
  · exact .inl ⟨⟨n, decide_eq_true ⟨h₀, h⟩⟩, dif_pos _, rfl, h⟩
  · exact .inr ⟨dif_neg fun h' => h (of_decide_eq_true h').2, h⟩
namespace Ends
/-- A call that returns nothing: the caller's locals come back. -/
theorem callNone {ps Γf : Ctx} {args : Args C Γ ps} {a : TEnv C σ.H ps} {ext : Ext ([] ++ ps) Γf}
    {body : TStep C ([] ++ ps) Γf} {Q : State C Γ → Prop} (ha : args.evalT σ = .ok a)
    (h : Ends (σ.withEnv a) body b fun t => ∀ e : σ.H <+: t.H, Q (t.withEnv (TEnv.wk e Γ σ.env))) :
    Ends σ (TRun.seq (TRun.call args .none ext body) TRun.nil) b Q := by
  unfold Ends TRun.seq TRun.call at *; rw [ha, ok_bind]
  revert h; dsimp only [CallRet.enterT]
  cases body (σ.withEnv a) <;> first | exact id | exact fun h => ⟨h.1, h.2 _⟩
/-- `if (c) … else …` whose condition evaluates. -/
theorem ite {c : Val C Γ .bool} {v : Bool} {h₁ : Ext Γ Ξ} {thn : TStep C Γ Ξ} {Ξ' : Ctx}
    {h₂ : Ext Γ Ξ'} {els : TStep C Γ Ξ'} {Q : State C Γ → Prop} (hc : c.evalT σ = .ok v)
    (ht : v = true → Ends σ thn b fun t => Q (t.drop h₁))
    (he : v = false → Ends σ els b fun t => Q (t.drop h₂)) :
    Ends σ (TRun.seq (TRun.ite c h₁ thn h₂ els) TRun.nil) b Q := by
  unfold Ends TRun.seq TRun.ite at *; rw [hc, ok_bind]
  cases v
  · revert he; dsimp only [boolT]; cases els σ <;> exact fun h => h rfl
  · revert ht; dsimp only [boolT]; cases thn σ <;> exact fun h => h rfl
/-- `require(c);` passes exactly if `c` is true. -/
theorem require {c : Val C Γ .bool} {p : Prop} [Decidable p] {next : TStep C Γ Δ}
    (hc : c.evalT σ = .ok (decide p : Bool)) (hb : b → p) (h : p → Ends σ next b Q) :
    Ends σ (TRun.seq (TRun.require c) next) b Q := by
  by_cases hp : p
  · refine .seq (o := ⟨σ, List.prefix_refl _⟩) ?_ (h hp)
    show (_ >>= _) = _; rw [hc, decide_eq_true hp]; rfl
  · refine .stop ?_ (mt hb hp)
    show (_ >>= _) = _; rw [hc, decide_eq_false hp]; rfl
/-- `uint x = e;` for a checked `e`: it succeeds exactly if the integer fits. -/
theorem declChecked {e : Val C Γ .uint} {n : Int} {next : TStep C (.val .uint :: Γ) Δ}
    (he : e.evalT σ = TRes.ofOpt (PrimTy.uint.ofInt? n)) (h₀ : 0 ≤ n)
    (hb : b → n < Semantics.uintBound)
    (h : ∀ v : Word, v.val = n → e.evalT σ = .ok v → Ends (σ.push (t := .val .uint) v) next b Q) :
    Ends σ (TRun.seq (TRun.declLocal .uint (some e)) next) b Q := by
  rcases checked h₀ with ⟨v, hv, ev, -⟩ | ⟨hv, big⟩ <;> rw [hv] at he
  · refine .seq (o := ⟨σ.push (t := .val .uint) v, List.prefix_refl _⟩) ?_ (h v ev he)
    show (_ >>= _) = _; rw [he]; rfl
  · refine .stop ?_ (mt hb big)
    show (_ >>= _) = _; rw [he]; rfl
/-- `l = e;` for a checked `e`: it succeeds exactly if the integer fits. -/
theorem assignChecked {l : Loc C Γ (.prim .uint)} {e : Val C Γ .uint} {n : Int}
    (p : SRef C (.prim .uint)) {next : TStep C Γ Δ}
    (he : e.evalT σ = TRes.ofOpt (PrimTy.uint.ofInt? n)) (h₀ : 0 ≤ n)
    (hb : b → n < Semantics.uintBound)
    (h : ∀ v t, v.val = n → σ.storage.save p (.prim v) = some t →
      Ends (σ.withStorage t) next b Q)
    (hl : l.resolveT σ = .ok p := by rfl) (hp : p.path.total = true := by rfl) :
    Ends σ (TRun.seq (TRun.assign l (.val e)) next) b Q := by
  rcases checked h₀ with ⟨v, hv, ev, -⟩ | ⟨hv, big⟩ <;> rw [hv] at he
  · obtain ⟨t, ht⟩ := Storage.save_of_find (find_word σ.storage hp) (.prim v)
    refine .seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (h v t ev ht)
    show ((_ >>= _) >>= _) = _; rw [he]; show (l.resolveT σ >>= _) = _; rw [hl]
    show (TRes.ofOpt (σ.storage.save p (.prim v)) >>= _) = _; rw [ht]; rfl
  · refine .stop ?_ (mt hb big)
    show ((_ >>= _) >>= _) = _; rw [he]; rfl
/-- `x += a;` on a state variable: it succeeds exactly if the sum fits. -/
theorem addRoot {name : Name} {hr : C.rootType name = some (.prim .uint)}
    {a : Simple C Γ .uint} {next : TStep C Γ Δ} (hp : (SRef.ofRoot name hr).path.total = true)
    (hb : b → readWord σ.storage (.ofRoot name hr) + (a.evalT σ).val < Semantics.uintBound)
    (h : ∀ v t, v.val = readWord σ.storage (.ofRoot name hr) + (a.evalT σ).val →
      σ.storage.save (.ofRoot name hr) (.prim v) = some t → Ends (σ.withStorage t) next b Q) :
    Ends σ (TRun.seq (TRun.opAssign .add (.root name hr) (.simple a)) next) b Q := by
  have hf := find_word σ.storage hp
  have run : TRun.opAssign .add (.root name hr) (.simple a) σ =
      (TRes.ofOpt (PrimTy.uint.ofInt? (readWord σ.storage (.ofRoot name hr) + (a.evalT σ).val)) >>=
        fun v => TRes.ofOpt (σ.storage.save (.ofRoot name hr) (.prim v)) >>= fun t =>
          pure ⟨σ.withStorage t, List.prefix_refl _⟩) := by
    show opStoreT σ .add (.ofRoot name hr) (a.evalT σ) = _; unfold opStoreT; rw [hf]; rfl
  have := bounds σ.storage (.ofRoot name hr); have := word_bounds (a.evalT σ)
  rcases checked (n := readWord σ.storage (.ofRoot name hr) + (a.evalT σ).val) (by omega) with
    ⟨v, hv, ev, -⟩ | ⟨hv, big⟩ <;> rw [hv] at run
  · obtain ⟨t, ht⟩ := Storage.save_of_find hf (.prim v)
    refine .seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (h v t ev ht)
    rw [run, show TRes.ofOpt (some v) = .ok v from rfl, ok_bind, ht]; rfl
  · exact .stop (run.trans rfl) (mt hb big)
end Ends
end Steps
/-! ## Every run of `withdraw` -/
abbrev periodAt : SRef RateLimiter (.prim .uint) := .ofRoot "period" rfl
abbrev limitAt : SRef RateLimiter (.prim .uint) := .ofRoot "limit" rfl
abbrev periodEndAt : SRef RateLimiter (.prim .uint) := .ofRoot "currentPeriodEnd" rfl
abbrev periodAmountAt : SRef RateLimiter (.prim .uint) := .ofRoot "currentPeriodAmount" rfl
/-- The end of the current period: a new period starts if `currentPeriodEnd` has passed. -/
def newEnd {Γ : Ctx} (σ : State RateLimiter Γ) : Int :=
  if readWord σ.storage periodEndAt < σ.tx.timestamp.val then
    σ.tx.timestamp.val + readWord σ.storage periodAt else readWord σ.storage periodEndAt
/-- The amount already withdrawn in the current period: 0 if it is new. -/
def used {Γ : Ctx} (σ : State RateLimiter Γ) : Int :=
  if readWord σ.storage periodEndAt < σ.tx.timestamp.val then 0
  else readWord σ.storage periodAmountAt
/-- The success condition of `withdraw(a)`. A limit is a word, so an amount below it fits. -/
def Succeeds {Γ : Ctx} (σ : State RateLimiter Γ) (a : Word) : Prop :=
  (readWord σ.storage periodEndAt < σ.tx.timestamp.val →
    σ.tx.timestamp.val + readWord σ.storage periodAt < Semantics.uintBound) ∧
  used σ + a.val < readWord σ.storage limitAt ∧ σ.canPay σ.tx.msgSender a = true
/-- From `σ` to `t` the period is updated, its amount grows by `a` and `a` is paid to the caller. -/
structure Withdrawn {Γ Δ} (σ : State RateLimiter Γ) (a : Word) (t : State RateLimiter Δ) :
    Prop where
  period : readWord t.storage periodAt = readWord σ.storage periodAt
  limit : readWord t.storage limitAt = readWord σ.storage limitAt
  periodEnd : readWord t.storage periodEndAt = newEnd σ
  periodAmount : readWord t.storage periodAmountAt = used σ + a.val
  net : t.net = (σ.pay σ.tx.msgSender a.val).net
  balance : t.selfBalance = (σ.pay σ.tx.msgSender a.val).selfBalance
  tx : t.tx = σ.tx
/-- **`withdraw(amount)` in every state**: it commits exactly under `Succeeds`, then as `Withdrawn`
says, and otherwise reverts. -/
theorem withdraw_ends (σ : State RateLimiter [.val .uint]) :
    Ends σ (fun σ => Prog.run σ withdrawBody) (Succeeds σ σ.env.1)
      fun t => Withdrawn σ σ.env.1 t ∧ (t.env.2.1 : Word) = σ.env.1 := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  have ha := word_bounds σ.env.1
  refine Ends.bind (R := fun τ => (readWord τ.storage periodAt = readWord σ.storage periodAt ∧
    readWord τ.storage limitAt = readWord σ.storage limitAt ∧
    readWord τ.storage periodEndAt = newEnd σ ∧ readWord τ.storage periodAmountAt = used σ) ∧
    τ.net = σ.net ∧ τ.selfBalance = σ.selfBalance ∧ τ.tx = σ.tx ∧ (τ.env.1 : Word) = σ.env.1)
    ?_ And.left ?_
  · refine Ends.callNone rfl (Ends.ite (eval_bin (eval_read (p := periodEndAt) rfl rfl) rfl)
      (fun roll => ?_) fun roll => ?_)
    · have roll : readWord σ.storage periodEndAt < σ.tx.timestamp.val := of_decide_eq_true roll
      refine Ends.assignChecked periodEndAt (eval_bin rfl (eval_read (p := periodAt) rfl rfl))
        (Int.add_nonneg (word_bounds _).1 (word_bounds _).1) (fun h => h roll) fun v t ev ht => ?_
      refine .assign periodAmountAt fun u hu => .nil (fun _ => ev ▸ (word_bounds v).2)
        fun _ => ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
      · exact (root_frame (by decide) hu).trans (root_frame (by decide) ht)
      · exact (root_frame (by decide) hu).trans (root_frame (by decide) ht)
      · exact ((root_frame (by decide) hu).trans ((read_save ht).trans ev)).trans (if_pos roll).symm
      · exact (read_save hu).trans (if_pos roll).symm
    · have roll : ¬ readWord σ.storage periodEndAt < σ.tx.timestamp.val := of_decide_eq_false roll
      exact .nil (fun h => absurd h roll) fun _ =>
        ⟨⟨rfl, rfl, (if_neg roll).symm, (if_neg roll).symm⟩, rfl, rfl, rfl, rfl⟩
  rintro τ hroll ⟨⟨hp, hl, hE, hu⟩, hn, hsb, htx, he⟩
  have hL := bounds σ.storage limitAt
  have h₀ := bounds τ.storage periodAmountAt; rw [hu] at h₀
  have read := eval_read (σ := τ) (l := .root "currentPeriodAmount" rfl)
    (p := periodAmountAt) rfl rfl
  have hw : (word τ.storage periodAmountAt).val + (τ.env.1 : Word).val = used σ + σ.env.1.val := by
    rw [he]; exact congrArg (· + _) hu
  have fits : Succeeds σ σ.env.1 → used σ + σ.env.1.val < Semantics.uintBound :=
    fun h => Int.lt_trans h.2.1 hL.2
  refine Ends.declChecked
    ((eval_bin read rfl).trans (congrArg (fun n => TRes.ofOpt (PrimTy.uint.ofInt? n)) hw))
    (by omega) fits fun v ev run => ?_
  let ρ := τ.push (t := .val .uint) v
  have read' := eval_read (σ := ρ) (l := .root "currentPeriodAmount" rfl)
    (p := periodAmountAt) rfl rfl
  have run' : (Val.binop .add rfl rfl (.read (.root "currentPeriodAmount" rfl))
      (.simple (.local (.there .here))) : Val RateLimiter _ .uint).evalT ρ = .ok v := run
  refine Ends.require (eval_bin rfl read') (fun _ => ?_) fun _ => ?_
  · show readWord τ.storage periodAmountAt ≤ v.val; omega
  have hlim : (word ρ.storage limitAt).val = readWord σ.storage limitAt := hl
  refine Ends.require (eval_bin run' (eval_read (p := limitAt) rfl rfl))
    (fun h => by rw [hlim, ev]; exact h.2.1) fun below => ?_
  rw [hlim, ev] at below
  have hsum : readWord ρ.storage periodAmountAt + (τ.env.1 : Word).val = used σ + σ.env.1.val := hw
  refine Ends.addRoot rfl (fun h => hsum ▸ fits h) fun w u ew hu' => ?_
  have ew : w.val = used σ + σ.env.1.val := ew.trans hsum
  have hc : τ.canPay τ.tx.msgSender τ.env.1 = σ.canPay σ.tx.msgSender σ.env.1 := by
    unfold State.canPay; rw [hsb, htx, he]
  rw [show Succeeds σ σ.env.1 = (τ.canPay τ.tx.msgSender τ.env.1 = true) from
    propext ⟨fun h => hc ▸ h.2.2, fun h => ⟨hroll, below, hc ▸ h⟩⟩]
  refine .transfer fun _ => ⟨⟨(root_frame (by decide) hu').trans hp,
    (root_frame (by decide) hu').trans hl,
    (root_frame (by decide) hu').trans hE, (read_save hu').trans ew, ?_, ?_, htx⟩, he⟩
  · show (τ.pay τ.tx.msgSender τ.env.1.val).net = _
    unfold State.pay; dsimp only; rw [hn, htx, he]
  · show (τ.pay τ.tx.msgSender τ.env.1.val).selfBalance = _
    unfold State.pay; dsimp only; rw [hsb, htx, he]
/-! ## `requires` as a condition on the state -/
section Clauses
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b : Tm C Γ (.val .uint)} {x y : Word}
/-- A state variable read in a formula. -/
theorem evalRoot {st : Tm C Γ .st} {s : Storage C} {name : Name}
    {hr : C.rootType name = some (.prim .uint)} (hs : st.eval σ = some s)
    (hp : (SRef.ofRoot name hr).path.total = true := by rfl) :
    (Tm.app2 .find st (.app0 (.root name hr))).eval σ = some (word s (.ofRoot name hr)) := by
  show ((st.eval σ).bind fun a => (some (SRef.ofRoot name hr)).bind fun b =>
    (a.find b).bind fun v => some v.view) = _
  rw [hs]; dsimp only [Option.bind]; rw [find_word s hp]; rfl
/-- A checked term whose integer fits. -/
theorem evalFits {t : Tm C Γ (.val .uint)} {n : Int} (h : t.eval σ = PrimTy.uint.ofInt? n)
    (h₀ : 0 ≤ n) (fits : n < Semantics.uintBound) : ∃ v : Word, t.eval σ = some v ∧ v.val = n :=
  let ⟨v, hv, ev, _⟩ := (checked h₀).resolve_right fun h => h.2 fits; ⟨v, h.trans hv, ev⟩
/-- A binary operator in a formula. -/
theorem evalBin {op : BinOp} {hq : op.accepts .uint = true}
    (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    (Tm.app2 (.binop op hq) a b).eval σ = binopT op hq x (some y) := by
  show (a.eval σ).bind (fun a => binopT op hq a (b.eval σ)) = _; rw [ha, hb]; rfl
/-- A checked sum in a formula. -/
theorem evalAdd (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    (Tm.app2 (.binop .add rfl) a b).eval σ = PrimTy.uint.ofInt? (x.val + y.val) := evalBin ha hb
/-- A condition as a formula. -/
abbrev isTrue (c : Tm C Γ (.val .bool)) : Fml C Γ := .eq c (.app0 (.lit true))
/-- A condition holds as a formula if it holds. -/
theorem holdsTrue {c : Tm C Γ (.val .bool)} {p : Prop} [Decidable p]
    (h : c.eval σ = some (decide p : Bool)) : holds σ (isTrue c) ↔ p :=
  (holds_eq_of_eval (p := .bool) (y := true) h rfl).trans decide_eq_true_iff
/-- `<`, `<=`, `>=` and `=` on two operands that evaluate. -/
theorem holdsLt (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    holds σ (isTrue (.app2 (.binop .lt rfl) a b)) ↔ x.val < y.val := holdsTrue (evalBin ha hb)
@[inherit_doc holdsLt] theorem holdsLe (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    holds σ (isTrue (.app2 (.binop .le rfl) a b)) ↔ x.val ≤ y.val := holdsTrue (evalBin ha hb)
@[inherit_doc holdsLt] theorem holdsGe (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    holds σ (isTrue (.app2 (.binop .ge rfl) a b)) ↔ y.val ≤ x.val := holdsTrue (evalBin ha hb)
@[inherit_doc holdsLt] theorem holdsEq (ha : a.eval σ = some x) (hb : b.eval σ = some y)
    (h : x.val = y.val) :
    holds σ (.eq a b) := (holds_eq_of_eval ha hb).2 (Subtype.ext h)
end Clauses
/-- `paysReq` says that the payment succeeds: `send` accepts exactly what `transfer` does. -/
theorem pays_iff (σ : State RateLimiter [.val .uint]) :
    holds σ paysReq ↔ σ.canPay σ.tx.msgSender σ.env.1 = true :=
  ⟨fun h => Option.some.inj h.2.1, fun h =>
    ⟨(holdsLe rfl rfl).2 ((canPay_iff ..).1 h).1, congrArg some h, nofun⟩⟩
/-- `type(uint).max`. -/
def top : Word := ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935,
  by decide⟩
/-- `fitsReq` says that both sums fit. -/
theorem fits_iff (σ : State RateLimiter [.val .uint]) : holds σ fitsReq ↔
    (readWord σ.storage periodEndAt < σ.tx.timestamp.val →
      σ.tx.timestamp.val + readWord σ.storage periodAt < Semantics.uintBound) ∧
    (σ.tx.timestamp.val ≤ readWord σ.storage periodEndAt →
      readWord σ.storage periodAmountAt + σ.env.1.val < Semantics.uintBound) := by
  have hb : Semantics.uintBound = top.val + 1 := by decide
  have hP := bounds σ.storage periodAt; have hw := word_bounds σ.env.1
  obtain ⟨u, eu, vu⟩ := evalFits (n := top.val - readWord σ.storage periodAt)
    (evalBin (op := .sub) (σ := σ) (a := .app0 (.lit top)) rfl (evalRoot
      (st := .app0 .storage) (name := "period") (hr := rfl) rfl)) (by omega) (by omega)
  obtain ⟨w, ew, vw⟩ := evalFits (n := top.val - σ.env.1.val)
    (evalBin (op := .sub) (σ := σ) (a := .app0 (.lit top)) (b := .pvV .here) rfl rfl)
      (by omega) (by omega)
  refine and_congr (imp_congr (holdsLt (evalRoot rfl) rfl) ((holdsLe rfl eu).trans ?_))
    (imp_congr (holdsGe (evalRoot rfl) rfl) ((holdsLe (evalRoot rfl) ew).trans ?_))
  · show σ.tx.timestamp.val ≤ u.val ↔ _; omega
  · show readWord σ.storage periodAmountAt ≤ w.val ↔ _; omega
/-- **`requires` is exactly the success condition.** -/
theorem req_iff (σ : State RateLimiter [.val .uint]) :
    holds σ withdrawReq ↔ Succeeds σ σ.env.1 := by
  have hL := bounds σ.storage limitAt
  have hs : Tm.eval σ (.app0 .storage) = some σ.storage := rfl
  have ha : Tm.eval σ (.pvV .here) = some σ.env.1 := rfl
  have ht : Tm.eval σ (.app0 (.env .timestamp)) = some σ.tx.timestamp := rfl
  have below (fits : readWord σ.storage periodAmountAt + σ.env.1.val < Semantics.uintBound) :
      holds σ cdlIn![uint se1]{ currentPeriodAmount + se1 < limit } ↔
        readWord σ.storage periodAmountAt + σ.env.1.val < readWord σ.storage limitAt := by
    obtain ⟨v, ev, vv⟩ := evalFits (evalAdd (evalRoot (name := "currentPeriodAmount") (hr := rfl)
      hs) ha) (Int.add_nonneg (bounds ..).1 (word_bounds _).1) fits
    exact (holdsLt ev (evalRoot hs)).trans (vv ▸ Iff.rfl)
  have lt : _ ↔ readWord σ.storage periodEndAt < _ := holdsLt (evalRoot (hr := rfl) hs) ht
  have ge : _ ↔ _ ≤ readWord σ.storage periodEndAt := holdsGe (evalRoot (hr := rfl) hs) ht
  have amt : _ ↔ _ < readWord σ.storage limitAt := holdsLt ha (evalRoot (hr := rfl) hs)
  show holds σ fitsReq ∧ (_ ∧ _) ∧ holds σ paysReq ↔ _
  rw [fits_iff, pays_iff]; unfold Succeeds used
  by_cases roll : readWord σ.storage periodEndAt < σ.tx.timestamp.val
  · rw [if_pos roll, Int.zero_add]
    exact ⟨fun h => ⟨h.1.1, amt.1 (h.2.1.1 (lt.2 roll)), h.2.2⟩, fun h =>
      ⟨⟨h.1, fun h' => absurd roll (Int.not_lt.2 h')⟩,
        ⟨fun _ => amt.2 h.2.1, fun h' => absurd roll (Int.not_lt.2 (ge.1 h'))⟩, h.2.2⟩⟩
  · rw [if_neg roll]; have stay := Int.not_lt.1 roll
    exact ⟨fun h => ⟨h.1.1, (below (h.1.2 stay)).1 (h.2.1.2 (ge.2 stay)), h.2.2⟩, fun h =>
      have fits := Int.lt_trans h.2.1 hL.2
      ⟨⟨h.1, fun _ => fits⟩, ⟨fun h' => absurd (lt.1 h') roll, fun _ => (below fits).2 h.2.1⟩,
        h.2.2⟩⟩
/-! ## `ensures`, and the total specification -/
/-- A payment changes one ledger entry, the recipient's, and none if that is the contract. -/
theorem netAt_pay {Γ : Ctx} (σ : State RateLimiter Γ) (w k : Word) (n : Int) :
    netAt (σ.pay w n) k =
      if k = w ∧ w ≠ σ.tx.selfAddress then netAt σ k - n else netAt σ k := by
  by_cases h : k = w
  · subst h; rw [net_pay]; by_cases hs : k = σ.tx.selfAddress
    · rw [if_pos hs, if_neg fun h => h.2 hs]
    · rw [if_neg hs, if_pos ⟨rfl, hs⟩]
  · rw [if_neg fun h' => h h'.1]; unfold netAt State.pay; dsimp only; split
    · rfl
    · rw [Semantics.lookupBy_setBy_ne h]
/-- What a committing run leaves satisfies `ensures` and the frame. -/
theorem ens_holds {Γ : Ctx} {σ : State RateLimiter Γ} {a : Word}
    {t : State RateLimiter [.oldNet, .old, .val .uint]} (ok : Succeeds σ a) (h : Withdrawn σ a t)
    (hn : t.env.1 = σ.net) (ho : t.env.2.1 = σ.storage) (ha : (t.env.2.2.1 : Word) = a) :
    holds t (.and withdrawEns withdrawFrame) := by
  have old : Tm.eval t (.pvS (.there .here)) = some σ.storage := congrArg some ho
  have amt : Tm.eval t (.pvV (.there (.there .here))) = some a := congrArg some ha
  have now : Tm.eval t (.app0 (.env .timestamp)) = some σ.tx.timestamp :=
    congrArg (fun x : TTx => some x.timestamp) h.tx
  have hE := h.periodEnd; have hA := h.periodAmount; have hb := ok.2.1
  unfold newEnd at hE; unfold used at hA hb
  have hL := bounds σ.storage limitAt
  have net (k : Word) : netAt t k = netAt (σ.pay σ.tx.msgSender a.val) k := by
    unfold netAt; rw [h.net]
  have snap (k : Word) : (Semantics.lookupBy k t.env.1).getD 0 = netAt σ k := by rw [hn]; rfl
  refine ⟨⟨(holdsLt (evalRoot rfl) (evalRoot rfl)).2 ?_, fun roll => ?_, fun stay => ?_,
    fun hs => ?_, fun hs => ?_, fun k hk => ?_⟩, holdsEq (evalRoot rfl) (evalRoot old) h.period,
    holdsEq (evalRoot rfl) (evalRoot old) h.limit⟩
  · show readWord t.storage periodAmountAt < readWord t.storage limitAt
    rw [h.periodAmount, h.limit]; exact ok.2.1
  · have roll : readWord σ.storage periodEndAt < σ.tx.timestamp.val :=
      (holdsLt (evalRoot old) now).1 roll
    rw [if_pos roll] at hE hA
    obtain ⟨v, ev, vv⟩ := evalFits (evalAdd now (evalRoot (name := "period") (hr := rfl) old))
      (Int.add_nonneg (word_bounds _).1 (word_bounds _).1) (ok.1 roll)
    exact ⟨holdsEq (evalRoot rfl) ev (hE.trans vv.symm),
      holdsEq (evalRoot rfl) amt (hA.trans (Int.zero_add _))⟩
  · have stay : ¬ readWord σ.storage periodEndAt < σ.tx.timestamp.val :=
      Int.not_lt.2 ((holdsGe (evalRoot old) now).1 stay)
    rw [if_neg stay] at hE hA hb
    obtain ⟨v, ev, vv⟩ := evalFits (evalAdd (evalRoot (name := "currentPeriodAmount") (hr := rfl)
      old) amt) (Int.add_nonneg (word_bounds _).1 (word_bounds _).1) (Int.lt_trans hb hL.2)
    exact ⟨holdsEq (evalRoot rfl) (evalRoot old) hE, holdsEq (evalRoot rfl) ev (hA.trans vv.symm)⟩
  · have hs : σ.tx.msgSender ≠ σ.tx.selfAddress := fun e => hs (congrArg some
      (show t.tx.msgSender = t.tx.selfAddress by rw [h.tx]; exact e))
    refine congrArg some (decide_eq_true ?_)
    show netAt t t.tx.msgSender = (Semantics.lookupBy t.tx.msgSender t.env.1).getD 0
      - (t.env.2.2.1 : Word).val
    rw [snap, net, ha, h.tx, netAt_pay, if_pos ⟨rfl, hs⟩]
  · have hs : σ.tx.msgSender = σ.tx.selfAddress := h.tx ▸ Option.some.inj hs
    refine congrArg some (decide_eq_true ?_)
    show netAt t t.tx.msgSender = (Semantics.lookupBy t.tx.msgSender t.env.1).getD 0
    rw [snap, net, h.tx, netAt_pay, if_neg fun h => h.2 hs]
  · have hk : k ≠ σ.tx.msgSender := fun e => hk (congrArg some
      (show k = t.tx.msgSender by rw [h.tx]; exact e))
    refine congrArg some (decide_eq_true ?_)
    show netAt t k = (Semantics.lookupBy k t.env.1).getD 0
    rw [snap, net, netAt_pay, if_neg fun h => hk h.1]
/-- **The total specification**: under `requires` a call returns with `ensures` and the frame, and
otherwise it reverts, for every caller, the contract itself included. -/
theorem withdraw_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) withdrawBody withdrawReq withdrawEns withdrawFrame := by
  refine ⟨fun σ hq => ?_, fun σ hq =>
    ⟨.revert, (withdraw_ends σ).reverts (mt (req_iff σ).2 hq), .inl rfl⟩⟩
  have ok := (req_iff σ).1 hq
  obtain ⟨o, hr⟩ := (withdraw_ends σ).iff.2 ok
  obtain ⟨-, h, ha⟩ := (withdraw_ends σ).ok hr
  show Modality.diamond.afterRunTR _ ((Prog.run σ withdrawBody).map _)
  rw [hr]
  exact ⟨ens_holds ok ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩ rfl rfl ha, nofun⟩
/-- **The port's obligation is valid** (`⊨ᶠ`), by the total specification at the box. The verdict
recorded in the port is about the calculus and is not changed by this. -/
theorem obligation_proved : ⊨ᶠ withdraw_obligation := by
  unfold withdraw_obligation
  -- `spec!{ … }` writes a call without results as `.rets .nil`, which enters the same frame
  total_contract .nonpayable (show TotalSpec (.rets .nil) _ _ _ _ from
    ⟨(withdraw_total (Γ := [])).normal, (withdraw_total (Γ := [])).revert⟩)
  all_goals (sol_symex; sol_close)
/-! ## The payment -/
/-- **When the payment fails**: for lack of funds, or if the recipient does not accept it. -/
theorem payment_fails_iff (σ : State RateLimiter [.val .uint]) :
    TRun.transfer (.simple (.env .msgSender rfl)) (.simple (.local .here)) σ = .error .revert ↔
      σ.selfBalance.val < σ.env.1.val ∨ ¬ RecipientAccepts σ σ.tx.msgSender σ.env.1 :=
  (transfer_failure_iff ..).trans (or_congr_left Int.not_le)
/-- The contract's balance; `ensures` cannot compare it, `\old` being storage and ledger only. -/
theorem withdraw_balance {σ : State RateLimiter [.val .uint]} {o}
    (run : Prog.run σ withdrawBody = .ok o) : o.st.selfBalance.val =
      if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
      else σ.selfBalance.val - σ.env.1.val := by
  obtain ⟨ok, h, -⟩ := (withdraw_ends σ).ok run
  rw [h.balance]; exact SumInvariants.Withdrawal.pay_balance ((canPay_iff ..).1 ok.2.2).1
/-! ## The limit -/
/-- **Two withdrawals in one period stay below the limit.** The second call starts from the storage
the first left, no later than that period's end; the caller and the ledger may differ, and the
first call may have started the period. -/
theorem two_withdrawals {σ τ : State RateLimiter [.val .uint]} {o₁ o₂}
    (run₁ : Prog.run σ withdrawBody = .ok o₁) (run₂ : Prog.run τ withdrawBody = .ok o₂)
    (next : τ.storage = o₁.st.storage)
    (same : τ.tx.timestamp.val ≤ readWord o₁.st.storage periodEndAt) :
    σ.env.1.val + τ.env.1.val < readWord σ.storage limitAt := by
  obtain ⟨-, h, -⟩ := (withdraw_ends σ).ok run₁
  obtain ⟨⟨-, below, -⟩, -, -⟩ := (withdraw_ends τ).ok run₂
  unfold used at below
  rw [next, if_neg (Int.not_lt.2 same), h.periodAmount, h.limit] at below
  have := bounds σ.storage periodAmountAt
  unfold used at below; split at below <;> omega
/-! ## Controls -/
/-- The account 1 withdraws 5 from the contract at 9, which holds 5 and has the storage `s`. -/
def paying (s : Storage RateLimiter) : State RateLimiter [.val .uint] :=
  { storage := s, H := [], heap := Heap.empty, env := (⟨5, rfl⟩, ()), selfBalance := ⟨5, rfl⟩,
    tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩ } }
/-- `requires` can hold: with a limit of 10 the withdrawal succeeds. -/
theorem req_satisfiable : ∃ s, holds (paying s) withdrawReq := by
  obtain ⟨s, hs⟩ := Storage.save_of_find
    (find_word (Storage.init RateLimiter) (p := limitAt) rfl) (.prim ⟨10, rfl⟩)
  have hE : readWord s periodEndAt = 0 := (root_frame (by decide) hs).trans (by decide +kernel)
  have hA : readWord s periodAmountAt = 0 := (root_frame (by decide) hs).trans (by decide +kernel)
  have hL : readWord s limitAt = 10 := read_save hs
  have stay : ¬ readWord s periodEndAt < (paying s).tx.timestamp.val := by
    rw [hE]; exact (by decide : ¬ (0 : Int) < 0)
  refine ⟨s, (req_iff _).2 ⟨fun h => absurd h stay, ?_, rfl⟩⟩
  rw [show used (paying s) = 0 from (if_neg stay).trans hA]; show _ < readWord s limitAt
  rw [hL]; exact (by decide : (0 : Int) + 5 < 10)
/-- **The limit condition is needed**: without it no `ensures` and no frame give a total
specification. In the initial storage the limit is 0, both other conditions hold, and the withdrawal
reverts. -/
theorem noLimit_not_total {Γ : Ctx} (ens frame : Fml RateLimiter ([] ++ (Olds ++ [.val .uint]))) :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) withdrawBody (.and fitsReq paysReq) ens frame :=
  TotalSpec.not_of_reverts (paying (Storage.init _))
    ⟨(fits_iff _).2 (by decide +kernel), (pays_iff _).2 rfl⟩
    ⟨.revert, (withdraw_ends (paying _)).reverts fun h =>
      absurd h.2.1 (by decide +kernel), .inl rfl⟩
/-- Uses every result, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @req_iff; have := @withdraw_total; have := obligation_proved; have := @payment_fails_iff
  have := @withdraw_balance; have := @two_withdrawals; have := req_satisfiable
  have := @noLimit_not_total; trivial
/-- info: 'Solidity.Examples.TotalSpecs.RateLimiter.pinned' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.TotalSpecs.RateLimiter
