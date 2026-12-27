import Solidity.Calculus.CallPatterns.Sound
import Solidity.Examples.SumInvariants.RefundEscrow

/-!
# One pot split between two recipients

A client of `Goals.externalCallPatterns`; `call_run` and `call_accounted` are its two value-call clauses.

* Without callbacks `split` books both payments and clears `pot`, or reverts (`split_exact`,
  `split_all_or_nothing`). The parts add up to the pot, odd or even (`parts_add`, `parts_odd`).
* `a == b`: `same_recipient`. The contract as a recipient: `self_recipient`.
* `splitLoose` ignores the results: `loose_outcomes`, and `loose_pays_pot_refuted`.
* With callbacks that preserve it, the booking of the first payment survives the second call. The
  goal's accounting clause gives this with one invariant per call (`both_booked`). A whole program's
  callback run has one invariant; if both payments are accepted it cannot serve both calls unless the
  second books nothing (`one_invariant`). `first_payment_survives` is for that run, with the weaker
  `keepsA`. `pot == 0` survives if callbacks keep it (`pot_zero_survives`); `keepsA` is not enough
  (`pot_zero_refuted`).
-/

namespace Solidity.Examples.CallPatternClients.SplitPayout
open Solidity.CallPatterns MappingSum
open Semantics (lookupBy)
/-! ## The contract -/
/-- `split` requires each payment; `splitLoose` ignores both results. -/
def SplitPayout : Contract := contract!{
  uint pot;
  function split(address a, address b) public {
    uint old = pot;
    pot = 0;
    uint half = old / 2;
    uint rest = old - half;
    (bool okA, ) = a.call{value: half}("");
    require(okA);
    (bool okB, ) = b.call{value: rest}("");
    require(okB);
  }
  function splitLoose(address a, address b) public {
    uint old = pot;
    pot = 0;
    uint half = old / 2;
    uint rest = old - half;
    (bool okA, ) = a.call{value: half}("");
    (bool okB, ) = b.call{value: rest}("");
  }
}

/-- `split(a, b);` -/ def split := sumCall[SplitPayout]{ split }
/-- `splitLoose(a, b);` -/ def splitLoose := sumCall[SplitPayout]{ splitLoose }

variable {Γ : Ctx}
abbrev St := State SplitPayout
abbrev Pg := Prog SplitPayout
abbrev Call := ValueCall SplitPayout
abbrev Inv := StateInv SplitPayout
/-- A `uint` declared. -/ abbrev word {Γ : Ctx} (σ : St Γ) (v : Word) : St (.val .uint :: Γ) :=
  σ.push (t := .val .uint) v
/-- `bool ok;` -/ abbrev noted {Γ : Ctx} (σ : St Γ) : St (.val .bool :: Γ) := σ.push (t := .val .bool) false
/-- The caller's `b` and `a`. -/ abbrev Params : Ctx := [.val .uint, .val .uint]
/-- `okA`, `rest`, `half`, `old`, `b`, `a`. -/
abbrev Frame : Ctx := .val .bool :: .val .uint :: .val .uint :: .val .uint :: Params
/-- `(okA, ) = a.call{value: half}("");`, as the goal's value call. -/
def firstCall : Call Frame :=
  ⟨.here, .local (.there (.there (.there (.there (.there .here))))), .local (.there (.there .here))⟩
/-- `(okB, ) = b.call{value: rest}("");`, as the goal's value call. -/
def secondCall : Call (.val .bool :: Frame) :=
  ⟨.here, .local (.there (.there (.there (.there (.there .here))))), .local (.there (.there .here))⟩
/-- `require` of the newest local, in the strict version only. -/
abbrev guarded {Γ Δ : Ctx} (strict : Bool) (P : Pg (.val .bool :: Γ) Δ) : Pg (.val .bool :: Γ) Δ :=
  if strict then .cons (.require (.simple (.local .here))) P else P
/-- From `bool okB;` to the end. -/ abbrev second (strict : Bool) : Pg Frame (.val .bool :: Frame) :=
  .cons (.declLocal .bool (.fresh "se" 7) none) <| .cons secondCall.stmt <| guarded strict .nil
/-- The body of both functions, up to the two `require`s. -/
abbrev code (strict : Bool) : Pg Params (.val .bool :: Frame) :=
  .cons (.declLocal .uint (.fresh "se" 3) (some (.read (.root "pot" rfl)))) <|
  .cons (.assign (.root "pot" rfl) (.val (.simple (.lit 0 rfl)))) <|
  .cons (.declLocal .uint (.fresh "se" 4)
    (some (.binop .div rfl rfl (.simple (.local .here)) (.simple (.lit 2 rfl))))) <|
  .cons (.declLocal .uint (.fresh "se" 5)
    (some (.binop .sub rfl rfl (.simple (.local (.there .here))) (.simple (.local .here))))) <|
  .cons (.declLocal .bool (.fresh "se" 6) none) <| .cons firstCall.stmt <| guarded strict (second strict)
/-- The call of either function on the caller's `a` and `b`. -/
abbrev callOf (f : Name) (strict : Bool) : Stmt SplitPayout Params Params :=
  .call f ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local (.there .here)))).snoc .uint
    (.fresh "se" 2) (.simple (.local .here))) (.rets .nil) (code strict)

/-- `split` as the callback proofs read it: its value calls are `firstCall` and `secondCall`. -/
theorem split_code : split = .cons (callOf "split" true) .nil := rfl
/-! ## The two parts -/
def half (p : Word) : Word :=
  ⟨p.1 / 2, decide_eq_true (by have := word_bounds p; unfold Semantics.uintBound at this; omega)⟩
def rest (p : Word) : Word :=
  ⟨p.1 - p.1 / 2, decide_eq_true (by have := word_bounds p; unfold Semantics.uintBound at this; omega)⟩
/-- **The two parts add up to the pot**, for every pot. -/
theorem parts_add (p : Word) : (half p).1 + (rest p).1 = p.1 := by simp only [half, rest]; omega
/-- An odd pot: the second recipient gets the odd wei, so twice the first part is not the pot. -/
theorem parts_odd {p : Word} (odd : p.1 % 2 = 1) :
    (rest p).1 = (half p).1 + 1 ∧ 2 * (half p).1 = p.1 - 1 := by simp only [half, rest]; omega
/-! ## One payment -/
/-- The contract's address. -/ abbrev me (σ : St Γ) : Word := σ.tx.selfAddress
/-- A call's recipient. -/ abbrev dst (call : Call Γ) (σ : St Γ) : Word := call.recipient.evalT σ
/-- A call's amount. -/ abbrev amt (call : Call Γ) (σ : St Γ) : Word := call.amount.evalT σ
/-- The call is funded and accepted. -/ abbrev accepts (call : Call Γ) (σ : St Γ) : Bool :=
  σ.canPay (dst call σ) (amt call σ)
/-- The call's payment, booked. -/ abbrev paidBy (call : Call Γ) (σ : St Γ) : St Γ :=
  σ.pay (dst call σ) (amt call σ).1
/-- The payment as the goal's clause writes it. -/ abbrev leaves (call : Call Γ) (σ : St Γ) :=
  TRun.transfer (.simple call.recipient) (.simple call.amount) σ
/-- `x`'s ledger entry. -/ def ledger (σ : St Γ) (x : Word) : Int := (lookupBy x σ.net).getD 0
/-- What a payment of `amount` to `to` takes from `x`'s entry: nothing if `to` is the contract. -/
def share (σ : St Γ) (to amount x : Word) : Int := if x = to ∧ to ≠ me σ then amount.1 else 0
/-- What it takes from the contract's balance. -/
def spent (σ : St Γ) (to amount : Word) : Int := if to = me σ then 0 else amount.1
theorem pay_ledger (σ : St Γ) (to amount x : Word) :
    ledger (σ.pay to amount.1) x = ledger σ x - share σ to amount x := by
  unfold ledger share State.pay; simp only [← Subtype.ext_iff]
  by_cases h : to = me σ <;> by_cases e : x = to <;> (try subst e) <;>
    simp_all [Semantics.lookupBy_setBy_self, Semantics.lookupBy_setBy_ne]
/-- The funds after a call that answered `ok`: its payment is booked, or nothing is. -/
def settle (σ : St Γ) (to amount : Word) (ok : Bool) : St Γ := { σ with
    net := if ok = true then (σ.pay to amount.1).net else σ.net
    selfBalance := if ok = true then (σ.pay to amount.1).selfBalance else σ.selfBalance }
theorem settle_ledger (σ : St Γ) (to amount : Word) (ok : Bool) (x : Word) :
    ledger (settle σ to amount ok) x = ledger σ x - if ok = true then share σ to amount x else 0 := by
  cases ok <;> first | exact (Int.sub_zero _).symm | exact pay_ledger σ to amount x
theorem settle_balance (σ : St Γ) (to amount : Word) : (settle σ to amount (σ.canPay to amount)).selfBalance.1 =
    σ.selfBalance.1 - if σ.canPay to amount = true then spent σ to amount else 0 := by
  cases h : σ.canPay to amount
  · exact (Int.sub_zero _).symm
  · refine (pay_balance (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1)).trans ?_
    unfold spent; split <;> simp
/-- The goal's clause for a call without callbacks. -/
theorem call_run (call : Call Γ) (σ : St Γ) : call.stmt.run σ = .ok
    ⟨(settle σ (dst call σ) (amt call σ) (accepts call σ)).setLocal call.success (accepts call σ),
      List.prefix_refl _⟩ := by
  refine (externalCallPatterns_sound.2.2.2.2.2.2.2.1 _ _ call σ).trans (congrArg Except.ok ?_)
  have both (ok : Bool) : (if ok = true
      then ⟨(paidBy call σ).setLocal call.success (true : Bool), List.prefix_refl _⟩
      else ⟨σ.setLocal call.success (false : Bool), List.prefix_refl _⟩ : Out SplitPayout σ.H Γ) =
      ⟨(settle σ (dst call σ) (amt call σ) ok).setLocal call.success ok, List.prefix_refl _⟩ := by
    cases ok <;> rfl
  exact both _
/-! ## The run without callbacks -/
/-- The two recipients. -/ abbrev a (σ : St Params) : Word := σ.env.2.1
@[inherit_doc a] abbrev b (σ : St Params) : Word := σ.env.1
def potCell (v : Word) : Storage SplitPayout := .cons (.prim v) .nil
def potOf : Storage SplitPayout → Word | .cons (.prim v) .nil => v
/-- The value of `pot`. -/ abbrev pot {Γ : Ctx} (σ : St Γ) : Word := potOf σ.storage
/-- The two parts. -/ abbrev fst (σ : St Params) : Word := half (pot σ)
@[inherit_doc fst] abbrev snd (σ : St Params) : Word := rest (pot σ)
theorem parts (σ : St Params) : (fst σ).1 + (snd σ).1 = (pot σ).1 := parts_add _
/-- After `pot = 0;`. -/ def cleared (σ : St Params) : St Params := σ.withStorage (potCell (uintOfNat 0))
/-- The first call's result, and the state after it. -/
def okA (σ : St Params) : Bool := (cleared σ).canPay (a σ) (fst σ)
@[inherit_doc okA] def firstPaid (σ : St Params) := settle (cleared σ) (a σ) (fst σ) (okA σ)
/-- The second call's result, and the state after it. -/
def okB (σ : St Params) : Bool := (firstPaid σ).canPay (b σ) (snd σ)
@[inherit_doc okB] def bothPaid (σ : St Params) := settle (firstPaid σ) (b σ) (snd σ) (okB σ)
/-- The frame before the first call. -/ def before (σ : St Params) : St Frame :=
  noted (word (word (word (cleared σ) (pot σ)) (fst σ)) (snd σ))
/-- The frame after the first call. -/ def midway (σ : St Params) : St Frame :=
  (firstPaid σ).withEnv (Δ := Frame) (okA σ, snd σ, fst σ, pot σ, σ.env)
/-- The frame after the second call. -/
def after (σ : St Params) : St (.val .bool :: Frame) := (bothPaid σ).withEnv (Δ := .val .bool :: Frame)
    (okB σ, okA σ, snd σ, fst σ, pot σ, σ.env)
theorem step {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx} {σ : St Γ₁} {s : Stmt SplitPayout Γ₁ Γ₂}
    {P : Pg Γ₂ Γ₃} {σ₁ : St Γ₂} {σ₂ : St Γ₄} {e : σ.H <+: σ₁.H}
    {r : TRes (Out SplitPayout σ₂.H Γ₃)} (h : s.run σ = .ok ⟨σ₁, e⟩) (e' : σ₁.H <+: σ₂.H)
    (k : Prog.run σ₁ P = r.map fun t => ⟨t.st, e'.trans t.ext⟩) :
    Prog.run σ (.cons s P) = r.map fun t => ⟨t.st, (e.trans e').trans t.ext⟩ := by
  rw [Prog.run_cons_ok h, k]; cases r <;> rfl
theorem read_run (σ : St Params) :
    Stmt.run σ (.declLocal .uint (.fresh "se" 3) (some (.read (.root "pot" rfl)))) =
      .ok ⟨word σ (pot σ), List.prefix_refl _⟩ := by
  obtain ⟨s, H, hp, e, n, sb, tx⟩ := σ; match s with | .cons (.prim v) .nil => rfl
theorem clear_run (σ : St Params) (v : Word) :
    Stmt.run (word σ v) (.assign (.root "pot" rfl) (.val (.simple (.lit 0 rfl)))) =
      .ok ⟨word (cleared σ) v, List.prefix_refl _⟩ := by
  obtain ⟨s, H, hp, e, n, sb, tx⟩ := σ; match s with | .cons (.prim w) .nil => rfl
theorem half_run {Γ : Ctx} (σ : St Γ) (v : Word) (x : Var) : Stmt.run (word σ v) (.declLocal .uint x
      (some (.binop .div rfl rfl (.simple (.local .here)) (.simple (.lit 2 rfl))))) =
      .ok ⟨word (word σ v) (half v), List.prefix_refl _⟩ := by
  show (TRes.ofOpt (PrimTy.ofInt? .uint (v.1.tdiv 2)) >>= _) = _
  rw [Int.tdiv_eq_ediv_of_nonneg (word_bounds v).1,
    show PrimTy.ofInt? .uint (v.1 / 2) = some (half v) from dif_pos (half v).2]; rfl
theorem rest_run {Γ : Ctx} (σ : St Γ) (v : Word) (x : Var) :
    Stmt.run (word (word σ v) (half v)) (.declLocal .uint x
      (some (.binop .sub rfl rfl (.simple (.local (.there .here))) (.simple (.local .here))))) =
      .ok ⟨word (word (word σ v) (half v)) (rest v), List.prefix_refl _⟩ := by
  show (TRes.ofOpt (PrimTy.ofInt? .uint (v.1 - v.1 / 2)) >>= _) = _
  rw [show PrimTy.ofInt? .uint (v.1 - v.1 / 2) = some (rest v) from dif_pos (rest v).2]; rfl
theorem guarded_run {Γ Δ : Ctx} (σ : St (.val .bool :: Γ)) (strict : Bool) (P : Pg (.val .bool :: Γ) Δ) :
    Prog.run σ (guarded strict P) = if (!strict || σ.env.1) = true then Prog.run σ P else .error .revert := by
  obtain ⟨s, H, hp, ⟨ok, e⟩, n, sb, tx⟩ := σ
  cases strict <;> cases ok <;> try rfl
  refine (Prog.run_cons_ok (o := ⟨_, List.prefix_refl _⟩) rfl).trans ?_
  show Except.map _ (Prog.run _ P) = Prog.run _ P; cases Prog.run _ P <;> rfl
theorem code_run (σ : St Params) (strict : Bool) :
    Prog.run σ (code strict) = if (!strict || okA σ && okB σ) = true then
      .ok ⟨after σ, List.prefix_refl _⟩ else .error .revert := by
  have r : σ.H <+: σ.H := List.prefix_refl _
  have h₂ : Prog.run (midway σ) (second strict) = if (!strict || okB σ) = true then
      .ok ⟨after σ, List.prefix_refl _⟩ else .error .revert := by
    refine Eq.trans (b := (Prog.run (after σ) (guarded strict .nil)).map fun o => ⟨o.st, r.trans o.ext⟩) ?_ ?_
    · refine step (σ₂ := after σ) (σ₁ := noted (midway σ)) rfl r <|
        step (σ₂ := after σ) (call_run secondCall (noted (midway σ))) r ?_
      show Prog.run (after σ) (guarded strict .nil) = _
      cases Prog.run (after σ) (guarded strict .nil) <;> rfl
    · rw [guarded_run]; show Except.map _ (if (!strict || okB σ) = true then _ else _) = _
      cases !strict || okB σ <;> rfl
  refine Eq.trans (b := (Prog.run (midway σ) (guarded strict (second strict))).map
    fun o => ⟨o.st, r.trans o.ext⟩) ?_ ?_
  · refine step (σ₂ := midway σ) (read_run σ) r <| step (σ₂ := midway σ) (clear_run σ _) r <|
      step (σ₂ := midway σ) (half_run (cleared σ) _ _) r <|
      step (σ₂ := midway σ) (rest_run (cleared σ) _ _) r <|
      step (σ₂ := midway σ) (σ₁ := before σ) rfl r <|
      step (σ₂ := midway σ) (call_run firstCall (before σ)) r ?_
    show Prog.run (midway σ) (guarded strict (second strict)) = _
    cases Prog.run (midway σ) (guarded strict (second strict)) <;> rfl
  · rw [guarded_run, h₂]
    show Except.map _ (if (!strict || okA σ) = true then _ else _) = _
    cases strict <;> cases okA σ <;> cases okB σ <;> rfl
/-- A call of either function from any frame `ρ`, with its result list empty or absent. -/
theorem call_code_run {Γ : Ctx} {f : Name} (σ : St Params) (ρ : TEnv SplitPayout σ.H Γ) (strict : Bool)
    {args : Args SplitPayout Γ Params} {ret : CallRet Γ [] Γ} (hr : ret = .rets .nil ∨ ret = .none)
    (h : args.evalT (σ.withEnv ρ) = .ok σ.env) :
    Prog.run (σ.withEnv ρ) (.cons (.call f args ret (code strict)) .nil) =
      if (!strict || okA σ && okB σ) = true then .ok ⟨(bothPaid σ).withEnv ρ, List.prefix_refl _⟩
      else .error .revert := by
  have call : (Stmt.call f args ret (code strict)).run (σ.withEnv ρ) = (Prog.run σ (code strict)).map
      fun o => ⟨o.st.withEnv (TEnv.wk o.ext _ ρ), o.ext⟩ := by
    rcases hr with rfl | rfl <;> show (Except.bind (args.evalT _) _ : TRes _) = _ <;> rw [h] <;>
      show (Except.bind (Prog.run σ (code strict)) _ : TRes _) = _ <;>
      cases Prog.run σ (code strict) <;> rfl
  show TRun.seq (Stmt.call f args ret (code strict)).runR TRun.nil _ = _
  unfold TRun.seq; rw [show (Stmt.call f args ret (code strict)).runR _ = _ from call, code_run]
  cases !strict || okA σ && okB σ
  · rfl
  · show Except.ok (⟨(after σ).withEnv (TEnv.wk _ _ ρ), _⟩ : Out SplitPayout σ.H Γ) = _
    rw [TEnv.wk_self]; rfl
/-! ## Results without callbacks -/
theorem bothPaid_eq {σ : St Params} (h : (okA σ && okB σ) = true) :
    bothPaid σ = ((cleared σ).pay (a σ) (fst σ).1).pay (b σ) (snd σ).1 := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h; unfold bothPaid firstPaid; rw [ha, hb]; rfl
/-- **`split`, exactly**: `pot` is 0 and both payments are booked, or the call reverts. -/
theorem split_exact (σ : St Params) : Prog.run σ split = if (okA σ && okB σ) = true then
      .ok ⟨((cleared σ).pay (a σ) (fst σ).1).pay (b σ) (snd σ).1, List.prefix_refl _⟩ else .error .revert := by
  refine (call_code_run σ σ.env true (.inl rfl) rfl).trans ?_
  by_cases h : (okA σ && okB σ) = true
  · have same : ∀ τ (_ : bothPaid σ = τ) (e : σ.H <+: τ.H), (Except.ok ⟨bothPaid σ, List.prefix_refl _⟩ :
        TRes (Out SplitPayout σ.H Params)) = .ok ⟨τ, e⟩ := by rintro _ rfl _; rfl
    rw [if_pos h]; exact (if_pos h).trans (same _ (bothPaid_eq h) _)
  · rw [if_neg h]; exact if_neg h
/-- `splitLoose` always returns. -/
theorem splitLoose_run (σ : St Params) : Prog.run σ splitLoose = .ok ⟨bothPaid σ, List.prefix_refl _⟩ :=
  call_code_run σ σ.env false (.inl rfl) rfl
/-- The arguments `x, y`. -/ abbrev constants (p : Word × Word) : Args SplitPayout [] Params :=
  (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit p.1.1 p.1.2))).snoc .uint (.fresh "se" 2) (.simple (.lit p.2.1 p.2.2))
/-- The contract with `split(x, y);` as its transactions. -/
def system : Lifetime.System SplitPayout Unit (Word × Word) where
  deploy _ := .nil
  call p := .cons (.call "split" (constants p) .none (code true)) .nil
example : system.call (⟨1, rfl⟩, ⟨2, rfl⟩) = sol[SplitPayout]{ split(1, 2); } := rfl
/-- **Both payments and `pot = 0`, or nothing changes**: an accepted zero-value transaction `split(x, y);`
commits exactly that, or is rolled back to the world before it, at the transaction's time. -/
theorem split_all_or_nothing {s t : Lifetime.World SplitPayout} {tx : TTx} {x y : Word}
    (ok : s.accepts tx) (zero : tx.msgValue.1 = 0) :
    let σ : St Params := { s.observe with tx }.withEnv (Δ := Params) (y, x, ())
    Lifetime.Step system s (.call (x, y) tx) t ↔ t = if (okA σ && okB σ) = true then
      .ofState (((cleared σ).pay x (fst σ).1).pay y (snd σ).1) else s.atTime tx.timestamp := by
  intro σ
  have run : system.run s (x, y) tx = if (okA σ && okB σ) = true then
      .ok (.ofState (bothPaid σ)) else .error .revert := by
    unfold Lifetime.System.run; rw [Lifetime.World.enter_zero s tx zero, zero]
    refine (congrArg (Except.bind · fun o => .ok (Lifetime.World.ofState o.st)) (call_code_run (Γ := [])
      (f := "split") (args := constants (x, y)) σ () true (.inr rfl) rfl)).trans ?_
    show Except.bind (if (okA σ && okB σ) = true then _ else _) _ = _; cases okA σ && okB σ <;> rfl
  by_cases h : (okA σ && okB σ) = true
  · rw [if_pos h] at run ⊢; rw [bothPaid_eq h] at run
    refine ⟨fun step => ?_, fun e => e ▸ .commit ok trivial run⟩
    cases step with | commit _ _ r => exact Except.ok.inj (r.symm.trans run) | rollback _ _ r => cases r.symm.trans run
  · rw [if_neg h] at run ⊢
    refine ⟨fun step => ?_, fun e => e ▸ .rollback ok trivial run (.inl rfl)⟩
    cases step with | commit _ _ r => cases r.symm.trans run | rollback => rfl
/-- `pot`, every ledger entry and the balance after both calls, whatever they answered. -/
theorem bothPaid_funds (σ : St Params) : (pot (bothPaid σ)).1 = 0 ∧
    (∀ x, ledger (bothPaid σ) x = ledger σ x - (if okA σ = true then share σ (a σ) (fst σ) x else 0)
      - (if okB σ = true then share σ (b σ) (snd σ) x else 0)) ∧
    (bothPaid σ).selfBalance.1 = σ.selfBalance.1 - (if okA σ = true then spent σ (a σ) (fst σ) else 0)
      - (if okB σ = true then spent σ (b σ) (snd σ) else 0) := by
  refine ⟨uintOfNat_val (by decide), fun x => ?_, ?_⟩
  · refine (settle_ledger (firstPaid σ) _ _ _ x).trans ?_
    rw [show ledger (firstPaid σ) x = _ from settle_ledger (cleared σ) _ _ _ x]; rfl
  · refine (settle_balance (firstPaid σ) _ _).trans ?_
    rw [show (firstPaid σ).selfBalance.1 = _ from settle_balance (cleared σ) _ _]; rfl
/-- The same for a `split` that returns: both parts are booked. -/
theorem split_funds {σ : St Params} {o} (run : Prog.run σ split = .ok o) : (pot o.st).1 = 0 ∧
    (∀ x, ledger o.st x = ledger σ x - share σ (a σ) (fst σ) x - share σ (b σ) (snd σ) x) ∧
    o.st.selfBalance.1 = σ.selfBalance.1 - spent σ (a σ) (fst σ) - spent σ (b σ) (snd σ) := by
  rw [split_exact] at run; split at run <;> cases run; rename_i ok
  have h := bothPaid_funds σ; rw [bothPaid_eq ok] at h
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 ok; rw [ha, hb] at h; exact h
/-- With neither recipient the contract, exactly the old pot leaves, odd or even. -/
theorem split_pays_pot {σ : St Params} {o} (run : Prog.run σ split = .ok o)
    (ha : a σ ≠ me σ) (hb : b σ ≠ me σ) : o.st.selfBalance.1 = σ.selfBalance.1 - (pot σ).1 := by
  have h := (split_funds run).2.2; have := parts σ
  unfold spent at h; rw [if_neg ha, if_neg hb] at h; omega
/-! ## Equal recipients, and the contract as a recipient -/
/-- **`a == b`**: the one recipient, if not the contract, is booked the whole pot when `split` returns. -/
theorem same_recipient {σ : St Params} {o} (run : Prog.run σ split = .ok o)
    (same : a σ = b σ) (ha : a σ ≠ me σ) : ledger o.st (a σ) = ledger σ (a σ) - (pot σ).1 := by
  have h := (split_funds run).2.1 (a σ); have := parts σ
  unfold share at h; rw [if_pos ⟨rfl, ha⟩, if_pos ⟨same, same ▸ ha⟩] at h; omega
/-- **The contract as a recipient**: `pot` is 0, a part sent to the contract never leaves it and is
booked nowhere; only the other part is paid. In the model a funded call succeeds if `tx.ext` accepts
it; on chain this contract, which has no `receive`, would refuse its own payment. -/
theorem self_recipient {σ : St Params} {o} (run : Prog.run σ split = .ok o) :
    (pot o.st).1 = 0 ∧ (a σ = me σ → b σ ≠ me σ → o.st.selfBalance.1 = σ.selfBalance.1 - (snd σ).1 ∧
      ∀ x, ledger o.st x = ledger σ x - share σ (b σ) (snd σ) x) ∧
    (a σ ≠ me σ → b σ = me σ → o.st.selfBalance.1 = σ.selfBalance.1 - (fst σ).1 ∧
      ∀ x, ledger o.st x = ledger σ x - share σ (a σ) (fst σ) x) ∧
    (a σ = me σ → b σ = me σ → o.st.selfBalance.1 = σ.selfBalance.1 ∧ ∀ x, ledger o.st x = ledger σ x) := by
  obtain ⟨h0, hl, h⟩ := split_funds run
  refine ⟨h0, fun ha hb => ⟨?_, fun x => ?_⟩, fun ha hb => ⟨?_, fun x => ?_⟩, fun ha hb => ⟨?_, fun x => ?_⟩⟩ <;>
    first | (rw [h]; simp [spent, ha, hb]; done) | (rw [hl]; simp [share, ha, hb]; done)
/-! ## Ignoring the results -/
/-- **`splitLoose`, the four outcomes**, with neither recipient the contract: `pot` is 0 in each,
and what leaves is the pot, `a`'s part, `b`'s part or nothing. -/
theorem loose_outcomes {σ : St Params} {o} (run : Prog.run σ splitLoose = .ok o)
    (ha : a σ ≠ me σ) (hb : b σ ≠ me σ) :
    (pot o.st).1 = 0 ∧ match okA σ, okB σ with
    | true, true => o.st.selfBalance.1 = σ.selfBalance.1 - (pot σ).1 ∧ ∀ x, ledger o.st x =
        ledger σ x - share σ (a σ) (fst σ) x - share σ (b σ) (snd σ) x
    | true, false => o.st.selfBalance.1 = σ.selfBalance.1 - (fst σ).1 ∧
        ∀ x, ledger o.st x = ledger σ x - share σ (a σ) (fst σ) x
    | false, true => o.st.selfBalance.1 = σ.selfBalance.1 - (snd σ).1 ∧
        ∀ x, ledger o.st x = ledger σ x - share σ (b σ) (snd σ) x
    | false, false => o.st.selfBalance.1 = σ.selfBalance.1 ∧ ∀ x, ledger o.st x = ledger σ x := by
  rw [splitLoose_run] at run; cases run
  obtain ⟨h0, hl, h⟩ := bothPaid_funds σ; have hp := parts σ
  refine ⟨h0, ?_⟩; unfold spent at h; rw [if_neg ha, if_neg hb] at h
  cases ha : okA σ <;> cases hb : okB σ <;>
    simp only [ha, hb, Bool.false_eq_true, if_false, if_true, Int.sub_zero] at h hl ⊢ <;>
    exact ⟨by omega, hl⟩
/-- A pot of 7 and funds of 10 at address 9, `a = 1`, `b = 2`, with the recipients' answers. -/
def demo (ext : List (Semantics.ExtKey × Semantics.ExtResult)) : St Params :=
  { storage := potCell ⟨7, rfl⟩, H := [], heap := Heap.empty, env := (⟨2, rfl⟩, ⟨1, rfl⟩, ()),
    selfBalance := ⟨10, rfl⟩, tx := { selfAddress := ⟨9, rfl⟩, ext } }
/-- Address `n` refuses `m` wei. -/
def refuses (n m : Word) : Semantics.ExtKey × Semantics.ExtResult := (sendKey n m, .other [])
/-- Each of the four outcomes occurs, with the balance left. -/
example : let (noA, noB) := (refuses ⟨1, rfl⟩ ⟨3, rfl⟩, refuses ⟨2, rfl⟩ ⟨4, rfl⟩)
    [[], [noB], [noA], [noA, noB]].map (fun e =>
      (okA (demo e), okB (demo e), (bothPaid (demo e)).selfBalance.1, (pot (bothPaid (demo e))).1)) =
    [(true, true, 3, 0), (true, false, 7, 0), (false, true, 6, 0), (false, false, 10, 0)] := by decide +kernel
/-- **Refuted**: that `splitLoose` pays out the whole pot. -/
theorem loose_pays_pot_refuted : ¬ ∀ (σ : St Params) (o), a σ ≠ me σ → b σ ≠ me σ →
    Prog.run σ splitLoose = .ok o → o.st.selfBalance.1 = σ.selfBalance.1 - (pot σ).1 := fun claim =>
  absurd (claim (demo [refuses ⟨1, rfl⟩ ⟨3, rfl⟩]) _ (by decide) (by decide) (splitLoose_run _)) (by decide +kernel)
/-! ## With callbacks: the program -/
variable {Δ : Ctx} {J : Inv} {σ : St Γ} {call : Call Γ} {P : Pg Γ Δ} {Q : St Δ → Prop}
theorem transfer_paid {paid} (h : leaves call σ = .ok paid) :
    accepts call σ = true ∧ paid = ⟨paidBy call σ, List.prefix_refl _⟩ := by
  unfold leaves at h; rw [PaymentWitness.transfer_run] at h
  split at h <;> cases h; exact ⟨by assumption, rfl⟩
theorem afterC_step {Ξ : Ctx} {s : Stmt SplitPayout Γ Ξ} {P : Pg Ξ Δ} {o : Out SplitPayout σ.H Ξ}
    (h : s.run σ = .ok o) (hf : s.forksIn J.pay = false) (k : AfterC J o.st P Q) :
    AfterC J σ (.cons s P) Q :=
  .det hf fun _ ho => by cases ho.symm.trans ((congrFun (Stmt.runR_eq s) σ).symm.trans h); exact k
theorem afterC_call (exit : accepts call σ = true → J.at (paidBy call σ))
    (resume : ∀ st nt sb, J.at (σ.havoc st nt sb) →
      AfterC J ((σ.havoc st nt sb).setLocal call.success (true : Bool)) P Q)
    (refused : AfterC J (σ.setLocal call.success (false : Bool)) P Q) :
    AfterC J σ (.cons call.stmt P) Q := by
  refine .cons fun o he => ?_
  have := call.callbackDiamond J σ (fun t => AfterC J t P Q)
    (fun paid h => by obtain ⟨hc, rfl⟩ := transfer_paid h; exact exit hc)
    (fun paid st nt sb h hj => by obtain ⟨_, rfl⟩ := transfer_paid h; exact resume st nt sb hj) refused o he
  cases o <;> first | exact this | trivial
/-- A `require` of a local that is `false` halts. -/
theorem afterC_refused {σ : St (.val .bool :: Γ)} {P : Pg _ Δ} (h : σ.env.1 = false) :
    AfterC J σ (.cons (.require (.simple (.local .here))) P) Q :=
  .det rfl (requireTrue fun e => by cases h.symm.trans (Except.ok.inj e))
theorem reaches_call (st nt sb) (hc : accepts call σ = true)
    (exit : J.at (paidBy call σ)) (resume : J.at (σ.havoc st nt sb))
    (k : Reaches J ((σ.havoc st nt sb).setLocal call.success (true : Bool)) P Q) :
    Reaches J σ (.cons call.stmt P) Q :=
  .cons (.sendResume (Bool.or_true _) ((PaymentWitness.transfer_run σ _ _).trans (if_pos hc)) exit resume) k
/-- **What `split` keeps when each payment may call back**: an invariant that holds after the first
payment and that the second payment keeps. -/
theorem split_callback (J : Inv) (σ : St Params)
    (exit₁ : okA σ = true → J.at ((cleared σ).pay (a σ) (fst σ).1))
    (exit₂ : ∀ t, J.holds t → J.holds (t.pay (b σ) (snd σ).1)) : AfterC J σ split J.at := by
  rw [split_code]; apply AfterC.callVoid; intro e he; cases he
  refine afterC_step (read_run σ) rfl <| afterC_step (clear_run σ _) rfl <|
    afterC_step (half_run (cleared σ) _ _) rfl <| afterC_step (rest_run (cleared σ) _ _) rfl <|
    afterC_step rfl rfl <| afterC_call exit₁ (fun st nt sb hj => ?_) (afterC_refused rfl)
  refine .det rfl (require (afterC_step rfl rfl <| afterC_call (fun _ => exit₂ _ hj)
    (fun st nt sb hj => ?_) (afterC_refused rfl)))
  exact .det rfl (require (.nil fun e => .nil hj))
/-- `pot == 0` survives both calls if the callbacks keep it. -/
theorem pot_zero_survives (σ : St Params) (pay : Bool) :
    AfterC ⟨fun t => (pot t).1 = 0, pay⟩ σ split (fun t => (pot t).1 = 0) :=
  split_callback ⟨fun t => (pot t).1 = 0, pay⟩ σ (fun _ => uintOfNat_val (by decide)) fun _ h => h
/-- Callbacks may change storage, ledger and balance, but keep `R` between `a`'s entry and its entry once paid. -/
def keepsA (σ : St Params) (R : Int → Int → Prop) (pay : Bool) : Inv :=
  ⟨fun t => t.tx = σ.tx ∧ R (ledger t (a σ)) (ledger σ (a σ) - (fst σ).1), pay⟩
/-- **What survives the second call**: if `a` is not the contract and no callback takes back what is
booked to `a`, then `split`, when it returns, has booked `a` at least its half; exactly that half if callbacks keep `a`'s entry
and `b` is another address. That callbacks do so is assumed; that the two payments do is proved. -/
theorem first_payment_survives (σ : St Params) (pay : Bool) (ha : a σ ≠ me σ) :
    AfterC (keepsA σ (· ≤ ·) pay) σ split (fun t => ledger t (a σ) ≤ ledger σ (a σ) - (fst σ).1) ∧
    (b σ ≠ a σ → AfterC (keepsA σ (· = ·) pay) σ split
      (fun t => ledger t (a σ) = ledger σ (a σ) - (fst σ).1)) := by
  have paid : ledger ((cleared σ).pay (a σ) (fst σ).1) (a σ) = ledger σ (a σ) - (fst σ).1 :=
    (pay_ledger (cleared σ) _ _ _).trans (congrArg (_ - ·) (if_pos ⟨rfl, ha⟩))
  constructor
  · refine (split_callback (keepsA σ (· ≤ ·) pay) σ (fun _ => ⟨rfl, Int.le_of_eq paid⟩)
      fun t h => ⟨h.1, ?_⟩).mono fun _ h => h.2
    show ledger (t.pay _ _) _ ≤ _; have := h.2; have := (word_bounds (snd σ)).1
    rw [pay_ledger]; unfold share; split <;> omega
  · refine fun hb => (split_callback (keepsA σ (· = ·) pay) σ (fun _ => ⟨rfl, paid⟩)
      fun t h => ⟨h.1, ?_⟩).mono fun _ h => h.2
    show ledger (t.pay _ _) _ = _
    rw [pay_ledger]; unfold share; rw [if_neg fun h => hb h.1.symm]; exact (Int.sub_zero _).trans h.2
/-- **What does not**: under `keepsA` alone, a run with callbacks can end with `pot == 5`. -/
theorem pot_zero_refuted : ¬ AfterC (keepsA (demo []) (· = ·) true) (demo []) split (fun t => (pot t).1 = 0) := by
  refine Reaches.refutes (Q := fun t => (pot t).1 = 5) ?_ fun t h => by rw [h]; decide
  rw [split_code]; refine Reaches.inline rfl ?_
  refine .det rfl (read_run (demo [])) <| .det rfl (clear_run (demo []) _) <|
    .det rfl (half_run (cleared (demo [])) _ _) <| .det rfl (rest_run (cleared (demo [])) _ _) <|
    .det rfl rfl <| reaches_call (potCell ⟨5, rfl⟩) [(⟨1, rfl⟩, -3)] ⟨7, rfl⟩
      (by decide +kernel) ⟨rfl, by decide +kernel⟩ ⟨rfl, by decide +kernel⟩ ?_
  refine .det rfl rfl <| .det rfl rfl <| reaches_call (potCell ⟨5, rfl⟩) [(⟨1, rfl⟩, -3)] ⟨3, rfl⟩
      (by decide +kernel) ⟨rfl, by decide +kernel⟩ ⟨rfl, by decide +kernel⟩ ?_
  exact .det rfl rfl <| .nil fun v hv => .nil (by unfold pot; rw [hv]; rfl)
/-! ## With callbacks: the accounting clause of the goal, call by call -/
/-- The state after a call that answered `ok` and left the storage `st`. -/
def booked (call : Call Γ) (σ : St Γ) (ok : Bool) (st : Storage SplitPayout) : St Γ :=
  ((settle σ (dst call σ) (amt call σ) ok).withStorage st).setLocal call.success ok
/-- The goal's accounting clause for one call. -/
theorem call_accounted (call : Call Γ) (J : Inv) (σ : St Γ)
    (exit : ∀ paid, leaves call σ = .ok paid → J.at paid.st) :
    ProtocolProof (call.accountingPremises J σ) (∀ o, ExecS J σ call.stmt (.ok o) →
      ∃ ok st, o.st = booked call σ ok st) := fun holds o he => by
  rcases externalCallPatterns_sound.2.2.2.2.2.2.2.2.1 _ _ call J σ exit holds _ he with h | ⟨paid, st, hp, h⟩
  · exact ⟨false, σ.storage, h⟩
  · obtain ⟨_, rfl⟩ := transfer_paid hp; exact ⟨true, st, h⟩
/-- The clause's exit and accounting premises can be met, for any call from any state. -/
theorem premises_met (call : Call Γ) (σ : St Γ) : ∃ J : Inv,
    (∀ paid, leaves call σ = .ok paid → J.at paid.st) ∧ ∀ p ∈ call.accountingPremises J σ, p.claim := by
  let paid := paidBy call σ
  refine ⟨⟨fun t => t.net = paid.net ∧ t.selfBalance = paid.selfBalance, true⟩, fun _ h => ?_, fun p hp => ?_⟩
  · obtain ⟨_, rfl⟩ := transfer_paid h; exact ⟨rfl, rfl⟩
  · cases List.mem_singleton.1 hp; intro _ st nt sb h hj; obtain ⟨_, rfl⟩ := transfer_paid h; exact hj
/-- **The first booking survives the second call** when each call has its own invariant and its own
`balanceAccounting` premise: from `split`'s frame before the first call, every entry is what the two
answers `x` and `y` say (`split` goes on only if they are `true`). -/
theorem both_booked {J₁ J₂ : Inv} {σ : St Params} {o₁ : Out SplitPayout (before σ).H Frame}
    (exit₁ : ∀ paid, leaves firstCall (before σ) = .ok paid → J₁.at paid.st)
    (run₁ : ExecS J₁ (before σ) firstCall.stmt (.ok o₁))
    (exit₂ : ∀ paid, leaves secondCall (noted o₁.st) = .ok paid → J₂.at paid.st) :
    ProtocolProof (firstCall.accountingPremises J₁ (before σ) ++ secondCall.accountingPremises J₂ (noted o₁.st))
      (∀ o₂, ExecS J₂ (noted o₁.st) secondCall.stmt (.ok o₂) →
        ∃ x y : Bool, o₂.st.env.1 = y ∧ o₂.st.env.2.1 = x ∧ ∀ z, ledger o₂.st z = ledger σ z
          - (if x = true then share σ (a σ) (fst σ) z else 0)
          - (if y = true then share σ (b σ) (snd σ) z else 0)) := by
  intro holds o₂ run₂
  obtain ⟨x, st, h₁⟩ := call_accounted firstCall J₁ (before σ) exit₁
    (fun p hp => holds p (List.mem_append_left _ hp)) o₁ run₁
  obtain ⟨y, st', h₂⟩ := call_accounted secondCall J₂ _ exit₂
    (fun p hp => holds p (List.mem_append_right _ hp)) o₂ run₂
  obtain ⟨t₁, e₁⟩ := o₁; obtain ⟨t₂, e₂⟩ := o₂; cases h₁; cases h₂
  refine ⟨x, y, rfl, rfl, fun z => (settle_ledger _ _ _ y z).trans (congrArg (· - _) (settle_ledger (before σ) _ _ x z))⟩
/-- **One invariant cannot serve both calls**: `ExecP`, the program's callback run, has one `J`. If
`J` meets the first call's accounting premise, both payments are accepted, and `J` holds when the
second one leaves, then the second payment books nothing. -/
theorem one_invariant {J : Inv} {σ : St Frame} {paid₁}
    (acc₁ : ∀ p ∈ firstCall.accountingPremises J σ, p.claim)
    (h₁ : leaves firstCall σ = .ok paid₁) (st : Storage SplitPayout) {paid₂}
    (h₂ : leaves secondCall (noted (booked firstCall σ true st)) = .ok paid₂)
    (exit₂ : J.at paid₂.st) : σ.env.2.2.2.2.1 = me σ ∨ σ.env.2.1.1 = 0 := by
  obtain ⟨_, rfl⟩ := transfer_paid h₁; obtain ⟨_, rfl⟩ := transfer_paid h₂
  have same := (acc₁ _ (List.Mem.head _) _ _ _ _ h₁ exit₂).1
  let τ := noted (booked firstCall σ true st); let y := σ.env.2.2.2.2.1
  refine Classical.or_iff_not_imp_left.2 fun hb => ?_
  have hl := pay_ledger τ y σ.env.2.1 y
  unfold share at hl; rw [if_pos ⟨rfl, hb⟩] at hl
  have : _ = ledger τ y := hl.symm.trans (congrArg (fun n => (lookupBy y n).getD 0) same); omega
/-! ## Axioms -/
open Lean Elab Command in
run_elab do for name in [``split_exact, ``split_all_or_nothing, ``parts_add, ``parts_odd, ``same_recipient,
      ``self_recipient, ``loose_outcomes, ``loose_pays_pot_refuted, ``split_pays_pot, ``first_payment_survives,
      ``pot_zero_survives, ``pot_zero_refuted, ``premises_met, ``both_booked, ``one_invariant] do
    unless (← collectAxioms name).all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axioms in {name}"

end Solidity.Examples.CallPatternClients.SplitPayout
