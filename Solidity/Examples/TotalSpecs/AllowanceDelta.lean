import Solidity.Examples.TotalSpecs.Benchmarks
import Solidity.Examples.Benchmark.TokenExtensions.AllowanceDelta

/-!
# Total specifications of `increaseAllowance` and `decreaseAllowance`

For the port `Examples/Benchmark/TokenExtensions/AllowanceDelta.lean`: where
`requires` holds the call returns with `ensures` and the frame, otherwise it
reverts (`approve_total`, `increase_total`, `decrease_total`).  The bodies
assign and call, so `TotalSpec.ofValid'` (`Prog.revOnly`) does not apply: each
specification is put together by `total_of_parts` from smaller obligations.
The other two do not use `approve_total`: with `_approve` unfolded, one
`sol_decide` gives each its values and frames.

Used by callers: the port's two obligations (`increaseAllowance_box`,
`decreaseAllowance_box`), an increase undone by a decrease
(`increase_decrease`); and the control `not_total_without_bound`.
-/

namespace Solidity.Examples.TotalSpecs.AllowanceDelta

open scoped Scoped
open Solidity.Examples.Benchmark.TokenExtensions.AllowanceDelta
local instance : InContract := ⟨AllowanceDelta⟩

section Parts

variable {C : Contract} {Γ rs Γ' ps Γf Γ₁ Γ₂ : Ctx} {m : Modality}

/-! ## Runs that halt only by a revert, calls included -/

/-- Every run of `P` returns or reverts without data. -/
def RevRuns (P : Prog C Γ Γ₁) : Prop := ∀ σ, (Prog.run σ P).RevertOnly

theorem RevRuns.nil : RevRuns (.nil : Prog C Γ Γ) := fun _ => TRes.RevertOnly.ok _

theorem RevRuns.cons {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (hs : ∀ σ, (s.run σ).RevertOnly)
    (hP : RevRuns P) : RevRuns (.cons s P) := by
  intro σ
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have hs : (s.runR σ).RevertOnly := hs σ
  unfold TRun.seq
  revert hs
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e' => intro hs e he; cases he; exact hs _ rfl

theorem run_assign {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    ((Stmt.assign l r).run σ).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

theorem run_declLocal {p : PrimTy} {x : Var} (e : Option (Val C Γ p)) (σ : State C Γ) :
    ((Stmt.declLocal p x e).run σ).RevertOnly := by
  cases e with
  | none => exact TRes.RevertOnly.ok _
  | some e => exact (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _

theorem run_call {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (h : RevRuns body) (σ : State C Γ) :
    ((Stmt.call f args ret body).run σ).RevertOnly :=
  (Args.evalT_revertOnly σ args).bind fun _ => (h _).bind fun _ => TRes.RevertOnly.ok _

/-- `RevRuns` of a body, statement by statement. -/
macro "rev_runs" : tactic => `(tactic| repeat' first
  | exact RevRuns.nil
  | refine RevRuns.cons (Stmt.run_revertOnly _ rfl) ?_
  | refine RevRuns.cons (run_assign _ _) ?_
  | refine RevRuns.cons (run_declLocal _) ?_
  | refine RevRuns.cons (run_call ?_) ?_)

/-! ## A total specification from smaller obligations -/

variable {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req req' a b : Fml C ps}
  {ens ens' frame : Fml C (rs ++ (Olds ++ ps))}

/-- Two postconditions of one body, together. -/
theorem contract_and (h : FunContract ret body req ens m) (h' : FunContract ret body req ens' m) :
    FunContract ret body req (.and ens ens') m := by
  intro σ hq
  have h := h σ hq
  have h' := h' σ hq
  revert h h'
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h h' => ⟨⟨h.1, h'.1⟩, h.2⟩
  | error e => exact fun h _ => h

/-- A weaker postcondition. -/
theorem contract_mono (h : FunContract ret body req ens m)
    (hi : ∀ τ, holds τ ens → holds τ ens') : FunContract ret body req ens' m := by
  intro σ hq
  have h := h σ hq
  revert h
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h => ⟨hi _ h.1, h.2⟩
  | error e => exact id

/-- A stronger precondition (`req'` gives `req`). -/
theorem contract_weaken (h : FunContract ret body req ens m)
    (hi : ∀ σ, holds σ req' → holds σ req) : FunContract ret body req' ens m :=
  fun σ hq => h σ (hi σ hq)

/-- Where a conjunction fails, one of its sides does. -/
theorem contract_notAnd (ha : FunContract ret body (.not a) ens m)
    (hb : FunContract ret body (.not b) ens m) : FunContract ret body (.not (.and a b)) ens m := by
  intro σ hq
  by_cases h : holds σ a
  · exact hb σ fun h' => hq ⟨h, h'⟩
  · exact ha σ h

/-- **A total specification from its parts**: where `requires` holds the body
returns; wherever it returns, `ensures` and the frame hold; where `requires`
fails it does not return; and it halts only by a revert. -/
theorem total_of_parts (hb : RevRuns body) (returns : FunContract ret body req .tt .diamond)
    (box : FunContract ret body .tt (.and ens frame) .box)
    (reverts : FunContract ret body (.not req) .ff .box) : TotalSpec ret body req ens frame := by
  constructor
  · intro σ hq
    have h := returns σ hq
    have h' := box σ trivial
    revert h h'
    cases Prog.run (ret.enterT σ).st body with
    | ok o => exact fun _ h' => h'
    | error e => exact fun h _ => h
  · intro σ hq
    have h := reverts σ hq
    have hr := hb (ret.enterT σ).st
    revert h hr
    cases Prog.run (ret.enterT σ).st body with
    | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
    | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- **A specification at another call**: it does not depend on where the caller
keeps the results, nor on the names the elaborator gave the body's locals. -/
theorem total_at_call {Γ₃ Γ₄ : Ctx} {ret' : CallRet Γ₃ rs Γ₄} {body' : Prog C (rs ++ ps) Γf}
    (h : TotalSpec ret body req ens frame)
    (he : ∀ σ : State C ps, ret'.enterT σ = ret.enterT σ := by intro; rfl)
    (hb : ∀ σ, Prog.run σ body' = Prog.run σ body := by intro; rfl)
    (hx : body'.ext = body.ext := by rfl) : TotalSpec ret' body' req ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · unfold FunContract at *; rw [he, hb, hx]; exact h.normal σ hq
  · rw [he, hb]; exact h.revert σ hq

/-- A caller that reads no other slot may drop the frame. -/
theorem total_noFrame (h : TotalSpec ret body req ens frame) : TotalSpec ret body req ens .tt :=
  ⟨contract_mono h.normal fun _ h => ⟨h.1, trivial⟩, h.revert⟩

/-- **The frame's split**: what holds where the owner differs and where the
spender differs holds where one of them does. -/
theorem frame_split {x y : Var} {p q : PrimTy} {P Q φ : Fml C (.val q :: .val p :: Γ)}
    {σ : State C Γ} (hP : holds σ (.all x p (.all y q (.imp P φ))))
    (hQ : holds σ (.all x p (.all y q (.imp Q φ)))) :
    holds σ (.all x p (.all y q (.imp (.not (.and (.not P) (.not Q))) φ))) := by
  intro v w h
  by_cases hp : holds ((σ.push (t := .val p) v).push (t := .val q) w) P
  · exact hP v w hp
  · by_cases hq : holds ((σ.push (t := .val p) v).push (t := .val q) w) Q
    · exact hQ v w hq
    · exact absurd ⟨hp, hq⟩ h

/-! ## Arithmetic of the clauses -/

/-- The test `b` returns `true`. -/
abbrev IsTrue (σ : State C Γ) (b : Tm C Γ (.val .bool)) : Prop :=
  holds σ (.eq b (.app0 (.lit (p := .bool) true)))

variable {σ : State C Γ} {x a₁ d : Tm C Γ (.val .uint)} {M z : PrimTy.uint.Denote}

/-- **The unchecked subtraction is exact** where `a >= d`: `a -% d` is `a - d`. -/
theorem sub_exact (h : IsTrue σ (.app2 (.binop .ge rfl) a₁ d)) :
    Tm.denote σ (.app2 (.binop .subW rfl) a₁ d) = Tm.denote σ (.app2 (.binop .sub rfl) a₁ d) := by
  revert h; sol_close_eval
  cases Tm.denote σ a₁ <;> cases Tm.denote σ d <;> simp
  rename_i u v
  have := Decide.uint_lt u; have := PrimTy.uint_nonneg v
  intro h
  have h := of_decide_eq_true h
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- `a <= MAX - d`, which cannot overflow, gives `a + d <= MAX`. -/
theorem add_le (hM : M.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h : IsTrue σ (.app2 (.binop .le rfl) a₁ (.app2 (.binop .sub rfl) (.app0 (.lit M)) d))) :
    IsTrue σ (.app2 (.binop .le rfl) (.app2 (.binop .add rfl) a₁ d) (.app0 (.lit M))) := by
  revert h; unfold IsTrue; sol_close_eval
  cases Tm.denote σ a₁ <;> cases Tm.denote σ d <;> simp
  rename_i u v
  have := PrimTy.uint_nonneg u; have := PrimTy.uint_nonneg v; have := Decide.uint_lt v
  rw [if_pos (by omega)]
  simp only [Option.bind_some, Option.some.injEq]
  rw [CloseS.uintOf_val (show 0 ≤ _ ∧ _ < (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int) by omega)]
  intro h
  have h := of_decide_eq_true h
  rw [if_pos (by omega)]
  simp only [Option.bind_some, Option.some.injEq]
  rw [CloseS.uintOf_val (show 0 ≤ _ ∧ _ < (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int) by omega)]
  exact decide_eq_true (by omega)

/-- A checked sum `x == a + d` that returned gives `a <= MAX - d`. -/
theorem le_of_add (hM : M.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (hx : IsTrue σ (.app2 (.binop .ge rfl) x (.app0 (.lit z))))
    (h : holds σ (.eq x (.app2 (.binop .add rfl) a₁ d))) :
    IsTrue σ (.app2 (.binop .le rfl) a₁ (.app2 (.binop .sub rfl) (.app0 (.lit M)) d)) := by
  revert hx h; unfold IsTrue; sol_close_eval
  cases Tm.denote σ a₁ <;> cases Tm.denote σ d <;> cases Tm.denote σ x <;> simp
  rename_i u v w
  have := PrimTy.uint_nonneg u; have := PrimTy.uint_nonneg v; have := Decide.uint_lt v
  intro _ _ h _
  rw [if_pos (by omega)]
  simp only [Option.bind_some, Option.some.injEq]
  rw [CloseS.uintOf_val (show 0 ≤ _ ∧ _ < (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int) by omega)]
  exact decide_eq_true (by omega)

end Parts

/-! ## The specifications -/

def apprCall : Fml AllowanceDelta [] := dl!{ [ _approve(o, s, a); ] true }
def incCall : Fml AllowanceDelta [] := dl!{ [ bool ok = increaseAllowance(s, d); ] true }
def decCall : Fml AllowanceDelta [] := dl!{ [ bool ok = decreaseAllowance(s, d); ] true }

/-- Wherever `_approve` returns: the slot holds `amount`, no other slot changed. -/
theorem approve_box : FunContract (call_part% 1 apprCall) (call_part% 2 apprCall) .tt
    (.and cdlIn![uint se1, uint se2, uint se3, old, oldNet]{ find(storage, _allowances[se1][se2]) = se3 }
    (.and cdlIn![uint se1, uint se2, uint se3, old, oldNet]{ ∀ uint k; ∀ uint j; (k != se1 →
        find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet]{ ∀ uint k; ∀ uint j; (j != se2 →
        find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) })) .box := by
  refine FunContract.ofValid' (args := call_part% 0 apprCall) ?_
  sol_symex; sol_decide

/-- `requires owner != 0 && spender != 0; ensures _allowances[owner][spender] == amount;`
and every other allowance kept, a revert otherwise, of `_approve(owner, spender, amount)`. -/
theorem approve_total :
    TotalSpec (call_part% 1 apprCall) (call_part% 2 apprCall)
      cdlIn![uint se1, uint se2, uint se3]{ se1 != 0 ∧ se2 != 0 }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
        find(storage, _allowances[se1][se2]) = se3 }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet]{ ∀ uint k; ∀ uint j;
        ((k != se1 ∨ j != se2) →
          find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) } := by
  refine total_of_parts (by rev_runs) ?_
    (contract_mono approve_box fun _ h => ⟨h.1, frame_split h.2.1 h.2.2⟩) (contract_notAnd ?_ ?_)
  all_goals
    refine FunContract.ofValid' (args := call_part% 0 apprCall) ?_
    sol_symex; sol_decide

/-- Wherever `increaseAllowance` returns: the allowance has grown by `addedValue`, no other changed. -/
theorem increase_box : FunContract (call_part% 1 incCall) (call_part% 2 incCall) .tt
    (.and (.and cdlIn![uint se1, uint se2, old, oldNet, bool se3]{
        se3 == true ∧ msg.sender != 0 ∧ se1 != 0 ∧
          find(storage, _allowances[msg.sender][se1]) = find(old, _allowances[msg.sender][se1]) + se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ find(storage, _allowances[msg.sender][se1]) >= 0 })
    (.and cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ ∀ uint k; ∀ uint j; (k != msg.sender →
        find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ ∀ uint k; ∀ uint j; (j != se1 →
        find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) })) .box := by
  refine FunContract.ofValid' (args := call_part% 0 incCall) ?_
  sol_symex; sol_decide

/-- `requires msg.sender != 0 && spender != 0 && _allowances[msg.sender][spender] <=
type(uint).max - addedValue; ensures \result && msg.sender != 0 && spender != 0 &&
_allowances[msg.sender][spender] == \old(_allowances[msg.sender][spender]) + addedValue;`
and every other allowance kept, a revert otherwise.  The bound cannot overflow itself. -/
theorem increase_total :
    TotalSpec (call_part% 1 incCall) (call_part% 2 incCall)
      cdlIn![uint se1, uint se2]{ msg.sender != 0 ∧ se1 != 0 ∧
        _allowances[msg.sender][se1] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ se3 == true ∧ msg.sender != 0 ∧ se1 != 0 ∧
        find(storage, _allowances[msg.sender][se1]) = find(old, _allowances[msg.sender][se1]) + se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ ∀ uint k; ∀ uint j;
        ((k != msg.sender ∨ j != se1) →
          find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) } := by
  refine total_of_parts (by rev_runs) ?_
    (contract_mono increase_box fun _ h => ⟨h.1.1, frame_split h.2.1 h.2.2⟩)
    (contract_notAnd ?_ (contract_notAnd ?_ ?_))
  · refine contract_weaken (req := cdlIn![uint se1, uint se2]{ msg.sender != 0 ∧ se1 != 0 ∧
        _allowances[msg.sender][se1] + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 })
      ?_ fun _ h => ⟨h.1, h.2.1, add_le rfl h.2.2⟩
    refine FunContract.ofValid' (args := call_part% 0 incCall) ?_
    sol_symex; sol_decide
  case refine_4 =>
    have keeps : FunContract (call_part% 1 incCall) (call_part% 2 incCall)
        (.not cdlIn![uint se1, uint se2]{ _allowances[msg.sender][se1] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 })
        (.not cdlIn![uint se1, uint se2, old, oldNet, bool se3]{
          find(old, _allowances[msg.sender][se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }) .box := by
      refine FunContract.ofValid' (args := call_part% 0 incCall) ?_
      sol_symex; sol_decide
    exact contract_mono (contract_and (contract_weaken increase_box fun _ _ => trivial) keeps)
      fun _ h _ => h.2 (le_of_add rfl h.1.1.2 h.1.1.1.2.2.2)
  all_goals
    refine FunContract.ofValid' (args := call_part% 0 incCall) ?_
    sol_symex; sol_decide

/-- Wherever `decreaseAllowance` returns: `subtractedValue` was at most the allowance, the
unchecked difference was written, and no other allowance changed. -/
theorem decrease_box : FunContract (call_part% 1 decCall) (call_part% 2 decCall) .tt
    (.and (.and cdlIn![uint se1, uint se2, old, oldNet, bool se3]{
        se3 == true ∧ msg.sender != 0 ∧ se1 != 0 ∧
          find(storage, _allowances[msg.sender][se1]) = find(old, _allowances[msg.sender][se1]) -% se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ find(old, _allowances[msg.sender][se1]) >= se2 })
    (.and cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ ∀ uint k; ∀ uint j; (k != msg.sender →
        find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ ∀ uint k; ∀ uint j; (j != se1 →
        find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) })) .box := by
  refine FunContract.ofValid' (args := call_part% 0 decCall) ?_
  sol_symex; sol_decide

/-- `decreaseAllowance` returns where its `requires` holds. -/
theorem decrease_returns : FunContract (call_part% 1 decCall) (call_part% 2 decCall)
    cdlIn![uint se1, uint se2]{ msg.sender != 0 ∧ se1 != 0 ∧
      _allowances[msg.sender][se1] >= se2 }
    .tt .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 decCall) ?_
  sol_symex; sol_close

/-- `requires msg.sender != 0 && spender != 0 && _allowances[msg.sender][spender] >=
subtractedValue; ensures \result && msg.sender != 0 && spender != 0 &&
_allowances[msg.sender][spender] == \old(_allowances[msg.sender][spender]) - subtractedValue;`
and every other allowance kept, a revert otherwise: the unchecked subtraction
of the body is the checked one (`sub_exact`). -/
theorem decrease_total :
    TotalSpec (call_part% 1 decCall) (call_part% 2 decCall)
      cdlIn![uint se1, uint se2]{ msg.sender != 0 ∧ se1 != 0 ∧
        _allowances[msg.sender][se1] >= se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ se3 == true ∧ msg.sender != 0 ∧ se1 != 0 ∧
        find(storage, _allowances[msg.sender][se1]) = find(old, _allowances[msg.sender][se1]) - se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ ∀ uint k; ∀ uint j;
        ((k != msg.sender ∨ j != se1) →
          find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) } := by
  refine total_of_parts (by rev_runs) decrease_returns
    (contract_mono decrease_box fun _ ⟨⟨⟨hr, ho, hs, hv⟩, hle⟩, hk, hj⟩ =>
      ⟨⟨hr, ho, hs, hv.trans (sub_exact hle)⟩, frame_split hk hj⟩)
    (contract_notAnd ?_ (contract_notAnd ?_ ?_))
  all_goals
    refine FunContract.ofValid' (args := call_part% 0 decCall) ?_
    sol_symex; sol_decide

/-! ## Callers -/

/-- The port's obligation of `increaseAllowance`, by `increase_total` at the box: no
`requires` owed. -/
theorem increaseAllowance_box : ⊨ᶠ increaseAllowance_obligation := by
  unfold increaseAllowance_obligation
  sol_step
  total_contract .nonpayable (total_at_call increase_total)
  all_goals (sol_symex; sol_close)

/-- The port's obligation of `decreaseAllowance`, by `decrease_total` at the box. -/
theorem decreaseAllowance_box : ⊨ᶠ decreaseAllowance_obligation := by
  unfold decreaseAllowance_obligation
  sol_step
  total_contract .nonpayable (total_at_call decrease_total)
  all_goals (sol_symex; sol_close)

/-- `⟨ up = increaseAllowance(s, d); down = decreaseAllowance(s, d); ⟩`: an increase and
a decrease by the same value return, and restore the allowance. -/
theorem increase_decrease : ⊨ᶠ dl!{ x0 == _allowances[msg.sender][s] ∧ msg.sender != 0 ∧ s != 0 ∧ x0 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - d →
    ⟨ bool up = increaseAllowance(s, d); bool down = decreaseAllowance(s, d); ⟩
      (up == true ∧ down == true ∧ _allowances[msg.sender][s] == x0) } := by
  sol_step
  total_contract .nonpayable (total_at_call (total_noFrame increase_total))
  case pre => sol_symex; sol_decide
  case post =>
    iterate 6 sol_step
    total_contract .nonpayable (total_at_call (total_noFrame decrease_total))
    all_goals (sol_symex; sol_close)

/-! ## Control: the overflow condition is needed -/

/-- Caller `1`, every slot at its default. -/
def start : State AllowanceDelta [] :=
  { State.init AllowanceDelta with tx := { msgSender := ⟨1, rfl⟩ } }

/-- An allowance of `type(uint).max` for spender `1` is reached: an increase by `1` overflows. -/
theorem overflow_reached : ⊨ᶠ dl!{ msg.sender = 1 →
    ⟨ _allowances[msg.sender][1] -= _allowances[msg.sender][1];
      _allowances[msg.sender][1] += 115792089237316195423570985008687907853269984665640564039457584007913129639935; ⟩
      (∀ uint s; ∀ uint d; (s = 1 → d = 1 → (msg.sender != 0 ∧ s != 0 ∧
        ¬ (_allowances[msg.sender][s] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - d)))) } := by
  sol_symex; sol_close

/-- `increase_total` without the overflow condition is no total specification: there the
call reverts. -/
theorem not_total_without_bound :
    ¬ TotalSpec (call_part% 1 incCall) (call_part% 2 incCall)
      cdlIn![uint se1, uint se2]{ msg.sender != 0 ∧ se1 != 0 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ se3 == true ∧ msg.sender != 0 ∧ se1 != 0 ∧
        find(storage, _allowances[msg.sender][se1]) = find(old, _allowances[msg.sender][se1]) + se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool se3]{ ∀ uint k; ∀ uint j;
        ((k != msg.sender ∨ j != se1) →
          find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) } := by
  obtain ⟨τ, h⟩ := Benchmarks.AlwaysReverts.exists_of_diamond rfl start (overflow_reached start rfl)
  have h := h ⟨1, rfl⟩ ⟨1, rfl⟩ rfl rfl
  exact TotalSpec.not_of_reverts _ ⟨h.1, h.2.1⟩ (increase_total.revert _ fun hq => h.2.2 hq.2.2)

/-- info: 'Solidity.Examples.TotalSpecs.AllowanceDelta.approve_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms approve_total
/-- info: 'Solidity.Examples.TotalSpecs.AllowanceDelta.increase_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms increase_total
/-- info: 'Solidity.Examples.TotalSpecs.AllowanceDelta.decrease_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decrease_total
/-- info: 'Solidity.Examples.TotalSpecs.AllowanceDelta.increaseAllowance_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms increaseAllowance_box
/-- info: 'Solidity.Examples.TotalSpecs.AllowanceDelta.decreaseAllowance_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms decreaseAllowance_box
/-- info: 'Solidity.Examples.TotalSpecs.AllowanceDelta.increase_decrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms increase_decrease
/-- info: 'Solidity.Examples.TotalSpecs.AllowanceDelta.not_total_without_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms not_total_without_bound

end Solidity.Examples.TotalSpecs.AllowanceDelta
