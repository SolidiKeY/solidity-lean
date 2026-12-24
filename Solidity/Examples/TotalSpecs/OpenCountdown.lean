import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames
import Solidity.Examples.SolkeyOpen.SolcFunctionCalls

/-!
# The open countdown, decided

`functionsRecursiveUnbounded` (`SolkeyOpen/SolcFunctionCalls.lean`) decrements
`a` and calls itself while `a > 0`, then asserts `a == 0`.  A source call is
unrolled to `recDepth = 1024` frames above an exhausted one (`Prog.recBase`).

* **Verdict** (`obligation_valid`): the open obligation is valid as stated.
* **What the total rule excludes**: exhaustion.  By the measure `a`
  (`countdown_measured`) a call entered with `a < 1024` returns, `.ok`, with
  `a = 0` (`countdown_returns`, `countdown_total`).
* **What the ordinary diamond demands**: no revert, panic or divergence, and the
  postcondition where the run returns.  It accepts an exhausted run (decision 15,
  `Modality.onTHalt`), so the obligation needs no bound on `a`, and its proof is an
  induction over the frames, without a measure.  From `a ≥ 1024` it says nothing of
  a last state: the call is exhausted there (`countdown_exhausts`), and its diamond
  holds with the postcondition `false` too (`diamond_exhausted`).
* **The exact bound**: the call returns if and only if `a < 1024`
  (`countdown_returns_iff`).  So the obligation read strictly, as "the call
  returns", is false (`strict_fails`, at `a = 1024`).
* **Frame**: the contract has no other storage location (`only_a`); the storage
  a returning call leaves is `a = 0` and nothing else (`countdown_storage`).
* **Control**: without the decrement no measure has either obligation of the rule
  (`Control.stuck_refused`).
-/

namespace Solidity.Examples.TotalSpecs.OpenCountdown

open Solidity.TotalRecursion
open Solidity.Examples.SolkeyOpen.SolcFunctionCalls
open scoped Scoped

local instance : InContract := ⟨SolcFunctionCalls⟩

/-- The call of the open obligation. -/
def countdownCall := sol{ functionsRecursiveUnbounded(); }


/-- The number the state variable `a` holds. -/
def aOf {Γ : Ctx} (σ : State SolcFunctionCalls Γ) : Nat :=
  (σ.storage.get (f := "a") (T := .prim .uint) rfl).view.1.toNat

/-- `functionsRecursiveUnbounded`, `measured_by a`. -/
def Countdown : RecGroup SolcFunctionCalls Unit 1 where
  ps _ := []
  rs _ := []
  body _ := rec_frame% countdownCall "functionsRecursiveUnbounded"
    ["functionsRecursiveUnbounded" ↦ ()]
  requires _ := cdlIn![]{ true }
  ensures _ := cdlIn![old, oldNet]{ a == 0 }
  measure _ := .cons (.read (.root "a" rfl)) .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- The step before the call, from `a > 0`, returns with `a` strictly smaller. -/
theorem measure_drops : ⊨ᶠ dl!{ a > 0 → m == a → ⟨ a = a - 1; ⟩ a < m } := by
  sol_symex; sol_close

/-- The rule's obligation: a frame entered at `a = r` meets its diamond contract, its recursive
call being entered at `a < r` (`pre`). -/
theorem countdown_measured : Countdown.Measured fun _ => .nonpayable where
  defined _ σ _ := by
    refine ⟨_, rfl, ?_⟩
    exact inBox_words σ (Countdown.measure ()) rfl
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Countdown, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx []
      at_literals sol_symex_rec
      case h₁ =>
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post => at_literals sol_symex; sol_close
      all_goals sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Countdown] at h ⊢
    unbounded h

/-- **The open obligation is valid**, for every `a`: by induction over the frames, the bottom one
exhausted, which the diamond accepts.  No measure is used, and no termination is claimed. -/
theorem obligation_valid : ⊨ᶠ functionsRecursiveUnbounded_obligation := by
  unfold functionsRecursiveUnbounded_obligation
  rec_contract_by .nonpayable cdlIn![]{ true } cdlIn![old, oldNet]{ true }
  case hc =>
    apply RecContract.unroll
    intro n t ih
    refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx []
      sol_symex_rec
      case h₁ =>
        rec_contract ih
        case pre => sol_symex; sol_close
        case post => sol_symex; sol_close
      all_goals sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- The group's body is the elaborator's unrolling. -/
theorem countdown_callBody (D : Nat) : Countdown.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Countdown.body () (fun _ => n) (fun _ => t)) D := rfl

/-- The source's call. -/
abbrev callStmt : Stmt SolcFunctionCalls [] [] :=
  .callRec "functionsRecursiveUnbounded" recDepth .nil .none (Countdown.callBody recDepth ())

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem countdownCall_eq : countdownCall = .cons callStmt .nil := by
  rw [callStmt, countdown_callBody]; rfl

/-- Below the measure there are `a` values. -/
theorem rank_eq (σ : State SolcFunctionCalls []) :
    weight Countdown.bound (Countdown.rank () σ) = aOf σ := by
  show aOf σ * 1 + 0 = aOf σ
  omega

/-- What `ensures` says of a frame's last state. -/
theorem zero_of_ensures (σ : State SolcFunctionCalls (Olds ++ []))
    (h : holds σ (Countdown.ensures ())) : aOf σ = 0 := by
  obtain ⟨st, H, hp, env, net, bal, tx⟩ := σ
  cases st with | cons v rest =>
  cases v with | prim v =>
  have h : v = ⟨0, rfl⟩ := Option.some.inj h
  subst h
  rfl

/-- `a` is the only state variable (`only_a`), so its value fixes the storage. -/
theorem storage_of_zero {Γ : Ctx} (σ : State SolcFunctionCalls Γ) (h : aOf σ = 0) :
    σ.storage = .cons (.prim (⟨0, rfl⟩ : PrimTy.uint.Denote)) .nil := by
  obtain ⟨st, H, hp, env, net, bal, tx⟩ := σ
  cases st with | cons v rest =>
  cases rest
  cases v with | prim v =>
  have hv : v = ⟨0, rfl⟩ := Subtype.ext (by
    have := uint_bounds v
    change v.1.toNat = 0 at h
    show v.1 = 0
    omega)
  rw [hv]

theorem lt_of_holds (σ : State SolcFunctionCalls []) (h : holds σ dl!{ a < 1024 }) :
    aOf σ < recDepth := by
  obtain ⟨st, H, hp, env, net, bal, tx⟩ := σ
  cases st with | cons v rest =>
  cases v with | prim v =>
  have h : v.1 < 1024 := of_decide_eq_true (Option.some.inj h)
  show v.1.toNat < 1024
  omega

theorem le_of_holds (σ : State SolcFunctionCalls []) (h : holds σ dl!{ 1024 <= a }) :
    recDepth ≤ aOf σ := by
  obtain ⟨st, H, hp, env, net, bal, tx⟩ := σ
  cases st with | cons v rest =>
  cases v with | prim v =>
  have h : 1024 ≤ v.1 := of_decide_eq_true (Option.some.inj h)
  show 1024 ≤ v.1.toNat
  omega

/-- **Total**: from `a < 1024` the source's call runs to `.ok`, not exhausted, and
leaves `a = 0`. -/
theorem countdown_returns (σ : State SolcFunctionCalls []) (h : aOf σ < recDepth) :
    ∃ o, Stmt.run σ callStmt = .ok o ∧ aOf o.st = 0 := by
  obtain ⟨b, _, he, hs⟩ := (recursive_decreases _ _ _ Countdown).1 (.inr ⟨_, countdown_measured⟩) ()
    recDepth _ _ "functionsRecursiveUnbounded" .nil .none σ _ rfl trivial
    (by rw [rank_eq]; exact h)
  refine ⟨_, hs, ?_⟩
  show aOf b.st = 0
  exact zero_of_ensures _ he

/-- One frame entered at `n + 1` is exhausted if the frame below is at `n`. -/
theorem frame_exhausts (d : Unit → Nat) (t : (j : Unit) → Unit → Countdown.Body j) (n : Nat)
    (ih : ∀ τ : State SolcFunctionCalls [], n ≤ aOf τ →
      Prog.run τ (t () ()) = .error .exhausted)
    (σ : State SolcFunctionCalls []) (h : n + 1 ≤ aOf σ) :
    Prog.run σ (Countdown.body () d t) = .error .exhausted := by
  obtain ⟨st, H, hp, env, net, bal, tx⟩ := σ
  cases st with | cons v rest =>
  cases rest
  cases v with | prim v =>
  obtain ⟨v, hv⟩ := v
  change n + 1 ≤ v.toNat at h
  have hr : PrimTy.uint.inRange (v - 1) = true := by
    have := uint_bounds ⟨v, hv⟩
    simp only [PrimTy.inRange, decide_eq_true_eq] at hv ⊢
    omega
  have ih := ih ⟨.cons (.prim (⟨v - 1, hr⟩ : PrimTy.uint.Denote)) .nil, H, hp, env, net, bal, tx⟩
    (show n ≤ (v - 1).toNat by omega)
  let σ : State SolcFunctionCalls [] :=
    ⟨.cons (.prim (⟨v, hv⟩ : PrimTy.uint.Denote)) .nil, H, hp, env, net, bal, tx⟩
  have hsub : PrimTy.ofInt? .uint (v - 1) = some ⟨v - 1, hr⟩ := dif_pos hr
  have hgt : decide (v > 0) = true := decide_eq_true (by omega)
  -- `a > 0`
  have hc : (Val.binop .gt rfl rfl (.read (.root "a" rfl)) (.simple (.lit 0 rfl)) :
      Val SolcFunctionCalls [] .bool).evalT σ = .ok true := by
    show TRes.ofOpt (some (decide (v > 0))) = _
    rw [hgt]
    rfl
  -- `a - 1`
  have he : (Val.binop .sub rfl rfl (.read (.root "a" rfl)) (.simple (.lit 1 rfl)) :
      Val SolcFunctionCalls [] .uint).evalT σ = .ok ⟨v - 1, hr⟩ := by
    show TRes.ofOpt (PrimTy.ofInt? .uint (v - 1)) = _
    rw [hsub]
    rfl
  have hw : Stmt.run σ (.assign (.root "a" rfl) (.val (.binop .sub rfl rfl (.read (.root "a" rfl))
      (.simple (.lit 1 rfl))))) = .ok ⟨⟨.cons (.prim (⟨v - 1, hr⟩ : PrimTy.uint.Denote)) .nil,
        H, hp, env, net, bal, tx⟩, List.prefix_refl _⟩ := by
    show (Val.evalT σ _ >>= fun x => pure (SVal.prim x)) >>= _ = _
    rw [he]
    rfl
  let τ : State SolcFunctionCalls [] :=
    ⟨.cons (.prim (⟨v - 1, hr⟩ : PrimTy.uint.Denote)) .nil, H, hp, env, net, bal, tx⟩
  have hcall : Stmt.run τ (.callRec "functionsRecursiveUnbounded" (d ()) .nil .none (t ())) =
      .error .exhausted := by
    show (Prog.run τ (t () ()) >>= _) = _
    rw [ih]
    rfl
  -- a halt of the first statement is one of the sequence
  have halt : ∀ {Γ Γ' : Ctx} {ρ : State SolcFunctionCalls Γ} {s : Stmt SolcFunctionCalls Γ Γ'}
      {P : Prog SolcFunctionCalls Γ' Γ'}, Stmt.run ρ s = .error .exhausted →
      Prog.run ρ (.cons s P) = .error .exhausted := by
    intro Γ Γ' ρ s P hs
    show TRun.seq s.runR P.runR ρ = _
    unfold TRun.seq
    rw [show s.runR ρ = _ from hs]
  refine halt ?_
  show (Prog.run σ (.cons (.ite _ _ _) .nil)).map _ = _
  rw [halt]
  · rfl
  show (Val.evalT σ _ >>= _) = _
  rw [hc]
  show (Prog.run σ (.cons (.assign _ _) (.cons
    (.callRec "functionsRecursiveUnbounded" (d ()) .nil .none (t ())) .nil))).map _ = _
  rw [Prog.run_cons_ok hw]
  show ((Prog.run τ (.cons
    (.callRec "functionsRecursiveUnbounded" (d ()) .nil .none (t ())) .nil)).map _).map _ = _
  rw [halt hcall]
  rfl

/-- **From `a ≥ D` the call unrolled to `D` frames is exhausted**, by induction over the frames. -/
theorem body_exhausts (D : Nat) : ∀ σ : State SolcFunctionCalls [], D ≤ aOf σ →
    Prog.run σ (Countdown.callBody D () ()) = .error .exhausted := by
  rw [countdown_callBody]
  induction D with
  | zero => exact fun _ _ => rfl
  | succ D ih => exact frame_exhausts _ _ D ih

/-- From `a ≥ 1024` the source's call is exhausted. -/
theorem countdown_exhausts (σ : State SolcFunctionCalls []) (h : recDepth ≤ aOf σ) :
    Stmt.run σ callStmt = .error .exhausted := by
  show (Prog.run σ (Countdown.callBody recDepth () ()) >>= _) = _
  rw [body_exhausts recDepth σ h]
  rfl

/-- **The exact bound**: the source's call returns if and only if `a < 1024`. -/
theorem countdown_returns_iff (σ : State SolcFunctionCalls []) :
    (∃ o, Stmt.run σ callStmt = .ok o) ↔ aOf σ < recDepth := by
  refine ⟨fun ⟨o, ho⟩ => Nat.lt_of_not_le fun h => ?_, fun h => ?_⟩
  · rw [countdown_exhausts σ h] at ho
    cases ho
  · obtain ⟨o, ho, _⟩ := countdown_returns σ h
    exact ⟨o, ho⟩

/-- The contract's only state variable is `a`. -/
theorem only_a : SolcFunctionCalls.vars = [("a", .prim .uint)] := rfl

/-- The whole storage a returning call leaves: `a = 0`. -/
theorem countdown_storage (σ : State SolcFunctionCalls []) (h : aOf σ < recDepth) :
    ∃ o, Stmt.run σ callStmt = .ok o ∧
      o.st.storage = .cons (.prim (⟨0, rfl⟩ : PrimTy.uint.Denote)) .nil := by
  obtain ⟨o, ho, hz⟩ := countdown_returns σ h
  exact ⟨o, ho, storage_of_zero _ hz⟩

/-- The diamond within the bound, by the total contract (`countdown_returns`: the run is `.ok`). -/
theorem countdown_total : ⊨ᶠ dl!{ a < 1024 → ⟨ functionsRecursiveUnbounded(); ⟩ a == 0 } := by
  have h := countdown_measured.contract () recDepth (req := cdlIn![]{ a < 1024 }) fun σ h =>
    ⟨trivial, by rw [rank_eq]; exact lt_of_holds σ h⟩
  rw [countdown_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- Beyond the bound the ordinary diamond holds of any postcondition, `false` included. -/
theorem diamond_exhausted :
    ⊨ᶠ dl!{ 1024 <= a → ⟨ functionsRecursiveUnbounded(); ⟩ false } := by
  intro σ h
  have hr : Prog.run σ countdownCall = .error .exhausted := by
    rw [countdownCall_eq]
    show TRun.seq (Stmt.runR callStmt) (Prog.runR .nil) σ = _
    unfold TRun.seq
    rw [show Stmt.runR callStmt σ = _ from countdown_exhausts σ (le_of_holds σ h)]
  show Modality.diamond.afterRunTR _ (Prog.run σ countdownCall >>= _)
  rw [hr]
  exact ⟨rfl, nofun⟩

/-- `a` is `n`, and `msg.value` 0. -/
def start (n : PrimTy.uint.Denote) : State SolcFunctionCalls [] :=
  { State.init SolcFunctionCalls with storage := .cons (.prim n) .nil }

/-- **Read strictly, the obligation fails**: its premises do not make the call return. -/
theorem strict_fails : ¬ ∀ σ : State SolcFunctionCalls [],
    holds σ dl!{ msg.value == 0 ∧ wt(storage) } → ∃ o, Stmt.run σ callStmt = .ok o := by
  intro h
  have hr := h (start ⟨1024, rfl⟩) ⟨rfl, _, rfl, by decide +kernel⟩
  exact absurd ((countdown_returns_iff _).1 hr) (Nat.lt_irrefl 1024)

end Solidity.Examples.TotalSpecs.OpenCountdown

namespace Solidity.Examples.TotalSpecs.OpenCountdown.Control

open Solidity.TotalRecursion
open scoped Scoped

/-- The countdown without its decrement. -/
def NoDecrement : Contract := contract!{
  uint a;
  function functionsRecursiveUnbounded() public {
    if (a > 0) { functionsRecursiveUnbounded(); } else { assert(a == 0); }
  }
}

local instance : InContract := ⟨NoDecrement⟩

/-- A call of it. -/
def stuckCall := sol{ functionsRecursiveUnbounded(); }

/-- The variant, measured by any `m` within any bound `b`. -/
def Stuck {k : Nat} (m : LoopMetrics NoDecrement [] k) (b : LoopMetrics.NatTuple k) :
    RecGroup NoDecrement Unit k where
  ps _ := []
  rs _ := []
  body _ := rec_frame% stuckCall "functionsRecursiveUnbounded" ["functionsRecursiveUnbounded" ↦ ()]
  requires _ := cdlIn![]{ true }
  ensures _ := cdlIn![old, oldNet]{ a == 0 }
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

variable {k : Nat} (m : LoopMetrics NoDecrement [] k) (b : LoopMetrics.NatTuple k)

/-- The group's body is the elaborator's unrolling. -/
theorem stuck_callBody (D : Nat) : (Stuck m b).callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => (Stuck m b).body () (fun _ => n) (fun _ => t)) D := rfl

/-- The source's call runs the group's body, `recDepth` frames deep. -/
example : stuckCall = .cons (.callRec "functionsRecursiveUnbounded" recDepth .nil .none
    ((Stuck m b).callBody recDepth ())) .nil := by rw [stuck_callBody]; rfl

/-- Entered where `a > 0`, it ends at no depth. -/
theorem stuck_never (D : Nat) :
    RecContract (ps := []) (rs := []) .nonpayable ((Stuck m b).callBody D () ())
      cdlIn![]{ a > 0 } (.not .tt) .box := by
  change RecContract (ps := []) (rs := []) .nonpayable (recUnroll Prog.recBase
    (fun n (t : Unit → Prog NoDecrement [] []) =>
      (Stuck m b).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Stuck]
  refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx []
    sol_symex_rec
    case h₁ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
    all_goals sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- **No measure**: of any length, within any bound, neither obligation of the total rule holds. -/
theorem stuck_refused : ¬ (Stuck m b).Decreases ∧ ∀ μ, ¬ (Stuck m b).Measured μ :=
  (Stuck m b).refused (i := ()) (Γ := []) .none
    { State.init NoDecrement with storage := .cons (.prim (⟨1, rfl⟩ : PrimTy.uint.Denote)) .nil }
    trivial (req := cdlIn![]{ a > 0 }) rfl (stuck_never m b)

end Solidity.Examples.TotalSpecs.OpenCountdown.Control

namespace Solidity.Examples.TotalSpecs.OpenCountdown

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.obligation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms obligation_valid

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.countdown_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms countdown_measured

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.measure_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measure_drops

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.countdown_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms countdown_returns

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.countdown_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms countdown_returns_iff

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.countdown_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms countdown_storage

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.countdown_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms countdown_total

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.diamond_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms diamond_exhausted

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.strict_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms strict_fails

/-- info: 'Solidity.Examples.TotalSpecs.OpenCountdown.Control.stuck_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Control.stuck_refused

end Solidity.Examples.TotalSpecs.OpenCountdown
