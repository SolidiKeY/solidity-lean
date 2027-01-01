import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames

/-!
# A body with two recursive calls: the moves of Hanoi

`moves(n)` calls itself twice at `n - 1`, one call after the other, and
returns `2 ^ n - 1`.  The bound `n <= 255` keeps its sum and
the `2 ** n` of `ensures` within a word (`moves_fits`).  The formula grammar
has no `**`, but the calculus has the term, so `ensures` names the power by it
(`hanoi`).  The goal `Solidity.Goals.recursiveDecreases` gives that the call
returns, and `moves_value` reads its result over `Nat`.

`stuck` is `moves` but for its second call, which passes `n` unchanged: no
measure has either obligation.
-/

namespace Solidity.Examples.TotalRecursion.TwoCalls

open Solidity.TotalRecursion

/-- `moves`, and `stuck`, whose second call does not decrease. -/
def Hanoi : Contract := contract!{
  function moves(uint n) returns (uint r) {
    if (n == 0) { return 0; }
    uint a = moves(n - 1);
    uint b = moves(n - 1);
    return a + b + 1;
  }
  function stuck(uint n) returns (uint r) {
    if (n == 0) { return 0; }
    uint a = stuck(n - 1);
    uint b = stuck(n);
    return a + b + 1;
  }
}

local instance : InContract := ⟨Hanoi⟩

open scoped Scoped

def movesCall := sol{ uint z = moves(3); }

/-- A `uint` literal, as a term. -/
abbrev lit (k : PrimTy.uint.Denote) {Γ : Ctx} : Tm Hanoi Γ (.val .uint) := .app0 (.lit k)

/-- `2 ** n - 1`. -/
abbrev hanoi {Γ : Ctx} (n : Tm Hanoi Γ (.val .uint)) : Tm Hanoi Γ (.val .uint) :=
  .app2 (.binop .sub rfl) (.app2 (.binop .pow rfl) (lit ⟨2, rfl⟩) n) (lit ⟨1, rfl⟩)

/-- `moves`, `measured_by n`. -/
def Moves : RecGroup Hanoi Unit 1 where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% movesCall "moves" ["moves" ↦ ()]
  requires _ := cdlIn![uint n]{ n <= 255 }
  ensures _ := show Fml Hanoi ([.val .uint] ++ (Olds ++ [.val .uint])) from
    .eq (.pvV .here) (hanoi (.pvV (.there (.there (.there .here)))))
  measure _ := .cons (.simple (.local .here)) .nil
  bound := (256, ())
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- **The bound is enough**: up to `n = 255` the sum the body returns is
`2 ^ n - 1`, and `2 ^ n` is a word. -/
theorem moves_fits {n : Nat} (hn : n ≤ 255) :
    (n ≠ 0 → (2 ^ (n - 1) - 1) + (2 ^ (n - 1) - 1) + 1 = 2 ^ n - 1) ∧ 2 ^ n < 2 ^ 256 := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hn
  refine ⟨fun h => ?_, by omega⟩
  have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← Nat.pow_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
  have := Nat.two_pow_pos (n - 1)
  omega

/-- For `n ≠ 0`, `2 ^ n` is twice `2 ^ (n - 1)`; both are positive, and `2 ^ n` is at most
`2 ^ 255`. -/
theorem pow_step {n : Int} (h₀ : 0 ≤ n) (hn : n ≤ 255) :
    (n ≠ 0 → (2 : Int) ^ n.toNat = 2 * 2 ^ (n - 1).toNat) ∧ 1 ≤ (2 : Int) ^ (n - 1).toNat ∧
      1 ≤ (2 : Int) ^ n.toNat ∧ (2 : Int) ^ n.toNat ≤ 2 ^ 255 := by
  refine ⟨fun h => ?_, Int.pow_pos (by decide), Int.pow_pos (by decide), ?_⟩
  · rw [show n.toNat = (n - 1).toNat + 1 by omega, Int.pow_succ, Int.mul_comm]
  · exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (show n.toNat ≤ 255 by omega)

/-- The frame's proof but for the arithmetic of its last step, which it is
handed back (a declaration of its own, for its heartbeats). -/
def movesLeaf (d : Unit → Nat) (t : (j : Unit) → Unit → Moves.Body j) (r : LoopLex.UIntTuple 1)
    (ih : RecContract .pure (t () ()) (.and (Moves.requires ()) (below (Moves.measure ()) r))
      (Moves.ensures ()) .diamond) :
    (L : Prop) ×' (L → RecContract .pure (Moves.body () d t)
      (.and (Moves.requires ()) (equals (Moves.measure ()) r)) (Moves.ensures ()) .diamond) := by
  apply PSigma.mk
  intro l
  dsimp only [Moves] at ih ⊢
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    at_literals sol_symex_rec
    case h₂ =>
      rec_contract ih
      case post =>
        at_literals sol_symex_rec
        rec_contract ih
        case post => at_literals sol_symex; exact l
        case pre => clear l; at_literals sol_symex; sol_close
      case pre => clear l; at_literals sol_symex; sol_close
    case h₁ => clear l; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- `(2 ^ (n - 1) - 1) + (2 ^ (n - 1) - 1) + 1` is `2 ^ n - 1`, no operation overflowing. -/
theorem moves_leaf (d : Unit → Nat) (t : (j : Unit) → Unit → Moves.Body j)
    (r : LoopLex.UIntTuple 1)
    (ih : RecContract .pure (t () ()) (.and (Moves.requires ()) (below (Moves.measure ()) r))
      (Moves.ensures ()) .diamond) : (movesLeaf d t r ih).1 := by
  show Fml.Valid _
  clear ih
  sol_close_unwrap
  intro σ
  sol_close_eval
  intro n h₀ h₁ hn _
  have hp := pow_step h₀ hn
  generalize (2 : Int) ^ n.toNat = P at hp ⊢
  generalize (2 : Int) ^ (n - 1).toNat = Q at hp ⊢
  sol_close_landed
  intros
  repeat' (first | intro _ | apply And.intro)
  all_goals omega

/-- **The frame obligation**: both calls, at `n - 1`, are at a smaller `n`, and the frame
returns `2 ** n - 1`. -/
theorem moves_measured : Moves.Measured fun _ => .pure where
  defined _ σ h :=
    have : σ.env.1.1 ≤ 255 := of_decide_eq_true (Option.some.inj h)
    ⟨_, rfl, show σ.env.1.1.toNat < 256 by omega, trivial⟩
  frame _ d t r ih := (movesLeaf d t r (ih ())).2 (moves_leaf d t r (ih ()))
  unbounded _ d s t h := by
    dsimp only [Moves] at h ⊢
    unbounded h

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem moves_callBody (D : Nat) : Moves.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Moves.body () (fun _ => n) (fun _ => t)) D := rfl

/-- Within the bound, a call has more frames than its measure needs. -/
theorem moves_weight (σ : State Hanoi [.val .uint]) (h : holds σ (Moves.requires ())) :
    holds σ (Moves.requires ()) ∧ weight Moves.bound (Moves.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have : σ.env.1.1 ≤ 255 := of_decide_eq_true (Option.some.inj h)
  show σ.env.1.1.toNat * 1 + 0 < 1024
  omega

/-- **At the diamond**: `z = moves(x)` ends with `z = 2 ** x - 1`
(`moves_value`: the run is `.ok`). -/
theorem moves_total : ⊨ᶠ dl!{ x <= 255 → ⟨ z = moves(x); ⟩
    ‹.eq (.pvV (.there .here)) (hanoi (.pvV .here))› } := by
  have h := moves_measured.contract () recDepth moves_weight
  rw [moves_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- The arguments of `moves(x)`. -/
def movesArgs : Args Hanoi [.val .uint, .val .uint] [.val .uint] :=
  Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))

example : movesCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "moves" recDepth (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl)))
      (.val .uint (.fresh "se" 2) (some .here)) (Moves.callBody recDepth ())) .nil) := by
  rw [moves_callBody]; rfl

/-- The term `2 ** t - 1` has the value `2 ^ t - 1` up to `t = 255`. -/
theorem hanoi_eval {Γ : Ctx} (σ : State Hanoi Γ) (t : Tm Hanoi Γ (.val .uint))
    {v : PrimTy.uint.Denote} (ht : t.eval σ = some v) (h₀ : 0 ≤ v.1) (hv : v.1 ≤ 255) :
    ∃ w : PrimTy.uint.Denote, (hanoi t).eval σ = some w ∧ w.1 = 2 ^ v.1.toNat - 1 := by
  obtain ⟨-, -, hl, hu⟩ := pow_step h₀ hv
  have word (x : Int) (h : 0 ≤ x) (h' : x ≤ 2 ^ 255) : PrimTy.uint.inRange x = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  have hp : BinOp.evalT (p := .uint) .pow rfl (⟨2, rfl⟩ : PrimTy.uint.Denote) v =
      some (⟨2 ^ v.1.toNat, word _ (by omega) hu⟩ : PrimTy.uint.Denote) := by
    show ((if v.1 < 0 then none else some ((2 : Int) ^ v.1.toNat)).bind PrimTy.uint.ofInt?) = _
    rw [if_neg (by omega)]
    exact dif_pos _
  have hs : BinOp.evalT (p := .uint) .sub rfl
      (⟨2 ^ v.1.toNat, word _ (by omega) hu⟩ : PrimTy.uint.Denote) (⟨1, rfl⟩ : PrimTy.uint.Denote) =
      some (⟨2 ^ v.1.toNat - 1, word _ (by omega) (by omega)⟩ : PrimTy.uint.Denote) := dif_pos _
  refine ⟨⟨2 ^ v.1.toNat - 1, word _ (by omega) (by omega)⟩, ?_, rfl⟩
  rw [hanoi, Tm.eval_binop, Tm.eval_binop, ht]
  exact (congrArg (Option.bind · _) hp).trans hs

/-- **Strictly**: from every state with `x` at most 255, the call `z = moves(x);` runs to
`.ok` (a diamond alone also accepts an exhausted run) and leaves `2 ^ x - 1`, over
`Nat`, in `z`. -/
theorem moves_value (σ : State Hanoi [.val .uint, .val .uint]) (hn : σ.env.1.1 ≤ 255) :
    ∃ o, Stmt.run σ (.callRec "moves" recDepth movesArgs
        (.val .uint (.fresh "se" 2) (some (.there .here))) (Moves.callBody recDepth ())) = .ok o ∧
      o.st.env.2.1.1.toNat = 2 ^ σ.env.1.1.toNat - 1 := by
  have hr : holds (σ.withEnv (show TEnv Hanoi σ.H [.val .uint] from (σ.env.1, ())))
      (Moves.requires ()) := congrArg some (decide_eq_true (p := σ.env.1.1 ≤ 255) hn)
  obtain ⟨b, _, _, hs⟩ := (recursive_decreases _ _ _ Moves).1 (.inr ⟨_, moves_measured⟩) ()
    recDepth _ _ "moves" movesArgs (.val .uint (.fresh "se" 2) (some (.there .here))) σ
    _ rfl hr (moves_weight _ hr).2
  obtain ⟨o, ho, hx⟩ : ∃ o, Stmt.run σ (.callRec "moves" recDepth movesArgs
      (.val .uint (.fresh "se" 2) (some (.there .here))) (Moves.callBody recDepth ())) = .ok o ∧
      o.st.env.1.1 = σ.env.1.1 := ⟨_, hs, rfl⟩
  refine ⟨o, ho, ?_⟩
  have h : Modality.diamond.afterRunTR
      (fun τ => holds τ (.eq (.pvV (.there .here)) (hanoi (.pvV .here))))
      (Prog.runFrames σ (.cons (.callRec "moves" recDepth movesArgs
        (.val .uint (.fresh "se" 2) (some (.there .here))) (Moves.callBody recDepth ())) .nil)
        .nil) := by
    rw [moves_callBody]
    exact moves_total σ.glob σ.env.2.1 σ.env.1
      (congrArg some (decide_eq_true (p := σ.env.1.1 ≤ 255) hn))
  rw [Prog.runFrames, Prog.run_cons_ok (P := .nil) ho] at h
  have h : holds o.st (.eq (.pvV (.there .here)) (hanoi (.pvV .here))) := h.1
  obtain ⟨w, hw, hv⟩ := hanoi_eval o.st (.pvV .here) rfl (PrimTy.uint_nonneg _)
    (show o.st.env.1.1 ≤ 255 by omega)
  have h : o.st.env.2.1 = w := (holds_eq_of_eval rfl hw).1 h
  rw [h, hv]
  show ((2 : Int) ^ o.st.env.1.1.toNat - 1).toNat = _
  rw [hx, show (2 : Int) ^ σ.env.1.1.toNat = ((2 ^ σ.env.1.1.toNat : Nat) : Int) by norm_cast]
  omega

/-- **`moves(n + 1)` is `2 * moves(n) + 1`** for `n + 1` at most 255: the calls `z = moves(x);`
from two states, whose `x` are `n` and `n + 1`, both return. -/
theorem moves_succ (σ τ : State Hanoi [.val .uint, .val .uint]) (hn : τ.env.1.1 = σ.env.1.1 + 1)
    (hb : τ.env.1.1 ≤ 255) :
    ∃ o p, Stmt.run σ (.callRec "moves" recDepth movesArgs
        (.val .uint (.fresh "se" 2) (some (.there .here))) (Moves.callBody recDepth ())) = .ok o ∧
      Stmt.run τ (.callRec "moves" recDepth movesArgs
        (.val .uint (.fresh "se" 2) (some (.there .here))) (Moves.callBody recDepth ())) = .ok p ∧
      p.st.env.2.1.1.toNat = 2 * o.st.env.2.1.1.toNat + 1 := by
  obtain ⟨o, ho, hv⟩ := moves_value σ (by omega)
  obtain ⟨p, hp, hw⟩ := moves_value τ hb
  have h₀ := PrimTy.uint_nonneg σ.env.1
  refine ⟨o, p, ho, hp, ?_⟩
  rw [hv, hw, hn, show (σ.env.1.1 + 1).toNat = σ.env.1.1.toNat + 1 by omega, Nat.pow_succ]
  have := Nat.two_pow_pos σ.env.1.1.toNat
  omega

/-! ## The control -/

def stuckCall := sol{ uint z = stuck(1); }

/-- `stuck`, with `moves`'s contract, `measured_by m`, for any `m`. -/
def Stuck {k : Nat} (m : LoopMetrics Hanoi [.val .uint] k) (b : LoopMetrics.NatTuple k) :
    RecGroup Hanoi Unit k where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% stuckCall "stuck" ["stuck" ↦ ()]
  requires := Moves.requires
  ensures := Moves.ensures
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

variable {k : Nat} (m : LoopMetrics Hanoi [.val .uint] k) (b : LoopMetrics.NatTuple k)

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem stuck_callBody (D : Nat) : (Stuck m b).callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => (Stuck m b).body () (fun _ => n) (fun _ => t)) D := rfl

example : stuckCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "stuck" recDepth (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl)))
      (.val .uint (.fresh "se" 2) (some .here)) ((Stuck m b).callBody recDepth ())) .nil) := by
  rw [stuck_callBody]; rfl

/-- Entered at 1, `stuck` ends at no depth.  Its first call is entered at 0 (the
contract beside it), its second at 1 again. -/
theorem stuck_never (D : Nat) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Stuck m b).callBody D () ())
        cdlIn![uint n]{ n == 0 } cdlIn![uint n, old, oldNet, uint r]{ true } .box ∧
      RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Stuck m b).callBody D () ())
        cdlIn![uint n]{ n == 1 } (.not .tt) .box := by
  refine recUnroll_induct (step := fun n (t : Unit → Prog Hanoi [.val .uint, .val .uint]
      [.val .uint, .val .uint]) => (Stuck m b).body () (fun _ => n) (fun _ => t))
    (fun p => RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure p
        cdlIn![uint n]{ n == 0 } cdlIn![uint n, old, oldNet, uint r]{ true } .box ∧
      RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure p
        cdlIn![uint n]{ n == 1 } (.not .tt) .box)
    ⟨RecContract.base _ _ _ _, RecContract.base _ _ _ _⟩ (fun n t ih => ?_) D
  have hw : Prog.within .pure ((Stuck m b).body () (fun _ => n) (fun _ => t)) = true := by
    simp only [Stuck, Prog.within, Stmt.within, ih.1.2.1, Bool.and_true]
    rfl
  dsimp only [Stuck] at hw ⊢
  refine ⟨⟨FunContract.forall_val ?_, hw, rfl⟩, ⟨FunContract.forall_val ?_, hw, rfl⟩⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih.1
      case pre => sol_symex; sol_close
      case post =>
        sol_symex_rec
        rec_contract ih.1
        case pre => sol_symex; sol_close
        case post => sol_symex; sol_close
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih.1
      case pre => sol_symex; sol_close
      case post =>
        sol_symex_rec
        rec_contract ih.2
        case pre => sol_symex; sol_close
        case post => sol_symex; sol_close

/-- **No measure**: neither obligation holds of `stuck`. -/
theorem stuck_refused : ¬ (Stuck m b).Decreases ∧ ∀ μ, ¬ (Stuck m b).Measured μ :=
  (Stuck m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none)
    ((State.init Hanoi).push (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote))
    rfl (req := cdlIn![uint n]{ n == 1 }) rfl fun D => (stuck_never m b D).2

/-! The axioms of every theorem above: any other than the three below fails the build. -/

open Lean Elab Command in
run_elab do
  for name in
      [``moves_fits, ``pow_step, ``moves_leaf, ``moves_measured, ``moves_callBody,
       ``moves_weight, ``moves_total, ``hanoi_eval, ``moves_value, ``moves_succ,
       ``stuck_callBody, ``stuck_never, ``stuck_refused, ``movesLeaf] do
    let dependencies ← collectAxioms name
    unless dependencies.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axioms of {name}: {dependencies}"

/-- info: 'Solidity.Examples.TotalRecursion.TwoCalls.moves_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moves_measured

/-- info: 'Solidity.Examples.TotalRecursion.TwoCalls.moves_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moves_total

/-- info: 'Solidity.Examples.TotalRecursion.TwoCalls.moves_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moves_value

/-- info: 'Solidity.Examples.TotalRecursion.TwoCalls.moves_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moves_succ

/-- info: 'Solidity.Examples.TotalRecursion.TwoCalls.stuck_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stuck_refused

end Solidity.Examples.TotalRecursion.TwoCalls
