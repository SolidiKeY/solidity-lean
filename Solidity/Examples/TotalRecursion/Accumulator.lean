import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames

/-!
# A tail recursion with an accumulator, and the direct one

`sumDown(n)` adds `n` to the sum below it; `sumAcc(n, acc)` carries the sum in
`acc`.  Both decrease `n`.  From `Solidity.Goals.recursiveDecreases`: within
the bound each call returns (`down_runs`, `acc_runs`), and `sumAcc(n, 0)`
returns what `sumDown(n)` does (`same_value`).

The bound of `sumAcc` is one inequality on both arguments,
`acc + 1000 * n <= 2000000`: the recursive call keeps it (`acc_kept`), while it
does not keep `acc <= 2000000` alone (`acc_alone_not_kept`).

Two controls: a contract of `sumAcc` that forgets `acc` is refused, by the call
`sumAcc(0, 1)` (`forgetful_refused`), its frame failing in the base case
(`forgetful_base`); and a call beyond the bound reverts (`beyond_reverts`),
its accumulator overflowing (`next_overflows`).
-/

namespace Solidity.Examples.TotalRecursion.Accumulator

open Solidity.TotalRecursion

/-- `acc + n` has a name of its own: the elaborator refuses the call
`sumAcc(n - 1, acc + n)`, as pinned below. -/
def Summing : Contract := contract!{
  function sumDown(uint n) returns (uint r) {
    if (n == 0) { return 0; }
    return n + sumDown(n - 1);
  }
  function sumAcc(uint n, uint acc) returns (uint r) {
    if (n == 0) { return acc; }
    uint next = acc + n;
    return sumAcc(n - 1, next);
  }
}

/-- `sumAcc` with its argument written in the call. -/
def Direct : Contract := contract!{
  function sumAcc(uint n, uint acc) returns (uint r) {
    if (n == 0) { return acc; }
    return sumAcc(n - 1, acc + n);
  }
}

/-- error: Solidity elaboration failed: sumAcc: an argument reads a parameter -/
#guard_msgs in
example := sol[Direct]{ uint z = sumAcc(3, 4); }

local instance : InContract := ⟨Summing⟩

open scoped Scoped

/-! ## The groups -/

def downCall := sol{ uint z = sumDown(3); }

/-- The call of the first control. -/
def zeroOne := sol{ uint z = sumAcc(0, 1); }

/-- The call of the second control: `acc` is the greatest word. -/
def beyond := sol{ uint z = sumAcc(1,
  115792089237316195423570985008687907853269984665640564039457584007913129639935); }

/-- `sumDown`, `measured_by n`. -/
def Down : RecGroup Summing Unit 1 where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% downCall "sumDown" ["sumDown" ↦ ()]
  requires _ := cdlIn![uint n]{ n <= 1000 }
  ensures _ := cdlIn![uint n, old, oldNet, uint r]{ r = n * (n + 1) / 2 }
  measure _ := .cons (.simple (.local .here)) .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- `sumAcc`, `measured_by n`. -/
def Acc : RecGroup Summing Unit 1 where
  ps _ := [.val .uint, .val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% zeroOne "sumAcc" ["sumAcc" ↦ ()]
  requires _ := cdlIn![uint n, uint acc]{ n <= 1000 && acc + 1000 * n <= 2000000 }
  ensures _ := cdlIn![uint n, uint acc, old, oldNet, uint r]{ r = acc + n * (n + 1) / 2 }
  measure _ := .cons (.simple (.local (.there .here))) .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-! ## The bound is kept -/

/-- `sumDown(n - 1)` is within the bound of `sumDown(n)`. -/
theorem down_kept : ⊨ᶠ dl!{ n <= 1000 → n > 0 → ⟨ uint m = n - 1; ⟩ m <= 1000 } := by
  sol_symex; sol_close

/-- The arguments of `sumAcc`'s recursive call do not overflow, and are within
its bound. -/
theorem acc_kept : ⊨ᶠ dl!{ n <= 1000 → acc + 1000 * n <= 2000000 → n > 0 →
    ⟨ uint next = acc + n; uint m = n - 1; ⟩ (m <= 1000 && next + 1000 * m <= 2000000) } := by
  sol_symex; sol_close

/-- `acc <= 2000000` alone is not kept: `sumAcc(1, 2000000)` calls
`sumAcc(0, 2000001)`. -/
theorem acc_alone_not_kept :
    ⊨ᶠ dl!{ n = 1 → acc = 2000000 → ⟨ uint next = acc + n; ⟩ next > 2000000 } := by
  sol_symex; sol_close

/-! ## The frames -/

/-- `sumDown(n - 1)` is at a smaller `n`, and `(n - 1) * n / 2 + n` is
`n * (n + 1) / 2`. -/
theorem down_measured : Down.Measured fun _ => .pure where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (.simple (.local .here)) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Down] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "n"]
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post => at_literals sol_symex; sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Down] at h ⊢
    unbounded h

/-- The triangular number's step and range, its products as `sumAcc`'s leaves
write them. -/
theorem tri_step {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ 1000) :
    (0 ≤ n * (n + 1) ∧ n * (n + 1) ≤ 1001000) ∧
    (0 ≤ (n * (n + 1)).tdiv 2 ∧ (n * (n + 1)).tdiv 2 ≤ 1000 * n) ∧
    (n ≠ 0 → (0 ≤ (n - 1) * (n - 1 + 1) ∧ (n - 1) * (n - 1 + 1) ≤ 1001000) ∧
      0 ≤ ((n - 1) * (n - 1 + 1)).tdiv 2 ∧
      ((n - 1) * (n - 1 + 1)).tdiv 2 + n = (n * (n + 1)).tdiv 2) := by
  have hs : (n - 1) * (n - 1 + 1) = n * (n + 1) - 2 * n := by grind
  have ha : 0 ≤ n * (n + 1) := Int.mul_nonneg h0 (by omega)
  have hb : n * (n + 1) ≤ 1000 * (n + 1) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have hc : n ≠ 0 → 0 ≤ (n - 1) * (n - 1 + 1) := fun _ => Int.mul_nonneg (by omega) (by omega)
  have he := Int.tdiv_eq_ediv_of_nonneg (b := 2) ha
  refine ⟨by omega, ⟨by omega, ?_⟩, fun h => ⟨by grind, Int.tdiv_nonneg (hc h) (by decide), ?_⟩⟩
  · by_cases h : n = 0
    · subst h; decide
    · omega
  · rw [Int.tdiv_eq_ediv_of_nonneg (hc h), he, hs]; omega

/-- A leaf of `sumAcc`'s frame: `sol_close`'s evaluation, without its search
for storage facts (a leaf has none, and it exhausts the budget), and the
arithmetic by `tri_step`. -/
local macro "tri_close" : tactic => `(tactic| (
  sol_close_unwrap
  intro σ
  sol_close_eval
  sol_close_landed
  intro n h0 _ acc _ _ h1 h2 h3
  have : acc + 1000 * n ≤ 2000000 := by grind
  clear h2 h3
  have := tri_step h0 h1
  repeat' (first | intro _ | apply And.intro)
  all_goals sol_close_clear_landed
  all_goals first | omega | grind))

/-- `sumAcc(n - 1, acc + n)` is at a smaller `n`, within the bound, and
returns `acc + n * (n + 1) / 2`. -/
theorem acc_measured : Acc.Measured fun _ => .pure where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (.simple (.local (.there .here))) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Acc] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "acc", .user "n"]
      at_literals sol_symex_rec
      case h₁ => tri_close
      case h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex; tri_close
        case post => at_literals sol_symex; tri_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Acc] at h ⊢
    unbounded h

/-! ## The diamonds -/

theorem down_callBody (D : Nat) : Down.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Down.body () (fun _ => n) (fun _ => t)) D := rfl

theorem acc_callBody (D : Nat) : Acc.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Acc.body () (fun _ => n) (fun _ => t)) D := rfl

/-- `n` is at most 1000: a call has more frames. -/
theorem down_weight (σ : State Summing [.val .uint]) (h : holds σ (Down.requires ())) :
    holds σ (Down.requires ()) ∧ weight Down.bound (Down.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have h : σ.env.1.1 ≤ 1000 := of_decide_eq_true (Option.some.inj h)
  show σ.env.1.1.toNat * 1 + 0 < 1024
  omega

theorem acc_weight (σ : State Summing [.val .uint, .val .uint]) (h : holds σ (Acc.requires ())) :
    holds σ (Acc.requires ()) ∧ weight Acc.bound (Acc.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have h : σ.env.2.1.1 ≤ 1000 := of_decide_eq_true (Option.some.inj h.1)
  show σ.env.2.1.1.toNat * 1 + 0 < 1024
  omega

/-- `z = sumDown(n);` -/
theorem down_total : ⊨ᶠ dl!{ n <= 1000 → ⟨ z = sumDown(n); ⟩ z = n * (n + 1) / 2 } := by
  have h := down_measured.contract () recDepth down_weight
  rw [down_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- `z = sumAcc(n, acc);` -/
theorem acc_total : ⊨ᶠ dl!{ n <= 1000 → acc + 1000 * n <= 2000000 →
    ⟨ z = sumAcc(n, acc); ⟩ z = acc + n * (n + 1) / 2 } := by
  have h := acc_measured.contract () recDepth acc_weight
  rw [acc_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- `z = sumAcc(n, 0);`, with `sumDown`'s post. -/
theorem acc_zero_total : ⊨ᶠ dl!{ n <= 1000 → ⟨ z = sumAcc(n, 0); ⟩ z = n * (n + 1) / 2 } := by
  have h := acc_measured.contract () recDepth acc_weight
  rw [acc_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-! ## Strictly: the calls return

A diamond also accepts an exhausted run; by `recursiveDecreases` these are
`.ok`, where the diamonds' posts then hold. -/

/-- A diamond's post holds where its statement returns. -/
theorem post_of_ok {Γ Γ' : Ctx} {s : Stmt Summing Γ Γ'} {φ : Fml Summing Γ'} {σ : State Summing Γ}
    {o : Out Summing σ.H Γ'} (h : holds σ (.modal .diamond (.cons s .nil) .nil φ))
    (ho : Stmt.run σ s = .ok o) : holds o.st φ := by
  have e : Prog.runFrames σ (.cons s .nil) .nil = .ok o.st := by
    show (TRun.seq s.runR TRun.nil σ >>= _) = _
    unfold TRun.seq
    rw [show s.runR σ = .ok o from ho]
    rfl
  have h : Modality.diamond.afterRunTR (holds · φ) (Prog.runFrames σ (.cons s .nil) .nil) := h
  rw [e] at h
  exact h.1

/-- `z = sumDown(n);` where `n` and `z` are the locals. -/
def downStmt : Stmt Summing [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .callRec "sumDown" recDepth (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here)))
    (.val .uint (.fresh "se" 2) (some (.there .here))) (Down.callBody recDepth ())

/-- `z = sumAcc(n, acc);` where `n`, `acc` and `z` are the locals. -/
def accStmt : Stmt Summing [.val .uint, .val .uint, .val .uint]
    [.val .uint, .val .uint, .val .uint] :=
  .callRec "sumAcc" recDepth ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))).snoc
    .uint (.fresh "se" 2) (.simple (.local (.there .here))))
    (.val .uint (.fresh "se" 3) (some (.there (.there .here)))) (Acc.callBody recDepth ())

/-- `z = sumAcc(n, 0);` where `n` and `z` are the locals. -/
def accZeroStmt : Stmt Summing [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .callRec "sumAcc" recDepth ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))).snoc
    .uint (.fresh "se" 2) (.simple (.lit 0 rfl)))
    (.val .uint (.fresh "se" 3) (some (.there .here))) (Acc.callBody recDepth ())

/-- `sumDown(n)` returns `n * (n + 1) / 2`, for every `n` up to 1000. -/
theorem down_runs (σ : State Summing [.val .uint, .val .uint])
    (hn : holds σ cdlIn![uint z, uint n]{ n <= 1000 }) :
    ∃ o, Stmt.run σ downStmt = .ok o ∧ o.st.env.1 = σ.env.1 ∧
      holds o.st cdlIn![uint z, uint n]{ z = n * (n + 1) / 2 } := by
  have hr : holds (σ.withEnv (show TEnv Summing σ.H [.val .uint] from (σ.env.1, ())))
      (Down.requires ()) := hn
  obtain ⟨_, _, _, h⟩ := (recursive_decreases _ _ _ Down).1 (.inr ⟨_, down_measured⟩) () recDepth
    _ _ "sumDown" (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here)))
    (.val .uint (.fresh "se" 2) (some (.there .here))) σ _ rfl hr (down_weight _ hr).2
  refine ⟨_, h, rfl, post_of_ok (s := downStmt) ?_ h⟩
  unfold downStmt
  rw [down_callBody]
  exact down_total (σ.withEnv ()) σ.env.2.1 σ.env.1 hn

/-- `sumAcc(n, acc)` returns `acc + n * (n + 1) / 2`, for all arguments within
the bound. -/
theorem acc_runs (σ : State Summing [.val .uint, .val .uint, .val .uint])
    (hn : holds σ cdlIn![uint z, uint acc, uint n]{ n <= 1000 && acc + 1000 * n <= 2000000 }) :
    ∃ o, Stmt.run σ accStmt = .ok o ∧
      holds o.st cdlIn![uint z, uint acc, uint n]{ z = acc + n * (n + 1) / 2 } := by
  have hr : holds (σ.withEnv (show TEnv Summing σ.H [.val .uint, .val .uint] from
      (σ.env.2.1, σ.env.1, ()))) (Acc.requires ()) := hn
  obtain ⟨_, _, _, h⟩ := (recursive_decreases _ _ _ Acc).1 (.inr ⟨_, acc_measured⟩) () recDepth
    _ _ "sumAcc" ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))).snoc
      .uint (.fresh "se" 2) (.simple (.local (.there .here))))
    (.val .uint (.fresh "se" 3) (some (.there (.there .here)))) σ _ rfl hr (acc_weight _ hr).2
  refine ⟨_, h, post_of_ok (s := accStmt) ?_ h⟩
  unfold accStmt
  rw [acc_callBody]
  exact acc_total (σ.withEnv ()) σ.env.2.2.1 σ.env.2.1 σ.env.1 hn.1 hn.2

/-- `acc = 0` is within the bound of `sumAcc`, for every `n` up to 1000. -/
theorem zero_bound : ⊨ᶠ dl!{ ∀ uint n; ∀ uint acc;
    acc = 0 → n <= 1000 → acc + 1000 * n <= 2000000 } := by
  sol_close

/-- **The accumulator's recursion is the direct one**: for every `n` up to
1000, `z = sumAcc(n, 0);` and `z = sumDown(n);` return from any one state, with
the same `z`. -/
theorem same_value (σ : State Summing [.val .uint, .val .uint])
    (hn : holds σ cdlIn![uint z, uint n]{ n <= 1000 }) :
    ∃ o o', Stmt.run σ accZeroStmt = .ok o ∧ Stmt.run σ downStmt = .ok o' ∧
      o.st.env.2.1 = o'.st.env.2.1 := by
  have hr : holds (σ.withEnv (show TEnv Summing σ.H [.val .uint, .val .uint] from
      ((⟨0, rfl⟩ : PrimTy.uint.Denote), σ.env.1, ()))) (Acc.requires ()) :=
    ⟨hn, zero_bound (σ.withEnv ()) σ.env.1 ⟨0, rfl⟩ rfl hn⟩
  obtain ⟨_, _, _, h⟩ := (recursive_decreases _ _ _ Acc).1 (.inr ⟨_, acc_measured⟩) () recDepth
    _ _ "sumAcc" ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))).snoc
      .uint (.fresh "se" 2) (.simple (.lit 0 rfl)))
    (.val .uint (.fresh "se" 3) (some (.there .here))) σ _ rfl hr (acc_weight _ hr).2
  have hz : holds σ (.modal .diamond (.cons accZeroStmt .nil) .nil
      cdlIn![uint z, uint n]{ z = n * (n + 1) / 2 }) := by
    unfold accZeroStmt
    rw [acc_callBody]
    exact acc_zero_total (σ.withEnv ()) σ.env.2.1 σ.env.1 hn
  obtain ⟨o', h', hn', hz'⟩ := down_runs σ hn
  refine ⟨_, o', h, h', ?_⟩
  have hz := post_of_ok hz h
  obtain ⟨⟨_, _, _, ⟨_, _, _⟩, _, _, _⟩, _⟩ := o'
  cases hn'
  exact Option.some.inj (hz.trans hz'.symm)

/-! ## Control: a contract that forgets `acc` -/

/-- `sumAcc` with `sumDown`'s `ensures`. -/
def Forgetful : RecGroup Summing Unit 1 :=
  { Acc with
    ensures := fun _ => cdlIn![uint n, uint acc, old, oldNet, uint r]{ r = n * (n + 1) / 2 } }

/-- At `n = 0` it says that the return is 0. -/
theorem forgetful_zero (τ : State Summing [.val .uint, .oldNet, .old, .val .uint, .val .uint])
    (hn : τ.env.2.2.2.2.1 = (⟨0, rfl⟩ : PrimTy.uint.Denote)) (h : holds τ (Forgetful.ensures ())) :
    τ.env.1 = (⟨0, rfl⟩ : PrimTy.uint.Denote) := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _⟩, _, _, _⟩ := τ
  cases hn
  exact Option.some.inj h

/-- `sumAcc(0, 1)` is within the bound and returns 1, not `0 * (0 + 1) / 2`:
neither obligation holds, whatever the mutability. -/
theorem forgetful_refused : ¬ Forgetful.Decreases ∧ ∀ μ, ¬ Forgetful.Measured μ := by
  refine (recursive_decreases _ _ _ Forgetful).2 ⟨(), ((State.init Summing).push (t := .val .uint)
    (⟨0, rfl⟩ : PrimTy.uint.Denote)).push (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote),
    ⟨rfl, rfl⟩, fun D h => ?_⟩
  obtain ⟨o, ho, he⟩ := h (Γ := []) (.val .uint (.user "r") none)
  cases D with
  | zero => cases ho
  | succ D =>
    cases ho
    have h1 : (⟨1, rfl⟩ : PrimTy.uint.Denote) = ⟨0, rfl⟩ := forgetful_zero _ rfl he
    exact absurd h1 (by decide)

/-- The source's call `uint z = sumAcc(0, 1);` returns 1. -/
theorem zeroOne_runs (σ : State Summing []) : ∃ o, Prog.run σ zeroOne = .ok o ∧ o.st.env.1.1 = 1 :=
  ⟨_, rfl, rfl⟩

/-- **Where its proof fails**: the frame entered at measure 0 breaks the
contract whatever the calls below are (`d`, `t`), again at `sumAcc(0, 1)`: the
base case, which makes no call. -/
theorem forgetful_base (d : Unit → Nat) (t : (j : Unit) → Unit → Forgetful.Body j) :
    ¬ FunContract (Γ := []) (.val .uint (.user "r") none) (Forgetful.body () d t)
      (.and (Forgetful.requires ()) (equals (Forgetful.measure ()) (⟨0, rfl⟩, ())))
      (Forgetful.ensures ()) .diamond := fun h => by
  have he := (h (((State.init Summing).push (t := .val .uint)
    (⟨0, rfl⟩ : PrimTy.uint.Denote)).push (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote))
    ⟨⟨rfl, rfl⟩, rfl, trivial⟩).1
  have h1 : (⟨1, rfl⟩ : PrimTy.uint.Denote) = ⟨0, rfl⟩ := forgetful_zero _ rfl he
  exact absurd h1 (by decide)

/-! The leaf of that case: the return is `acc`, and is to be `n * (n + 1) / 2`. -/

/--
error: the base case is open
case h₁
d : Unit → Nat
t : (j : Unit) → Unit → Forgetful.Body j
r : LoopLex.UIntTuple 1
⊢ ⊨ᶠ
    dl{
      ∀ uint n;
        ∀ uint acc;
          ((n <= 1000 ∧ acc + 1000 * n <= 2000000) ∧ n = ‹r.fst› ∧ true) →
            { old := storage ‖ oldNet := net }
              { r := 0 } { se6 := n == 0 } (se6 = true → { r := acc } r = n * (n + 1) / 2) }
-/
#guard_msgs in
example (d : Unit → Nat) (t : (j : Unit) → Unit → Forgetful.Body j) (r : LoopLex.UIntTuple 1) :
    FunContract (Γ := []) (.val .uint (.user "r") none) (Forgetful.body () d t)
      (.and (Forgetful.requires ()) (equals (Forgetful.measure ()) r)) (Forgetful.ensures ())
      .diamond := by
  dsimp only [Forgetful, Acc]
  apply FunContract.ofValidCtx [.user "acc", .user "n"]
  at_literals sol_symex_rec
  focus first | sol_close | fail "the base case is open"

/-! ## Control: beyond the bound -/

/-- The first frame of `sumAcc(1, 2 ** 256 - 1)` overflows: `acc + n` returns no
value. -/
theorem next_overflows : ⊨ᶠ dl!{ n = 1 →
    acc = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    [ uint next = acc + n; ] false } := by
  sol_symex; sol_close

/-- `uint z = sumAcc(1, 2 ** 256 - 1);` reverts. -/
theorem beyond_reverts (σ : State Summing []) : Prog.run σ beyond = .error .revert := rfl

/-- Its arguments are not within the bound. -/
theorem beyond_bound (σ : State Summing []) : ¬ holds ((σ.push (t := .val .uint)
    (⟨1, rfl⟩ : PrimTy.uint.Denote)).push (t := .val .uint)
    (⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, rfl⟩ :
      PrimTy.uint.Denote)) (Acc.requires ()) :=
  fun h => by cases h.2

end Solidity.Examples.TotalRecursion.Accumulator

/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.down_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.down_measured
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.acc_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.acc_measured
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.acc_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.acc_kept
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.down_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.down_total
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.acc_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.acc_total
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.down_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.down_runs
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.acc_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.acc_runs
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.same_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.same_value
/--
info: 'Solidity.Examples.TotalRecursion.Accumulator.forgetful_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.forgetful_refused
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.forgetful_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.forgetful_base
/-- info: 'Solidity.Examples.TotalRecursion.Accumulator.beyond_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalRecursion.Accumulator.beyond_reverts
