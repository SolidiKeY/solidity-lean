import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames
import Solidity.Theory.GovernanceLeaves.Snapshots
import Solidity.Examples.Benchmark.Algorithms.LeafKit

/-!
# A recursion that writes storage at each level

`drain(n)` adds `n` to `total` and calls `drain(n - 1)`, until `n` is 0.  Where
`n <= 1000` and the sum fits, the call returns and `total` has grown by
`n * (n + 1) / 2` (`drain_total` at the diamond, `drain_runs` over runs, by
`recursive_decreases`).  Without the second condition it reverts at a full
`total` (`full_reverts`), and no frame obligation holds (`drain_unfit_refused`).

`ensures` names the storage at entry itself, as `find(old, total)`: no
parameter or second state variable stands for it.

The frame obligation is `Measured`: `total += n;` is a statement `Unbounded`
follows, and the frame below's contract is used by `rec_contract`, which
forgets the storage and keeps `ensures`.  `Decreases` is neither used nor
refuted for `Drain`: it is stated over runs, so the frame would have to be run
by hand up to its call, where `Measured` has `sol_symex_rec`.  Only the two leaves that read
`n * (n + 1) / 2` at `n` and at `n - 1` are closed by hand (`drain_leaf`).
-/

namespace Solidity.Examples.TotalRecursion.StorageEffect

open Solidity.TotalRecursion
open Solidity.Examples.Benchmark.Algorithms (uint_nonneg)
open Solidity.GovernanceLeaves (word_eq_getD)

/-- `drain`, over one state variable. -/
def Draining : Contract := contract!{
  uint total;
  function drain(uint n) {
    if (n == 0) { return; }
    total += n;
    drain(n - 1);
  }
}

local instance : InContract := ⟨Draining⟩

open scoped Scoped

/-- `drain(3);` -/
def drainCall := sol{ drain(3); }

/-- `drain`, `measured_by n`, where `req` holds. -/
def DrainWhere (req : Fml Draining [.val .uint]) : RecGroup Draining Unit 1 where
  ps _ := [.val .uint]
  rs _ := []
  body _ := rec_frame% drainCall "drain" ["drain" ↦ ()]
  requires _ := req
  ensures _ := cdlIn![uint n, old, oldNet]{
    find(storage, total) = find(old, total) + n * (n + 1) / 2 }
  measure _ := .cons (.simple (.local .here)) .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- `drain` where `n` is at most 1000 and the sum fits in `total`. -/
def Drain : RecGroup Draining Unit 1 := DrainWhere cdlIn![uint n]{ n <= 1000 &&
  total <= 115792089237316195423570985008687907853269984665640564039457584007913129639935
    - n * (n + 1) / 2 }

/-- `n * (n + 1) / 2` is in range for `n ≤ 1000`: what the guarded reads ask. -/
theorem tri_range {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ 1000) :
    0 ≤ n + 1 ∧
    n + 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
    0 ≤ n * (n + 1) ∧
    n * (n + 1) < 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
    0 ≤ (n * (n + 1)).tdiv 2 ∧ (n * (n + 1)).tdiv 2 <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
    0 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 -
      (n * (n + 1)).tdiv 2 ∧
    115792089237316195423570985008687907853269984665640564039457584007913129639935 -
      (n * (n + 1)).tdiv 2 <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  have a : 0 ≤ n * (n + 1) := Int.mul_nonneg h0 (by omega)
  have b : n * (n + 1) ≤ 1000 * 1001 := Int.mul_le_mul h1 (by omega) (by omega) (by omega)
  rw [Int.tdiv_eq_ediv_of_nonneg a]
  omega

/-- The step of the triangular number. -/
theorem tri_step {n : Int} (h0 : 0 ≤ n) (h : ¬n = 0) :
    (n * (n + 1)).tdiv 2 = n + ((n - 1) * (n - 1 + 1)).tdiv 2 := by
  have a : 0 ≤ n * (n + 1) := Int.mul_nonneg h0 (by omega)
  have b : 0 ≤ (n - 1) * (n - 1 + 1) := Int.mul_nonneg (by omega) (by omega)
  have c : n * (n + 1) = (n - 1) * (n - 1 + 1) + 2 * n := by grind
  rw [Int.tdiv_eq_ediv_of_nonneg a, Int.tdiv_eq_ediv_of_nonneg b, c]
  omega

/-- `total` in a storage. -/
abbrev totalOf (st : Storage Draining) : PrimTy.uint.Denote :=
  ((st.find (SRef.ofRoot "total" (T := .prim .uint) rfl)).getD (.prim PrimTy.uint.dflt)).view

/-- Its value. -/
abbrev stored (st : Storage Draining) : Int := (totalOf st).val

/-- A leaf of `drain`'s frame past `total += n;`: evaluated at `σ` and `n`, the
ranges of the triangular numbers of `n` and `n - 1` used, `total` read back by `hf`. -/
macro "drain_leaf " σ:ident n:ident x:ident hf:ident : tactic => `(tactic| (
  show Fml.Valid _
  sol_close_unwrap_th
  intro $σ:ident
  sol_close_eval
  intro $n:ident h0 _ hn
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := tri_range h0 hn
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, forall_const, not_true_eq_false, imp_false,
    and_true, not_false_eq_true]
  intro ht hr _ _ _ hz
  have hs := tri_step h0 hz
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := tri_range (n := $n - 1) (by omega) (by omega)
  simp only [b1, b2, b3, b4, b5, b6, b7, b8, forall_const, not_true_eq_false, imp_false,
    and_true, not_false_eq_true, true_and]
  have t0 : 0 ≤ stored ($σ).storage := uint_nonneg _
  unfold stored totalOf at t0
  refine ⟨?_, by omega⟩
  intro _ _ _ _ $hf:ident _ _ _ $x:ident _ _ _))

/-- `drain(n - 1)` is at a smaller `n`, with room for the rest of the sum in
the `total` this frame wrote. -/
theorem drain_measured : Drain.Measured fun _ => .nonpayable where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (.simple (.local .here)) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Drain, DrainWhere, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "n"]
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        case pre =>
          at_literals sol_symex
          drain_leaf σ n x hf
          refine ⟨fun _ _ _ _ => ⟨by omega, ?_, by omega⟩, by omega⟩
          simp only [hf, Option.getD_some, SVal.view_prim]
          omega
        case post =>
          at_literals sol_symex
          drain_leaf σ n x hf
          have t1 : 0 ≤ stored σ.storage + n + ((n - 1) * (n - 1 + 1)).tdiv 2 := by
            unfold stored totalOf; omega
          simp only [hf, Option.getD_some, SVal.view_prim]
          refine ⟨?_, by omega⟩
          intro _ _ _ _ st _ _ _ _ he _ _ _ _ _
          have he := he.1 t1 (by omega)
          omega
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Drain, DrainWhere] at h ⊢
    unbounded h

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem drain_callBody (req : Fml Draining [.val .uint]) (D : Nat) :
    (DrainWhere req).callBody D () = fun _ => recUnroll Prog.recBase
      (fun n t => (DrainWhere req).body () (fun _ => n) (fun _ => t)) D := rfl

example : drainCall = .cons (.callRec "drain" recDepth
    (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl))) .none
    (Drain.callBody recDepth ())) .nil := by
  unfold Drain; rw [drain_callBody]; rfl

/-- `n` is at most 1000, and a call has more frames. -/
theorem drain_weight (σ : State Draining [.val .uint]) (h : holds σ (Drain.requires ())) :
    holds σ (Drain.requires ()) ∧ weight Drain.bound (Drain.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have h : σ.env.1.1 ≤ 1000 := of_decide_eq_true (Option.some.inj h.1)
  show σ.env.1.1.toNat * 1 + 0 < 1024
  omega

/-- The diamond of `drain(x);`, by the total contract, `y` the `total` it is
called with (`drain_runs`: the run is `.ok`). -/
theorem drain_total : ⊨ᶠ dl!{ x <= 1000 →
    total <= 115792089237316195423570985008687907853269984665640564039457584007913129639935
      - x * (x + 1) / 2 →
    y == total → ⟨ drain(x); ⟩ find(storage, total) = y + x * (x + 1) / 2 } := by
  have h := drain_measured.contract () recDepth drain_weight
  unfold Drain at h
  rw [drain_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- `x`, the argument of `drain(x)`. -/
def drainArgs : Args Draining [.val .uint] [.val .uint] :=
  Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))

/-- `requires` from the integers it reads. -/
theorem drain_requires (τ : State Draining [.val .uint]) (hx : τ.env.1.1 ≤ 1000)
    (ht : stored τ.storage + (τ.env.1.1 * (τ.env.1.1 + 1)).tdiv 2 ≤
      115792089237316195423570985008687907853269984665640564039457584007913129639935) :
    holds τ (Drain.requires ()) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := tri_range (uint_nonneg τ.env.1) hx
  dsimp only [Drain, DrainWhere]
  sol_close_eval
  have u1 := CloseS.uintOf_val ⟨a1, a2⟩
  have u2 := CloseS.uintOf_val ⟨a3, a4⟩
  have u3 := CloseS.uintOf_val ⟨a5, a6⟩
  have u4 := CloseS.uintOf_val ⟨a7, a8⟩
  have e1 : τ.locV (.val .uint) .here = τ.env.1 := rfl
  have e2 : Tm.denote τ (.app2 .find (.app0 .storage) (.app0 (.root "total" rfl))) =
      some (totalOf τ.storage) := congrArg some (word_eq_getD _ _)
  simp only [e1, e2, a1, a2, a3, a4, a5, a6, a7, a8, u1, u2, u3, u4, and_self, if_true,
    Option.bind_some, Option.some.injEq]
  exact ⟨decide_eq_true hx, decide_eq_true (by unfold stored at ht; omega)⟩

/-- What `ensures` says of the storage `st` at entry and `τ`'s at exit. -/
theorem drain_ensures (τ : State Draining [.val .uint]) (nt : Ledger) (st : Storage Draining)
    (hx : τ.env.1.1 ≤ 1000)
    (ht : stored st + (τ.env.1.1 * (τ.env.1.1 + 1)).tdiv 2 ≤
      115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h : holds (τ.withOlds [] nt st) (Drain.ensures ())) :
    stored τ.storage = stored st + (τ.env.1.1 * (τ.env.1.1 + 1)).tdiv 2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := tri_range (uint_nonneg τ.env.1) hx
  have t0 : 0 ≤ stored st := uint_nonneg _
  dsimp only [Drain, DrainWhere] at h
  revert h
  sol_close_eval
  have u1 := CloseS.uintOf_val ⟨a1, a2⟩
  have u2 := CloseS.uintOf_val ⟨a3, a4⟩
  have u3 := CloseS.uintOf_val ⟨a5, a6⟩
  have e1 : (τ.withOlds [] nt st).locV (.val .uint) (.there (.there .here)) = τ.env.1 := rfl
  have e2 : Tm.denote (τ.withOlds [] nt st)
      (.app2 .find (.app0 .storage) (.app0 (.root "total" rfl))) =
      some (totalOf τ.storage) := congrArg some (word_eq_getD _ _)
  have e3 : Tm.denote (τ.withOlds [] nt st)
      (.app2 .find (.pvS (.there .here)) (.app0 (.root "total" rfl))) =
      some (totalOf st) := congrArg some (word_eq_getD _ _)
  have r : 0 ≤ stored st + (τ.env.1.1 * (τ.env.1.1 + 1)).tdiv 2 ∧
      stored st + (τ.env.1.1 * (τ.env.1.1 + 1)).tdiv 2 <
        115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
    omega
  have u4 := CloseS.uintOf_val r
  simp only [e1, e2, e3, a1, a2, a3, a4, a5, a6, u1, u2, u3, and_self, if_true,
    Option.bind_some, if_pos r, Option.some.injEq]
  intro h
  exact (congrArg Subtype.val h).trans u4

/-- **Strictly**: `drain(x);` runs to `.ok`, 1024 frames deep, from every state
where `x` is at most 1000 and the sum fits, and `total` grows by
`x * (x + 1) / 2`. -/
theorem drain_runs (σ : State Draining [.val .uint]) (hx : σ.env.1.1 ≤ 1000)
    (ht : stored σ.storage + (σ.env.1.1 * (σ.env.1.1 + 1)).tdiv 2 ≤
      115792089237316195423570985008687907853269984665640564039457584007913129639935) :
    ∃ o, Stmt.run σ (.callRec "drain" recDepth drainArgs .none (Drain.callBody recDepth ())) =
        .ok o ∧
      stored o.st.storage = stored σ.storage + (σ.env.1.1 * (σ.env.1.1 + 1)).tdiv 2 := by
  have hr : holds (σ.withEnv (show TEnv Draining σ.H [.val .uint] from (σ.env.1, ())))
      (Drain.requires ()) := drain_requires _ hx ht
  have hc := drain_measured.contract () recDepth drain_weight
  obtain ⟨b, hb, he, h⟩ := (recursive_decreases _ _ _ Drain).1 (.inr ⟨_, drain_measured⟩) ()
    recDepth _ _ "drain" drainArgs .none σ _ rfl hr (drain_weight _ hr).2
  refine ⟨_, h, ?_⟩
  -- the body leaves its parameter as the call set it
  have hq : (State.drop (Drain.callBody recDepth () ()).ext b.st).env.1 = σ.env.1 :=
    eq_of_heq ((Prog.run_frame _ hc.2.1 0 hb).2 (.val .uint) .here (Nat.zero_le _) fun hw =>
      absurd (List.all_eq_true.1 hc.2.2 _ hw) (by decide))
  have := drain_ensures _ _ _ (by rw [hq]; exact hx) (by rw [hq]; exact ht) he
  rw [hq] at this
  exact this

/-- `total` at its largest value, and `x` 1. -/
def full : State Draining [.val .uint] :=
  (State.ofStorage (((Storage.init Draining).write (SRef.ofRoot "total" (T := .prim .uint) rfl)
    (.prim ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935,
      by decide⟩)).getD (Storage.init Draining))).push (t := .val .uint)
    (⟨1, rfl⟩ : PrimTy.uint.Denote)

example : stored full.storage = 2 ^ 256 - 1 := by decide +kernel

/-- **Control**: without the overflow condition the call reverts, at every
depth but 0: `1 <= 1000`, and `total += 1` overflows. -/
theorem full_reverts (D : Nat) : Stmt.run full (.callRec "drain" (D + 1) drainArgs .none
    (Drain.callBody (D + 1) ())) = .error .revert := by
  with_unfolding_all rfl

/-- So `drain` with the bound on `n` alone has neither frame obligation. -/
theorem drain_unfit_refused : ¬ (DrainWhere cdlIn![uint n]{ n <= 1000 }).Decreases ∧
    ∀ μ, ¬ (DrainWhere cdlIn![uint n]{ n <= 1000 }).Measured μ := by
  refine (recursive_decreases _ _ _ _).2 ⟨(), full, rfl, fun D h => ?_⟩
  obtain ⟨o, ho, _⟩ := h (Γ := []) .none
  cases D with
  | zero => cases ho
  | succ D =>
    have hr : Prog.run full ((DrainWhere cdlIn![uint n]{ n <= 1000 }).callBody (D + 1) () ()) =
        .error .revert := by with_unfolding_all rfl
    cases hr.symm.trans ho

/-- info: 'Solidity.Examples.TotalRecursion.StorageEffect.drain_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_total
/-- info: 'Solidity.Examples.TotalRecursion.StorageEffect.drain_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_runs
/-- info: 'Solidity.Examples.TotalRecursion.StorageEffect.full_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_reverts
/-- info: 'Solidity.Examples.TotalRecursion.StorageEffect.drain_unfit_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms drain_unfit_refused

end Solidity.Examples.TotalRecursion.StorageEffect
