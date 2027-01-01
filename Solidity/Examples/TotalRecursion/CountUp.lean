import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames
import Solidity.Calculus.Sum.Spec
import Solidity.Theory.GovernanceLeaves.Snapshots

/-!
# A recursion measured by the distance between its arguments

`climb(lo, hi)` raises `lo` to `hi` and adds 1 to `steps` at each level: no
argument decreases, `hi - lo` does.

* **The measure** is a program expression, and `hi - lo` is checked: it has no
  value where `lo > hi` (`gap_undefined`), so `climb` measured by it, under
  a `requires` that allows such a call, is refused (`gap_refused`).  `Climb` is measured
  by `hi > lo ? hi - lo : 0`, which reads 0 there (`dist_eval`).  This is
  harmless: a frame entered at `lo >= hi` calls nothing (`climb_idle`), and a
  frame's own call has `lo <= hi` again (`next_fits`).
* **The run**: the call returns and `steps` grows by `hi - lo` where `lo <= hi`,
  by 0 otherwise (`climb_total` at the diamond, `climb_runs` over runs).  This is
  proved where `steps + (hi - lo)` fits in a `uint` and the call has more frames
  than the distance (1024 in a source program).  Nothing else changes (`climb_keeps`).
* **Control**: `chase` raises `hi` too, and is refused (`chase_refused`).
-/

namespace Solidity.Examples.TotalRecursion.CountUp

open Solidity.TotalRecursion
open Solidity.PrimTy (uint_nonneg)
open Solidity.MappingSum (readWord)

/-- `climb` closes the distance of its arguments, `chase` keeps it. -/
def Climbing : Contract := contract!{
  uint steps;
  uint kept;
  mapping(uint => uint) marks;
  function climb(uint lo, uint hi) {
    if (lo >= hi) { return; }
    steps += 1;
    climb(lo + 1, hi);
  }
  function chase(uint lo, uint hi) {
    if (lo >= hi) { return; }
    steps += 1;
    chase(lo + 1, hi + 1);
  }
}

local instance : InContract := ⟨Climbing⟩

open scoped Scoped

/-- `2 ^ 256`, as the closer writes it. -/
local notation "W" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)

/-- `climb(3, 7);` -/
def climbCall := sol{ climb(3, 7); }

/-- The parameters `lo` and `hi`, the last innermost. -/
abbrev Ps : Ctx := [.val .uint, .val .uint]
abbrev lo : Val Climbing Ps .uint := .simple (.local (.there .here))
abbrev hi : Val Climbing Ps .uint := .simple (.local .here)
/-- `hi - lo`, checked. -/
abbrev gap : Val Climbing Ps .uint := .binop .sub rfl rfl hi lo
/-- `hi > lo ? hi - lo : 0` -/
abbrev dist : Val Climbing Ps .uint :=
  .ternary (.binop .gt rfl rfl hi lo) gap (.simple (.lit 0 rfl))
/-- `lo + 1`, checked: the argument of the recursive call. -/
abbrev next : Val Climbing Ps .uint := .binop .add rfl rfl lo (.simple (.lit 1 rfl))

/-- `climb`, `measured_by m`. -/
def ClimbBy (m : Val Climbing Ps .uint) : RecGroup Climbing Unit 1 where
  ps _ := [.val .uint, .val .uint]
  rs _ := []
  body _ := rec_frame% climbCall "climb" ["climb" ↦ ()]
  requires _ := cdlIn![uint lo, uint hi]{
    lo <= hi → steps <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - (hi - lo) }
  ensures _ := cdlIn![uint lo, uint hi, old, oldNet]{
    (lo <= hi → find(storage, steps) = find(old, steps) + (hi - lo)) ∧
    (lo > hi → find(storage, steps) = find(old, steps)) }
  measure _ := .cons m .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- `climb`, measured by the distance. -/
def Climb : RecGroup Climbing Unit 1 := ClimbBy dist

/-- The frame of `climb`: its call is made past the guard, at `next`. -/
example (d : Unit → Nat) (t : (j : Unit) → Unit → Climb.Body j) : Climb.body () d t =
    .cons (.block (.cons (.ite (.binop .ge rfl rfl lo hi) .nil
      (.cons (.opAssign .add rfl rfl (.root "steps" rfl) (.simple (.lit 1 rfl)))
        (.cons (.declLocal .uint (.fresh "se" 3) (some next))
          (.cons (.callRec "climb" (d ())
            ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here))).snoc
              .uint (.fresh "se" 2) (.simple (.local (.there .here)))) .none (t ())) .nil)))) .nil)) .nil := rfl

/-! ## The measure where `lo > hi` -/

/-- **`hi - lo` has no value where `lo > hi`**: it reverts. -/
theorem gap_undefined (σ : State Climbing Ps) (h : σ.env.1.1 < σ.env.2.1.1) :
    gap.evalT σ = .error .revert := by
  show TRes.ofOpt (PrimTy.uint.ofInt? (σ.env.1.1 - σ.env.2.1.1)) = _
  rw [CloseS.ofInt?_uint, if_neg (by omega)]; rfl

/-- So `climb` measured by `hi - lo` has neither obligation: `requires` allows
`climb(1, 0)`. -/
theorem gap_refused : ¬ (ClimbBy gap).Decreases ∧ ∀ μ, ¬ (ClimbBy gap).Measured μ := by
  have h : ¬ (ClimbBy gap).Defined := fun h => by
    obtain ⟨v, hv, _⟩ := h () (((State.init Climbing).push (t := .val .uint)
      ⟨1, rfl⟩).push (t := .val .uint) ⟨0, rfl⟩)
      (by with_unfolding_all exact fun h => by cases h)
    change (gap.evalT _ >>= fun x => pure (x.1.toNat, ())) = _ at hv
    rw [gap_undefined _ (by decide)] at hv; cases hv
  exact ⟨fun h' => h h'.defined, fun _ h' => h h'.defined⟩

/-- **How the measure is read**: `hi - lo` where `lo <= hi`, and 0 otherwise. -/
theorem dist_eval (σ : State Climbing Ps) :
    LoopMetrics.eval σ (.cons dist .nil) = .ok ((σ.env.1.1 - σ.env.2.1.1).toNat, ()) := by
  have b1 := uint_bounds σ.env.1; have b2 := uint_bounds σ.env.2.1
  have e : dist.evalT σ = if decide (σ.env.1.1 > σ.env.2.1.1) then
      TRes.ofOpt (PrimTy.uint.ofInt? (σ.env.1.1 - σ.env.2.1.1)) else .ok ⟨0, rfl⟩ := rfl
  show (dist.evalT σ >>= fun x => pure (x.1.toNat, ())) = _
  by_cases h : σ.env.1.1 > σ.env.2.1.1
  · have r : 0 ≤ σ.env.1.1 - σ.env.2.1.1 ∧ σ.env.1.1 - σ.env.2.1.1 < Semantics.uintBound := by
      unfold Semantics.uintBound; omega
    rw [e, if_pos (decide_eq_true h), CloseS.ofInt?_uint, if_pos r]
    show Except.ok ((CloseS.uintOf _).val.toNat, ()) = _
    rw [CloseS.uintOf_val r]
  · rw [e, if_neg (by simpa using h), Int.toNat_of_nonpos (by omega)]; rfl

theorem climb_rank (σ : State Climbing Ps) :
    Climb.rank () σ = ((σ.env.1.1 - σ.env.2.1.1).toNat, ()) :=
  LoopMetrics.rank_of_eval _ σ (dist_eval σ)

/-- **The reading 0 is harmless**: a frame entered at `lo >= hi` returns with the
storage it was entered with, whatever the frame below: it calls nothing. -/
theorem climb_idle (d : Unit → Nat) (t : (j : Unit) → Unit → Climb.Body j)
    (σ : State Climbing Ps) (h : σ.env.1.1 ≤ σ.env.2.1.1) :
    ∃ o, Prog.run σ (Climb.body () d t) = .ok o ∧ o.st.storage = σ.storage := by
  have hc : (Val.binop .ge rfl rfl lo hi : Val Climbing Ps .bool).evalT σ = .ok true :=
    congrArg Except.ok (decide_eq_true h)
  refine ⟨⟨σ, List.prefix_refl _⟩, ?_, rfl⟩
  show TRun.seq (TRun.block _ (TRun.seq (TRun.ite _ _ _ _ _) _)) _ σ = _
  simp only [TRun.seq, TRun.block, TRun.ite, hc]
  rfl

/-- **`lo + 1` does not overflow at the recursive call**, which is made at
`lo < hi`, and is at most `hi`. -/
theorem next_fits (σ : State Climbing Ps) (h : σ.env.2.1.1 < σ.env.1.1) :
    ∃ v, next.evalT σ = .ok v ∧ v.1 = σ.env.2.1.1 + 1 ∧ v.1 ≤ σ.env.1.1 := by
  have b1 := uint_bounds σ.env.1; have b2 := uint_bounds σ.env.2.1
  have r : 0 ≤ σ.env.2.1.1 + 1 ∧ σ.env.2.1.1 + 1 < Semantics.uintBound := by
    unfold Semantics.uintBound; omega
  refine ⟨CloseS.uintOf (σ.env.2.1.1 + 1), ?_, CloseS.uintOf_val r, ?_⟩
  · show TRes.ofOpt (PrimTy.uint.ofInt? (σ.env.2.1.1 + 1)) = _
    rw [CloseS.ofInt?_uint, if_pos r]; rfl
  · rw [CloseS.uintOf_val r]; omega

/-! ## The frame obligation -/

/-- A leaf of a frame at its call: evaluated at `σ`, `n` for `lo` and `m` for
`hi`, `k` the measure at entry, `steps` with room for `m - n`. -/
macro "climb_leaf " σ:ident n:ident m:ident k:ident hr:ident lt:ident hk:ident hs:ident s0:ident :
    tactic => `(tactic| (
  at_literals sol_symex
  show Fml.Valid _
  sol_close_unwrap_th
  intro $σ:ident
  sol_close_eval
  sol_close_landed
  intro $n:ident h0 h1 $m:ident m0 m1 hb $k:ident k0 k1 hk $hr:ident _ _ _ hlt
  have $lt:ident : $n < $m := by omega
  have r1 : 0 ≤ $m - $n ∧ $m - $n < W := by omega
  have $hs:ident := ((hb (by omega)).1 r1.1 r1.2).1 (by omega) (by omega)
  simp only [decide_eq_true $lt, cond_true, if_pos r1, Option.some.injEq] at hk
  have $hk:ident : $m - $n = $k := (CloseS.uintOf_val r1).symm.trans (congrArg Subtype.val hk)
  have $s0:ident := uint_nonneg ((($σ).storage.find
    (SRef.ofRoot "steps" (T := .prim .uint) rfl)).getD (.prim PrimTy.uint.dflt)).view
  clear hb hk hlt))

/-- `climb(lo + 1, hi)` is one step nearer, with room for the rest in `steps`. -/
theorem climb_measured : Climb.Measured fun _ => .nonpayable where
  defined _ σ _ := ⟨_, dist_eval σ, inBox_words σ _ (dist_eval σ)⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Climb, ClimbBy, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "hi", .user "lo"]
      at_literals sol_symex_rec
      case h₁.h₁ | h₁.h₂ => sol_close
      case h₂ =>
        rec_contract ih
        case pre =>
          climb_leaf σ n m k hr lt hk hs s0
          refine ⟨fun p0 p1 st' _ hf _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ =>
            ⟨fun _ => ⟨fun _ _ => ⟨fun _ _ => ?_, by omega⟩, by omega⟩, fun h => ?_⟩,
            by omega⟩, by omega⟩
          · simp only [hf, Option.getD_some, SVal.view_prim]
            rw [CloseS.uintOf_val ⟨p0, p1⟩]; omega
          · by_cases h2 : n + 1 < m
            · have r2 : 0 ≤ m - (n + 1) ∧ m - (n + 1) < W := by omega
              refine h _ r2.1 r2.2 ?_ (by omega)
              simp only [decide_eq_true h2, cond_true, if_pos r2, Option.some.injEq]
              exact Subtype.ext (CloseS.uintOf_val r2)
            · refine h 0 (by decide) (by decide) ?_ (by omega)
              simp only [decide_eq_false h2, cond_false]
        case post =>
          climb_leaf σ n m k hr lt hk hs s0
          refine ⟨fun p0 p1 st' _ hf _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ st _ _ _ _ he _
            _ _ _ _ _ => ?_, by omega⟩, by omega⟩
          simp only [hf, Option.getD_some, SVal.view_prim] at he
          rw [CloseS.uintOf_val ⟨p0, p1⟩] at he
          have he := ((he (by omega)).1 (by omega) (by omega)).1 (by omega) (by omega)
          exact ⟨fun _ => ⟨fun _ _ => ⟨fun _ _ => by omega, by omega⟩, by omega⟩, by omega⟩
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]; rfl
  unbounded _ d s t h := by
    dsimp only [Climb, ClimbBy] at h ⊢
    unbounded h

/-! ## The call -/

/-- The source's call runs the group's body, `D` frames deep. -/
theorem climb_callBody (D : Nat) : Climb.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Climb.body () (fun _ => n) (fun _ => t)) D := rfl

example : climbCall = .cons (.callRec "climb" recDepth
    ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl))).snoc .uint (.fresh "se" 2)
      (.simple (.lit 7 rfl))) .none (Climb.callBody recDepth ())) .nil := by
  rw [climb_callBody]; rfl

/-- The state variable `steps`. -/
abbrev stepsRef : SRef Climbing (.prim .uint) := .ofRoot "steps" rfl

/-- `steps`, as the closer reads it. -/
theorem steps_read {Γ : Ctx} (τ : State Climbing Γ) : ∃ s : PrimTy.uint.Denote,
    Tm.denote τ (.app2 .find (.app0 .storage) (.app0 (.root "steps" rfl))) = some s ∧
      s.1 = readWord τ.storage stepsRef := by
  refine ⟨_, congrArg some (GovernanceLeaves.word_eq_getD τ.storage stepsRef), ?_⟩
  unfold readWord
  rcases τ.storage.find stepsRef with _ | ⟨⟨_⟩⟩ <;> rfl

/-- `requires`, on the integers it reads. -/
theorem requires_iff (τ : State Climbing Ps) : holds τ (Climb.requires ()) ↔
    (τ.env.2.1.1 ≤ τ.env.1.1 → readWord τ.storage stepsRef + (τ.env.1.1 - τ.env.2.1.1) < W) := by
  obtain ⟨s, hs, e⟩ := steps_read τ
  have b0 := uint_bounds s
  have b1 := uint_bounds τ.env.1; have b2 := uint_bounds τ.env.2.1
  rw [← e]
  dsimp only [Climb, ClimbBy]
  sol_close_eval
  have e1 : τ.locV (.val .uint) .here = τ.env.1 := rfl
  have e2 : τ.locV (.val .uint) (.there .here) = τ.env.2.1 := rfl
  rw [hs, e1, e2, decide_eq_true_eq]
  refine imp_congr_right fun h => ?_
  have r1 : 0 ≤ τ.env.1.1 - τ.env.2.1.1 ∧ τ.env.1.1 - τ.env.2.1.1 < W := by omega
  simp only [if_pos r1, Option.bind_some, CloseS.uintOf_val r1]
  rw [if_pos (by omega), Option.bind_some, CloseS.uintOf_val (show _ ∧ _ < W by omega)]
  refine Iff.trans ⟨fun h => of_decide_eq_true (Option.some.inj h), fun h => congrArg some
    (decide_eq_true h)⟩ ?_
  omega

/-- `ensures` at a state `τ` past a call entered with the storage `st`. -/
theorem ensures_reads (τ : State Climbing Ps) (nt : Ledger) (st : Storage Climbing)
    (hr : τ.env.2.1.1 ≤ τ.env.1.1 → readWord st stepsRef + (τ.env.1.1 - τ.env.2.1.1) < W)
    (h : holds (τ.withOlds [] nt st) (Climb.ensures ())) :
    readWord τ.storage stepsRef = readWord st stepsRef +
      (if τ.env.2.1.1 ≤ τ.env.1.1 then τ.env.1.1 - τ.env.2.1.1 else 0) := by
  obtain ⟨s, hs, e⟩ := steps_read (τ.withOlds [] nt st)
  obtain ⟨s', hs', e'⟩ := steps_read (τ.withStorage st)
  change s.1 = readWord τ.storage stepsRef at e
  change s'.1 = readWord st stepsRef at e'
  replace hs' : Tm.denote (τ.withOlds [] nt st)
    (.app2 .find (.pvS (.there .here)) (.app0 (.root "steps" rfl))) = some s' := hs'
  have b0 := uint_bounds s'
  have b1 := uint_bounds τ.env.1; have b2 := uint_bounds τ.env.2.1
  rw [← e'] at hr
  rw [← e, ← e']
  revert h; dsimp only [Climb, ClimbBy]; sol_close_eval
  have e1 : (τ.withOlds [] nt st).locV (.val .uint) (.there (.there .here)) = τ.env.1 := rfl
  have e2 : (τ.withOlds [] nt st).locV (.val .uint) (.there (.there (.there .here))) =
    τ.env.2.1 := rfl
  simp only [hs, hs', e1, e2]
  intro h1 h2
  by_cases h : τ.env.2.1.1 ≤ τ.env.1.1
  · have r1 : 0 ≤ τ.env.1.1 - τ.env.2.1.1 ∧ τ.env.1.1 - τ.env.2.1.1 < W := by omega
    have r2 : 0 ≤ s'.1 + (τ.env.1.1 - τ.env.2.1.1) ∧
      s'.1 + (τ.env.1.1 - τ.env.2.1.1) < W := by omega
    replace h1 := h1 (decide_eq_true h)
    simp only [if_pos r1, Option.bind_some, CloseS.uintOf_val r1, if_pos r2, Option.some.injEq] at h1
    rw [if_pos h, h1, CloseS.uintOf_val r2]
  · rw [if_neg h, Option.some.inj (h2 (decide_eq_true (by omega))), Int.add_zero]

/-- `requires`, and a distance a call of `recDepth` frames can close. -/
abbrev near : Fml Climbing [.val .uint, .val .uint] := cdlIn![uint lo, uint hi]{
  lo <= hi → hi - lo <= 1023 ∧ steps <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - (hi - lo) }

theorem near_weight (σ : State Climbing Ps) (h : holds σ near) :
    holds σ (Climb.requires ()) ∧ weight Climb.bound (Climb.rank () σ) < recDepth := by
  have b1 := uint_bounds σ.env.1; have b2 := uint_bounds σ.env.2.1
  refine ⟨fun hle => (h hle).2, ?_⟩
  rw [climb_rank]
  show (σ.env.1.1 - σ.env.2.1.1).toNat * 1 + 0 < 1024
  by_cases hle : σ.env.2.1.1 ≤ σ.env.1.1
  · have h := (h (congrArg some (decide_eq_true hle))).1
    revert h
    sol_close_eval
    have r1 : 0 ≤ (σ.locV (.val .uint) .here).1 - (σ.locV (.val .uint) (.there .here)).1 ∧
      (σ.locV (.val .uint) .here).1 - (σ.locV (.val .uint) (.there .here)).1 < W := by
        show 0 ≤ σ.env.1.1 - σ.env.2.1.1 ∧ σ.env.1.1 - σ.env.2.1.1 < W
        omega
    simp only [if_pos r1, Option.bind_some, CloseS.uintOf_val r1, Option.some.injEq]
    exact fun h => by have : σ.env.1.1 - σ.env.2.1.1 ≤ 1023 := of_decide_eq_true h; omega
  · omega

/-- The diamond of `climb(x, y);`, by the total contract, `s` the `steps` it is
called with (`climb_runs`: the run is `.ok`). -/
theorem climb_total : ⊨ᶠ dl!{
    (x <= y → y - x <= 1023 ∧ steps <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - (y - x)) →
    s == steps → ⟨ climb(x, y); ⟩
      ((x <= y → find(storage, steps) = s + (y - x)) ∧ (x > y → find(storage, steps) = s)) } := by
  have h := climb_measured.contract () recDepth near_weight
  rw [climb_callBody] at h
  dsimp only [near] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- **Strictly, at any depth `D`**: a call of `climb` in any context, its
arguments `lo` and `hi`, runs to `.ok` where the distance is below `D` and
`steps + (hi - lo)` fits, and `steps` grows by `hi - lo` where `lo <= hi` and by
0 otherwise. -/
theorem climb_runs {Γ : Ctx} (σ : State Climbing Γ) (args : Args Climbing Γ Ps)
    (a : TEnv Climbing σ.H Ps) (ha : args.evalT σ = .ok a) (D : Nat)
    (hD : (a.1.1 - a.2.1.1).toNat < D)
    (hs : a.2.1.1 ≤ a.1.1 → readWord σ.storage stepsRef + (a.1.1 - a.2.1.1) < W) :
    ∃ o, Stmt.run σ (.callRec "climb" D args .none (Climb.callBody D ())) = .ok o ∧
      readWord o.st.storage stepsRef = readWord σ.storage stepsRef +
        (if a.2.1.1 ≤ a.1.1 then a.1.1 - a.2.1.1 else 0) := by
  have hc := climb_measured.contract () D (req := .not .tt) fun _ h => (h trivial).elim
  obtain ⟨b, hb, he, h⟩ := (recursive_decreases _ _ _ Climb).1 (.inr ⟨_, climb_measured⟩) () D
    _ _ "climb" args .none σ a ha ((requires_iff (σ.withEnv a)).2 hs) (by
      rw [climb_rank]
      show (a.1.1 - a.2.1.1).toNat * 1 + 0 < D
      omega)
  refine ⟨_, h, ?_⟩
  -- the body leaves its parameters as the call set them
  have hq := (Prog.run_frame _ hc.2.1 0 hb).2
  have hw (i : Idx Ps (.val .uint)) :
      TEnv.get i (State.drop (Climb.callBody D () ()).ext b.st).env = TEnv.get i a :=
        eq_of_heq (hq _ i (Nat.zero_le _) fun hw =>
        absurd (List.all_eq_true.1 hc.2.2 _ hw) (by simp [Climb, ClimbBy]))
  have := ensures_reads (State.drop (Climb.callBody D () ()).ext b.st) σ.net σ.storage
  rw [show (State.drop (Climb.callBody D () ()).ext b.st).env.1 = a.1 from hw .here,
    show (State.drop (Climb.callBody D () ()).ext b.st).env.2.1 = a.2.1 from hw (.there .here)] at this
  exact this hs he

/-! ## Nothing else changes -/

/-- A body of `climb` writes no root but `steps`. -/
theorem climb_writes (D : Nat) :
    ∃ L, Prog.storeAt (Climb.callBody D () ()) = some L ∧ ∀ r ∈ L, r = "steps" := by
  refine RecGroup.unroll_induct (F := Climb) (base := fun _ => Prog.recBase)
    (base' := fun _ => Prog.recBase) (D := D)
    (fun _ _ b _ => ∃ L, Prog.storeAt b = some L ∧ ∀ r ∈ L, r = "steps")
    (fun _ => ⟨[], rfl, nofun⟩) (fun _ h => h) (fun _ _ d t _ ih => ?_) ()
  obtain ⟨L, hL, h⟩ := ih ()
  have e : Prog.storeAt (Climb.body () d t) = Locs.union (Locs.union (Locs.union (some [])
      (Locs.union (some ["steps"]) (Locs.union (some []) (Locs.union (Prog.storeAt (t () ()))
        (some []))))) (some [])) (some []) := rfl
  rw [e, hL]
  refine ⟨_, rfl, fun r hr => ?_⟩
  simp only [List.nil_append, List.append_nil, List.filter_nil, List.mem_append, List.mem_filter,
    List.mem_singleton] at hr
  exact hr.1.elim id fun hr => h _ hr.1.1

/-- Any argument may be read by a function that may write. -/
theorem args_nonpayable {Γ ps : Ctx} (args : Args Climbing Γ ps) :
    args.readsIn .nonpayable = true := by
  induction args with
  | nil => rfl
  | _ as _ _ _ ih => show (as.readsIn .nonpayable && true) = true; rw [ih]; rfl

/-- **Other state is unchanged**: a call of `climb` that returns leaves every
storage path outside `steps`, the ledger, the balance, the transaction, the
memory and the caller's locals as they were. -/
theorem climb_keeps {Γ : Ctx} (σ : State Climbing Γ) (args : Args Climbing Γ Ps) (D : Nat)
    {o : Out Climbing σ.H Γ}
    (h : Stmt.run σ (.callRec "climb" D args .none (Climb.callBody D ())) = .ok o) :
    (∀ {T : Ty} (r : SRef Climbing T), r.root ≠ "steps" → o.st.storage.find r = σ.storage.find r) ∧
    o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance ∧ o.st.tx = σ.tx ∧ o.st.H = σ.H ∧
    HEq o.st.heap σ.heap ∧
    ∀ (t : LTy) (i : Idx Γ t), HEq (TEnv.get i o.st.env) (TEnv.get i σ.env) := by
  have hc := climb_measured.contract () D (req := .not .tt) fun _ h => (h trivial).elim
  obtain ⟨L, hL, hr⟩ := climb_writes D
  have hk := Stmt.run_keeps _ h
  rw [show Stmt.storeAt (.callRec "climb" D args .none (Climb.callBody D ()) : Stmt Climbing Γ Γ) =
    some L from hL] at hk
  have hf := Stmt.run_frame (μ := .nonpayable) (.callRec "climb" D args .none (Climb.callBody D ()))
    (show (args.readsIn .nonpayable && true &&
      Prog.within .nonpayable (Climb.callBody D () ())) = true by
        rw [hc.2.1, args_nonpayable]; rfl) 0 h
  exact ⟨fun r hn => hk.1.find_eq fun hm => hn (hr _ hm), hk.2.1, hk.2.2, hf.1.tx, hf.1.H, hf.1.heap,
    fun t i => hf.2 t i (Nat.zero_le _) (by simp [Stmt.writesAt, CallRet.writesAt])⟩

/-! ## Control: the distance kept -/

/-- `chase(1, 2);` -/
def chaseCall := sol{ chase(1, 2); }

/-- `chase`, `measured_by m`, for any `m` and any contract. -/
def Chase {k : Nat} (m : LoopMetrics Climbing Ps k) (b : LoopMetrics.NatTuple k)
    (req : Fml Climbing Ps) (ens : Fml Climbing (Olds ++ Ps)) : RecGroup Climbing Unit k where
  ps _ := [.val .uint, .val .uint]
  rs _ := []
  body _ := rec_frame% chaseCall "chase" ["chase" ↦ ()]
  requires _ := req
  ensures _ := ens
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

variable {k : Nat} (m : LoopMetrics Climbing Ps k) (b : LoopMetrics.NatTuple k)
  (req : Fml Climbing Ps) (ens : Fml Climbing (Olds ++ Ps))

/-- The source's call runs the group's body, `recDepth` frames deep. -/
example : chaseCall = .cons (.callRec "chase" recDepth
    ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl))).snoc .uint (.fresh "se" 2)
      (.simple (.lit 2 rfl))) .none ((Chase m b req ens).callBody recDepth ())) .nil := by
  have h (D : Nat) : (Chase m b req ens).callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => (Chase m b req ens).body () (fun _ => n) (fun _ => t)) D := rfl
  rw [h]; rfl

/-- Entered at `lo < hi`, `chase` returns at no depth. -/
theorem chase_never (D : Nat) :
    RecContract (ps := [.val .uint, .val .uint]) (rs := []) .nonpayable
      ((Chase m b req ens).callBody D () ()) cdlIn![uint lo, uint hi]{ lo < hi } (.not .tt) .box := by
  change RecContract (ps := [.val .uint, .val .uint]) (rs := []) .nonpayable
    (recUnroll Prog.recBase
      (fun n (t : Unit → Prog Climbing [.val .uint, .val .uint] [.val .uint, .val .uint]) =>
        (Chase m b req ens).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Chase]
  refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "hi", .user "lo"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]; rfl

/-- **Refused**: whatever its `ensures` and measure (`dist` among them), `chase` has
neither obligation if its `requires` allows one call with `lo < hi`. -/
theorem chase_refused (σ : State Climbing Ps) (hr : holds σ req) (h : σ.env.2.1.1 < σ.env.1.1) :
    ¬ (Chase m b req ens).Decreases ∧ ∀ μ, ¬ (Chase m b req ens).Measured μ :=
  (Chase m b req ens).refused (i := ()) (Γ := []) .none σ hr
    (req := cdlIn![uint lo, uint hi]{ lo < hi })
    (congrArg some (decide_eq_true h)) (chase_never m b req ens)

/-- `chase` with `climb`'s contract and measure is refused. -/
theorem chase_dist_refused :
    ¬ (Chase (.cons dist .nil) (words 1) (Climb.requires ()) (Climb.ensures ())).Decreases ∧
    ∀ μ, ¬ (Chase (.cons dist .nil) (words 1) (Climb.requires ()) (Climb.ensures ())).Measured μ :=
  chase_refused _ _ _ _ (((State.init Climbing).push (t := .val .uint) ⟨1, rfl⟩).push
    (t := .val .uint) ⟨2, rfl⟩)
    ((requires_iff _).2 fun _ => by decide +kernel) (by decide)

/-- info: 'Solidity.Examples.TotalRecursion.CountUp.gap_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gap_refused
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.climb_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms climb_idle
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.next_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next_fits
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.climb_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms climb_measured
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.climb_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms climb_total
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.climb_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms climb_runs
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.climb_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms climb_keeps
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.chase_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chase_refused
/-- info: 'Solidity.Examples.TotalRecursion.CountUp.chase_dist_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chase_dist_refused

end Solidity.Examples.TotalRecursion.CountUp
