import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Loops.LoopRun

/-!
# `taclets/Loops.sol` refuted past `sol_refute`'s fuel

Three obligations false in the model that `sol_refute` cannot certify, its
loops being run at most `loopFuel` iterations (`Tools/Counterexample.lean`).
Each is refuted the way `sol_refute` refutes (`Proves.not_of_not_valid`, at
`Cand.tstate` of the default storage), the loop run by hand
(`Taclets/Loops/LoopRun.lean`):

* `unprovableVariantUnreachableBreak`: the loop's step returns its own state
  (`if (n != n) break;` never breaks), so the run diverges, which the diamond
  refuses.
* `invariantDiamondBreakOutsideInvariant` and its `for` twin, at
  `n = 2^256 - 1`: the loop counts `i` up to `n - 1 = 2^256 - 2`
  (`TLoop.run_of_steps`, one step lemma for every `i = k < 2^256 - 2`), where
  `i + 1 == n` sets `i = n + 1`, which overflows: a revert in the model
  (`TRes.ofOpt none`; solc raises `Panic(0x11)`), which the diamond refuses
  as it refuses any failure.
-/

open Solidity Solidity.Tools Solidity.Taclets.LoopRun
open scoped Scoped

namespace Solidity.Taclets.Loops.Long

/-- The default storage's state: `sol_refute`'s start (`refuteLong`). -/
def σ0 : State Solkey.Taclets.Loops [] :=
  ({ st := Storage.init Solkey.Taclets.Loops, args := [] } : Cand Solkey.Taclets.Loops).tstate _

/-- `n = 2^256 - 1`. -/
def nMax : PrimTy.uint.Denote :=
  PrimTy.ofIntD .uint 115792089237316195423570985008687907853269984665640564039457584007913129639935

theorem nMax_val :
    nMax.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 := rfl

/-- The loop's locals: `brk1`, `i`, `n`. -/
abbrev Γ3 : Ctx := [.val .bool, .val .uint, .val .uint]

/-- The loop's head with `i = v`, not broken. -/
abbrev st3 (s : State Solkey.Taclets.Loops []) (v : PrimTy.uint.Denote) :
    State Solkey.Taclets.Loops Γ3 :=
  ((s.push (t := .val .uint) nMax).push (t := .val .uint) v).push (t := .val .bool) false

/-- The head of the `k`-th iteration. -/
abbrev head (s : State Solkey.Taclets.Loops []) (k : Nat) : Out Solkey.Taclets.Loops s.H Γ3 :=
  ⟨st3 s (uintD k), List.prefix_refl _⟩

/-! One iteration at `i = v` with `v + 1 < n`: what each statement does, the
value `v` left abstract so that the kernel never evaluates it. -/

section
variable (s : State Solkey.Taclets.Loops []) (v w : PrimTy.uint.Denote)

/-- `!brk1 && i < n` holds. -/
theorem cond_holds
    (hv : v.1 + 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    {h₁ h₂ h₃ hq₁ hq₂ hq₃} :
    Val.evalT (st3 s v) (.binop (p := .bool) (q := .bool) .and h₁ hq₁
      (.unop (p := .bool) (q := .bool) .not h₂ hq₂ (.simple (.local Idx.here)))
      (.binop (p := .uint) (q := .bool) .lt h₃ hq₃ (.simple (.local Idx.here.there))
        (.simple (.local Idx.here.there.there)))) =
      .ok (show PrimTy.bool.Denote from true) := by
  have hlt : v.1 < nMax.1 := by rw [nMax_val]; omega
  simp only [Val.evalT, Simple.evalT, BinOp.evalT, BinOp.evalNum, BinOp.evalBool, UnOp.evalT,
    BinOp.shortT, TEnv.get, State.push, bind, Except.bind, TRes.ofOpt, boolT,
    Bool.not_false, hlt, decide_true, ite_true, Bool.and_self]

/-- `if (i + 1 == n) { i = n + 1; brk1 = true; }` is skipped. -/
theorem skip_break
    (hv : v.1 + 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (hw : PrimTy.ofInt? .uint (v.1 + 1) = some w) {Γ₁ : Ctx} (thn : Prog Solkey.Taclets.Loops Γ3 Γ₁)
    {h₁ h₂ hq₁ hq₂ hl} :
    Stmt.run (st3 s v) (.ite (.binop (p := .uint) (q := .bool) .eqB h₁ hq₁
      (.binop (p := .uint) (q := .uint) .add h₂ hq₂ (.simple (.local Idx.here.there))
        (.simple (.lit 1 hl)))
      (.simple (.local Idx.here.there.there))) thn .nil) = .ok ⟨st3 s v, List.prefix_refl _⟩ := by
  have hne : ¬ (w.1 = nMax.1) := by
    have := ofInt_uint_val hw; rw [nMax_val]; omega
  rw [run_ite, ite_of_false]
  · dsimp only [runR_nil, TRun.nil, Except.map, State.drop, Prog.ext, TEnv.drop]
  · simp only [Val.evalT, Simple.evalT, BinOp.evalT, BinOp.evalNum, BinOp.shortT, BinOp.arithInt,
      TEnv.get, State.push, bind, Except.bind, TRes.ofOpt, ofLit_one, hw,
      Option.bind_some, hne, decide_false]

/-- `if (!brk1) i = i + 1;` steps `i`. -/
theorem step_assign (hw : PrimTy.ofInt? .uint (v.1 + 1) = some w) {h₁ h₂ hq₁ hq₂ hl} :
    Stmt.run (st3 s v) (.ite (.unop (p := .bool) (q := .bool) .not h₁ hq₁ (.simple (.local Idx.here)))
      (.cons (.assignLocal Idx.here.there (.binop (p := .uint) (q := .uint) .add h₂ hq₂
        (.simple (.local Idx.here.there)) (.simple (.lit 1 hl)))) .nil) .nil) =
      .ok ⟨st3 s w, List.prefix_refl s.H⟩ := by
  rw [run_ite, ite_of_true]
  · simp only [runR_cons, runR_nil, runR_assignLocal, TRun.seq, TRun.assignLocal, Val.evalT,
      Simple.evalT, BinOp.evalT, BinOp.evalNum, BinOp.shortT, BinOp.arithInt, TEnv.get, State.push,
      bind, Except.bind, pure, Except.pure, TRes.ofOpt, ofLit_one, hw, Option.bind_some]
    dsimp only [TRun.nil, Except.map, State.drop, Prog.ext, Stmt.ext, TEnv.drop, Ext.trans,
      State.setLocal, TEnv.set]
  · rfl

/-- `if (!brk1) ++i;` steps `i`. -/
theorem step_incDec (hw : PrimTy.ofInt? .uint (v.1 + 1) = some w) {h₁ hq₁ hp} :
    Stmt.run (st3 s v) (.ite (.unop (p := .bool) (q := .bool) .not h₁ hq₁ (.simple (.local Idx.here)))
      (.cons (.incDec (p := .uint) .preInc hp (.local Idx.here.there)) .nil) .nil) =
      .ok ⟨st3 s w, List.prefix_refl s.H⟩ := by
  rw [run_ite, ite_of_true]
  · simp only [runR_cons, runR_nil, runR_incDec, TRun.seq, TRun.incDec, OpLoc.bumpT,
      Solidity.bumpT, IncDec.isIncrement, IncDec.isPre, PrimTy.key, if_true, TEnv.get, State.push,
      bind, Except.bind, pure, Except.pure, TRes.ofOpt, hw]
    dsimp only [TRun.nil, Except.map, State.drop, Prog.ext, Stmt.ext, TEnv.drop, Ext.trans,
      State.setLocal, TEnv.set]
  · rfl
end

end Solidity.Taclets.Loops.Long

open Solidity.Taclets.Loops.Long

theorem Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.refuted :
    ¬ (⊢ Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem) := by
  apply Proves.not_of_not_valid
  apply Fml.not_valid_of_peel [(Var.ofName "n", .uint (PrimTy.dflt .uint))] σ0
  show ¬ holds _ (Fml.imp _ (Fml.imp _ (Fml.modal _ _ _ _)))
  intro h
  have h3 := h rfl ⟨_, rfl, by decide +kernel⟩
  unfold holds Modality.afterRunTR Prog.runFrames at h3
  rw [Prog.run_cons_ok rfl, Prog.run_cons_ok rfl, run_cons_error (by
    rw [Stmt.run_loop]; exact run_of_fixed rfl)] at h3
  exact nomatch h3.1

theorem Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.refuted :
    ¬ (⊢ Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem) := by
  apply Proves.not_of_not_valid
  intro hvalid
  have h := hvalid σ0
  change holds σ0 (Fml.all _ _ (Fml.imp _ (Fml.imp _ (Fml.modal _ _ _ _)))) at h
  have h3 := h nMax rfl ⟨_, rfl, by decide +kernel⟩
  unfold holds Modality.afterRunTR Prog.runFrames at h3
  rw [Prog.run_cons_ok rfl, Prog.run_cons_ok rfl, run_cons_error (e := .revert) ?hl] at h3
  · exact nomatch h3.1
  case hl =>
    rw [Stmt.run_loop]
    -- `i = 2^256 - 2` is the last head: there `i = n + 1` overflows
    refine TLoop.run_of_steps (head σ0)
      115792089237316195423570985008687907853269984665640564039457584007913129639934
      (fun k hk => ?_) rfl
    clear h h3
    generalize σ0 = s
    have hv : (uintD k).1 + 1 <
        115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
      rw [uintD_val (by omega) (by omega)]; omega
    have hw := ofInt_succ k (by omega)
    dsimp only [head]
    generalize uintD k = v at hv hw ⊢
    generalize uintD ((k + 1 : Nat) : Int) = w at hw ⊢
    refine step_of (cond_holds s v hv) ?_
    rw [run_two (skip_break s v w hv hw _) (step_assign s v w hw)]
    simp only [Except.map, drop_self]

theorem Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.refuted :
    ¬ (⊢ Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem) := by
  apply Proves.not_of_not_valid
  intro hvalid
  have h := hvalid σ0
  change holds σ0 (Fml.all _ _ (Fml.imp _ (Fml.imp _ (Fml.modal _ _ _ _)))) at h
  have h3 := h nMax rfl ⟨_, rfl, by decide +kernel⟩
  unfold holds Modality.afterRunTR Prog.runFrames at h3
  rw [Prog.run_cons_ok rfl, Prog.run_cons_ok rfl, run_cons_error (e := .revert) ?hl] at h3
  · exact nomatch h3.1
  case hl =>
    rw [Stmt.run_loop]
    refine TLoop.run_of_steps (head σ0)
      115792089237316195423570985008687907853269984665640564039457584007913129639934
      (fun k hk => ?_) rfl
    clear h h3
    generalize σ0 = s
    have hv : (uintD k).1 + 1 <
        115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
      rw [uintD_val (by omega) (by omega)]; omega
    have hw := ofInt_succ k (by omega)
    dsimp only [head]
    generalize uintD k = v at hv hw ⊢
    generalize uintD ((k + 1 : Nat) : Int) = w at hw ⊢
    refine step_of (cond_holds s v hv) ?_
    rw [run_two (skip_break s v w hv hw _) (step_incDec s v w hw)]
    simp only [Except.map, drop_self]

/--
info: 'Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.refuted

/--
info: 'Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.refuted

/--
info: 'Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.refuted
