import Solidity.Semantics.Surface.Lower

/-!
# The lowering of the loop-free surface statements: shape and runs

For `stmt`, `brk`, `cont`, `ret`, `ite` and `block`: what `XStmt.lower`
yields, how that sequence runs, and how the source statement runs.  Nothing
here relates the two runs, reads a flag back or thins a state.  All names are
in `Solidity.XLower.Straight`.

* Lowering, to a `Lowered`, each an equivalence with success: `lower_stmt`,
  `lower_brk`, `lower_cont`, `lower_ret`, `lower_ite`, `lower_block`; both
  jumps inside a given loop: `lower_loop_jump_ok`; from given lowerings of the
  sub-programs: `lower_ite_ok`, `lower_block_ok`; the refusals outside a loop:
  `lower_brk_none`, `lower_cont_none`.
* Target runs: `one_run` (a lowered intrinsic statement), `set_run` (a jump),
  `ite_run` and `block_run` (over any result of the branch or body), and one
  equation per end: `ite_run_cond_error`, `ite_run_thn`, `ite_run_thn_error`,
  `ite_run_els`, `ite_run_els_error`, `block_run_ok`, `block_run_error`.
* Source runs: `scope_normal`, `scope_jump`, `scope_error`; `src_stmt_ok`,
  `src_stmt_error`; `src_brk`, `src_cont`, `src_ret`; `src_ite_cond_error`,
  `src_ite_thn`, `src_ite_els` (each branch in its scope) and, by how the
  branch ends, `src_ite_thn_normal`, `src_ite_thn_jump`, `src_ite_thn_error`,
  `src_ite_els_normal`, `src_ite_els_jump`, `src_ite_els_error`;
  `src_block` (the body in its scope), `src_block_normal`, `src_block_jump`,
  `src_block_error`.
-/

namespace Solidity.XLower.Straight

variable {C : Contract} {Γ Γt : Ctx}

/-! ## When the lowering succeeds, and with what -/

/-- What a statement ending in `Γ'` lowers to: the target context, the
thinning, the sequence and the may-flag. -/
abbrev Lowered (C : Contract) (Γt Γ' : Ctx) : Type :=
  (Γt' : Ctx) × Thin Γ' Γt' × Prog C Γt Γt' × Bool

/-- What yields `F b k` inside a loop with flags `b`, `k`, and is refused
outside, succeeds exactly inside a loop. -/
private theorem loop_iff {α β ε : Type} {l : Option (α × α)} {x : Except ε β} {F : α → α → β}
    {e : ε} {r : β} (hs : ∀ {b k}, l = some (b, k) → x = .ok (F b k)) (hn : l = none → x = .error e) :
    x = .ok r ↔ ∃ b k, l = some (b, k) ∧ r = F b k := by
  refine ⟨fun h => ?_, fun ⟨_, _, hl, hr⟩ => hr ▸ hs hl⟩
  obtain _ | ⟨b, k⟩ := l
  · exact nomatch (hn rfl).symm.trans h
  · exact ⟨b, k, rfl, Except.ok.inj (h.symm.trans (hs rfl))⟩

section Lower

variable {th : Thin Γ Γt} {f : Flags Γt}

/-- An intrinsic statement always lowers, to its weakening, the may-flag false. -/
theorem lower_stmt {Γ' : Ctx} {s : Stmt C Γ Γ'}
    {r : Lowered C Γt Γ'} :
    XStmt.lower th f (.stmt s) = .ok r ↔
      r = ⟨(s.wk th).1, (s.wk th).2.1, one (s.wk th).2.2, false⟩ :=
  ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

/-- `break` outside every loop is refused. -/
theorem lower_brk_none (h : f.loop = none) :
    XStmt.lower th f (.brk : XStmt C Γ Γ) = .error "break outside a loop" := by
  obtain ⟨_, _⟩ := f; cases h; rfl

/-- `continue` outside every loop is refused. -/
theorem lower_cont_none (h : f.loop = none) :
    XStmt.lower th f (.cont : XStmt C Γ Γ) = .error "continue outside a loop" := by
  obtain ⟨_, _⟩ := f; cases h; rfl

/-- In a loop with flags `b`, `k`, `break` lowers to `b` set and `continue`
to `k` set. -/
theorem lower_loop_jump_ok {b k : Idx Γt (.val .bool)} (h : f.loop = some (b, k)) :
    XStmt.lower th f (.brk : XStmt C Γ Γ) = .ok ⟨Γt, th, one (set b true), true⟩ ∧
      XStmt.lower th f (.cont : XStmt C Γ Γ) = .ok ⟨Γt, th, one (set k true), true⟩ := by
  obtain ⟨_, _⟩ := f; cases h; exact ⟨rfl, rfl⟩

/-- `break` lowers exactly inside a loop, to its flag set. -/
theorem lower_brk {r : Lowered C Γt Γ} :
    XStmt.lower th f .brk = .ok r ↔
      ∃ b k, f.loop = some (b, k) ∧ r = ⟨Γt, th, one (set b true), true⟩ :=
  loop_iff (fun h => (lower_loop_jump_ok h).1) lower_brk_none

/-- `continue` lowers exactly inside a loop, to its flag set. -/
theorem lower_cont {r : Lowered C Γt Γ} :
    XStmt.lower th f .cont = .ok r ↔
      ∃ b k, f.loop = some (b, k) ∧ r = ⟨Γt, th, one (set k true), true⟩ :=
  loop_iff (fun h => (lower_loop_jump_ok h).2) lower_cont_none

/-- `return` always lowers, to its flag set. -/
theorem lower_ret {r : Lowered C Γt Γ} :
    XStmt.lower th f .ret = .ok r ↔ r = ⟨Γt, th, one (set f.ret true), true⟩ :=
  ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

section Ite

variable {Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {thn : XProg C Γ Γ₁} {els : XProg C Γ Γ₂}

/-- An `if` lowers to the `if` of its lowered branches. -/
theorem lower_ite_ok {Δ₁ Δ₂ : Ctx} {t : Prog C Γt Δ₁} {e : Prog C Γt Δ₂}
    (ht : thn.lower th f = .ok ⟨Δ₁, t⟩) (he : els.lower th f = .ok ⟨Δ₂, e⟩) :
    XStmt.lower th f (.ite c thn els) = .ok ⟨Γt, th, one (.ite (c.wk th) t e), true⟩ := by
  simp only [XStmt.lower, ht, he, bind, Except.bind, pure, Except.pure]

/-- An `if` lowers exactly when both branches do. -/
theorem lower_ite {r : Lowered C Γt Γ} :
    XStmt.lower th f (.ite c thn els) = .ok r ↔
      ∃ (Δ₁ Δ₂ : Ctx) (t : Prog C Γt Δ₁) (e : Prog C Γt Δ₂),
        thn.lower th f = .ok ⟨Δ₁, t⟩ ∧ els.lower th f = .ok ⟨Δ₂, e⟩ ∧
          r = ⟨Γt, th, one (.ite (c.wk th) t e), true⟩ := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, ht, he, hr⟩ => hr ▸ lower_ite_ok ht he⟩
  cases ht : thn.lower th f with
  | error => simp only [XStmt.lower, ht, bind, Except.bind, reduceCtorEq] at h
  | ok t =>
    cases he : els.lower th f with
    | error => simp only [XStmt.lower, ht, he, bind, Except.bind, reduceCtorEq] at h
    | ok e => exact ⟨_, _, _, _, rfl, rfl, Except.ok.inj (h.symm.trans (lower_ite_ok ht he))⟩

end Ite

section Block

variable {Γ₁ : Ctx} {body : XProg C Γ Γ₁}

/-- A block lowers to the block of its lowered body. -/
theorem lower_block_ok {Δ : Ctx} {B : Prog C Γt Δ} (hB : body.lower th f = .ok ⟨Δ, B⟩) :
    XStmt.lower th f (.block body) = .ok ⟨Γt, th, one (.block B), true⟩ := by
  simp only [XStmt.lower, hB, bind, Except.bind, pure, Except.pure]

/-- A block lowers exactly when its body does. -/
theorem lower_block {r : Lowered C Γt Γ} :
    XStmt.lower th f (.block body) = .ok r ↔
      ∃ (Δ : Ctx) (B : Prog C Γt Δ), body.lower th f = .ok ⟨Δ, B⟩ ∧
        r = ⟨Γt, th, one (.block B), true⟩ := by
  refine ⟨fun h => ?_, fun ⟨_, _, hB, hr⟩ => hr ▸ lower_block_ok hB⟩
  cases hB : body.lower th f with
  | error => simp only [XStmt.lower, hB, bind, Except.bind, reduceCtorEq] at h
  | ok B => exact ⟨_, _, rfl, Except.ok.inj (h.symm.trans (lower_block_ok hB))⟩

end Block

end Lower

/-! ## Runs of the lowered sequences

Stated over any target condition and branches; the lowering uses them at
`c.wk th` and the lowered sub-programs. -/

section Target

/-- One statement alone runs as itself, to the same state or halt. -/
theorem one_run {Γ' : Ctx} (s : Stmt C Γ Γ') (σ : State C Γ) : (one s).run σ = s.run σ := by
  show TRun.seq s.runR TRun.nil σ = s.runR σ
  unfold TRun.seq
  cases s.runR σ <;> rfl

/-- **A lowered jump** only sets its flag; it never halts. -/
theorem set_run (i : Idx Γ (.val .bool)) (b : Bool) (σ : State C Γ) :
    (one (set i b)).run σ = .ok ⟨σ.setLocal (t := .val .bool) i b, List.prefix_refl _⟩ :=
  one_run _ σ

variable {Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} {σ : State C Γ}

/-- An `if` halts as its condition halts. -/
theorem ite_run_cond_error {x : THalt} (hc : c.evalT σ = .error x) :
    (one (.ite c t e)).run σ = .error x := by
  rw [one_run]
  show TRun.ite c t.ext t.runR e.ext e.runR σ = _
  simp only [TRun.ite, hc, bind, Except.bind]

/-- An `if` whose condition has a value: the branch it picks, its locals popped. -/
theorem ite_run {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) :
    (one (.ite c t e)).run σ =
      if boolT v then (t.run σ).map (Out.drop t.ext) else (e.run σ).map (Out.drop e.ext) := by
  rw [one_run]
  show TRun.ite c t.ext t.runR e.ext e.runR σ = _
  simp only [TRun.ite, hc, bind, Except.bind]
  rfl

/-- A true condition: the first branch, its locals popped. -/
theorem ite_run_thn {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) (hv : boolT v = true)
    {o : Out C σ.H Γ₁} (h : t.run σ = .ok o) :
    (one (.ite c t e)).run σ = .ok (o.drop t.ext) := by
  rw [ite_run hc, if_pos hv, h]; rfl

/-- A true condition: a halt of the first branch passed on. -/
theorem ite_run_thn_error {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) (hv : boolT v = true)
    {x : THalt} (h : t.run σ = .error x) : (one (.ite c t e)).run σ = .error x := by
  rw [ite_run hc, if_pos hv, h]; rfl

/-- A false condition: the second branch, its locals popped. -/
theorem ite_run_els {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) (hv : boolT v = false)
    {o : Out C σ.H Γ₂} (h : e.run σ = .ok o) :
    (one (.ite c t e)).run σ = .ok (o.drop e.ext) := by
  rw [ite_run hc, if_neg (Bool.eq_false_iff.1 hv), h]; rfl

/-- A false condition: a halt of the second branch passed on. -/
theorem ite_run_els_error {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) (hv : boolT v = false)
    {x : THalt} (h : e.run σ = .error x) : (one (.ite c t e)).run σ = .error x := by
  rw [ite_run hc, if_neg (Bool.eq_false_iff.1 hv), h]; rfl

/-- A block runs as its body, the locals popped. -/
theorem block_run : (one (.block t)).run σ = (t.run σ).map (Out.drop t.ext) :=
  one_run _ σ

/-- A block: its body, the locals popped. -/
theorem block_run_ok {o : Out C σ.H Γ₁} (h : t.run σ = .ok o) :
    (one (.block t)).run σ = .ok (o.drop t.ext) := by
  rw [block_run, h]; rfl

/-- A block halts as its body halts. -/
theorem block_run_error {x : THalt} (h : t.run σ = .error x) :
    (one (.block t)).run σ = .error x := by
  rw [block_run, h]; rfl

end Target

/-! ## Runs of the source statements -/

section Source

variable {Γ₁ Γ₂ : Ctx} {σ : State C Γ}

/-- A scope that ends normally pops its locals. -/
theorem scope_normal {H : HTy} (h : Ext Γ Γ₁) (o : Out C H Γ₁) :
    XRun.scope h (.ok (.normal o)) = .ok (.normal (o.drop h)) := rfl

/-- A jump leaves a scope unchanged: its state has no local of the scope. -/
theorem scope_jump {H : HTy} (h : Ext Γ Γ₁) (j : Jump) (o : Out C H Γ) :
    XRun.scope h (.ok (.jump j o)) = .ok (.jump j o) := rfl

/-- A halt leaves a scope unchanged. -/
theorem scope_error {H : HTy} (h : Ext Γ Γ₁) (x : THalt) :
    XRun.scope (C := C) (H := H) h (.error x) = .error x := rfl

/-- An intrinsic statement ends normally where it ends. -/
theorem src_stmt_ok {s : Stmt C Γ Γ₁} {o : Out C σ.H Γ₁} (h : s.run σ = .ok o) :
    (XStmt.stmt s).run σ = .ok (.normal o) := by
  show (s.run σ).map _ = _
  rw [h]; rfl

/-- An intrinsic statement halts as it halts. -/
theorem src_stmt_error {s : Stmt C Γ Γ₁} {x : THalt} (h : s.run σ = .error x) :
    (XStmt.stmt s).run σ = .error x := by
  show (s.run σ).map _ = _
  rw [h]; rfl

theorem src_brk (σ : State C Γ) :
    XStmt.brk.run σ = .ok (.jump .brk ⟨σ, List.prefix_refl _⟩) := rfl

theorem src_cont (σ : State C Γ) :
    XStmt.cont.run σ = .ok (.jump .cont ⟨σ, List.prefix_refl _⟩) := rfl

theorem src_ret (σ : State C Γ) :
    XStmt.ret.run σ = .ok (.jump .ret ⟨σ, List.prefix_refl _⟩) := rfl

variable {c : Val C Γ .bool} {thn : XProg C Γ Γ₁} {els : XProg C Γ Γ₂}

/-- An `if` halts as its condition halts. -/
theorem src_ite_cond_error {x : THalt} (hc : c.evalT σ = .error x) :
    (XStmt.ite c thn els).run σ = .error x := by
  show XRun.ite c thn.ext thn.run els.ext els.run σ = _
  simp only [XRun.ite, hc, bind, Except.bind]

/-- A true condition: the first branch in its scope. -/
theorem src_ite_thn {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) (hv : boolT v = true) :
    (XStmt.ite c thn els).run σ = XRun.scope thn.ext (thn.run σ) := by
  show XRun.ite c thn.ext thn.run els.ext els.run σ = _
  simp only [XRun.ite, hc, bind, Except.bind]
  exact if_pos hv

/-- A false condition: the second branch in its scope. -/
theorem src_ite_els {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) (hv : boolT v = false) :
    (XStmt.ite c thn els).run σ = XRun.scope els.ext (els.run σ) := by
  show XRun.ite c thn.ext thn.run els.ext els.run σ = _
  simp only [XRun.ite, hc, bind, Except.bind]
  exact if_neg (Bool.eq_false_iff.1 hv)

section Branches

variable {v : PrimTy.bool.Denote} (hc : c.evalT σ = .ok v) {j : Jump} {o : Out C σ.H Γ}
include hc

theorem src_ite_thn_normal (hv : boolT v = true) {o : Out C σ.H Γ₁}
    (h : thn.run σ = .ok (.normal o)) :
    (XStmt.ite c thn els).run σ = .ok (.normal (o.drop thn.ext)) := by
  rw [src_ite_thn hc hv, h, scope_normal]

theorem src_ite_thn_jump (hv : boolT v = true) (h : thn.run σ = .ok (.jump j o)) :
    (XStmt.ite c thn els).run σ = .ok (.jump j o) := by
  rw [src_ite_thn hc hv, h, scope_jump]

theorem src_ite_thn_error (hv : boolT v = true) {x : THalt} (h : thn.run σ = .error x) :
    (XStmt.ite c thn els).run σ = .error x := by
  rw [src_ite_thn hc hv, h, scope_error]

theorem src_ite_els_normal (hv : boolT v = false) {o : Out C σ.H Γ₂}
    (h : els.run σ = .ok (.normal o)) :
    (XStmt.ite c thn els).run σ = .ok (.normal (o.drop els.ext)) := by
  rw [src_ite_els hc hv, h, scope_normal]

theorem src_ite_els_jump (hv : boolT v = false) (h : els.run σ = .ok (.jump j o)) :
    (XStmt.ite c thn els).run σ = .ok (.jump j o) := by
  rw [src_ite_els hc hv, h, scope_jump]

theorem src_ite_els_error (hv : boolT v = false) {x : THalt} (h : els.run σ = .error x) :
    (XStmt.ite c thn els).run σ = .error x := by
  rw [src_ite_els hc hv, h, scope_error]

end Branches

/-- A block runs as its body in its scope. -/
theorem src_block : (XStmt.block thn).run σ = XRun.scope thn.ext (thn.run σ) := rfl

/-- A block whose body ends normally pops its locals. -/
theorem src_block_normal {o : Out C σ.H Γ₁} (h : thn.run σ = .ok (.normal o)) :
    (XStmt.block thn).run σ = .ok (.normal (o.drop thn.ext)) := by
  rw [src_block, h, scope_normal]

/-- A block passes its body's jump on. -/
theorem src_block_jump {j : Jump} {o : Out C σ.H Γ} (h : thn.run σ = .ok (.jump j o)) :
    (XStmt.block thn).run σ = .ok (.jump j o) := by
  rw [src_block, h, scope_jump]

/-- A block halts as its body halts. -/
theorem src_block_error {x : THalt} (h : thn.run σ = .error x) :
    (XStmt.block thn).run σ = .error x := by
  rw [src_block, h, scope_error]

end Source

/-! ## Checks: `if (true) { break; }` and `{ break; }` -/

section Check

variable {th : Thin Γ Γt} {f : Flags Γt} {b k : Idx Γt (.val .bool)} (σ : State C Γ)
  (σt : State C Γt)

/-- `break;` -/
private def jumps : XProg C Γ Γ := .cons .brk .nil

private theorem jumps_lower (hf : f.loop = some (b, k)) :
    (jumps : XProg C Γ Γ).lower th f = .ok ⟨Γt, (one (set b true)).join (guard f .nil)⟩ := by
  simp only [jumps, XProg.lower, lower_brk.2 ⟨b, k, hf, rfl⟩, bind, Except.bind, pure, Except.pure]
  obtain ⟨_, _ | _⟩ := f <;> rfl

/-- Inside a loop both lower, in the same scope, and may set a flag. -/
example (hf : f.loop = some (b, k)) :
    let B := (one (set b true)).join (guard (C := C) f .nil)
    XStmt.lower th f (.ite (.simple (.bool true)) jumps .nil) =
        .ok ⟨Γt, th, one (.ite (.simple (.bool true)) B .nil), true⟩ ∧
      XStmt.lower th f (.block jumps) = .ok ⟨Γt, th, one (.block B), true⟩ :=
  ⟨lower_ite_ok (jumps_lower hf) rfl, lower_block_ok (jumps_lower hf)⟩

/-- Outside every loop the block does not lower. -/
example (hf : f.loop = none) (r) : XStmt.lower th f (.block (jumps (C := C))) ≠ .ok r :=
  fun h => by
    obtain ⟨_, _, h, _⟩ := lower_block.1 h
    simp only [jumps, XProg.lower, lower_brk_none hf, bind, Except.bind, reduceCtorEq] at h

/-- The source passes the jump on; a target `if` whose branch only sets a flag
leaves it set. -/
example :
    (XStmt.ite (.simple (.bool true)) jumps .nil).run σ =
        .ok (.jump .brk ⟨σ, List.prefix_refl _⟩) ∧
      (one (.ite (.simple (.bool true)) (one (set b true)) .nil)).run σt =
        .ok ⟨σt.setLocal (t := .val .bool) b true, List.prefix_refl _⟩ :=
  ⟨src_ite_thn_jump (v := true) rfl rfl rfl, ite_run_thn (v := true) rfl rfl (set_run b true σt)⟩

end Check

end Solidity.XLower.Straight

/-- info: 'Solidity.XLower.Straight.lower_stmt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_stmt
/-- info: 'Solidity.XLower.Straight.lower_brk_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_brk_none
/-- info: 'Solidity.XLower.Straight.lower_cont_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_cont_none
/-- info: 'Solidity.XLower.Straight.lower_loop_jump_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_loop_jump_ok
/-- info: 'Solidity.XLower.Straight.lower_brk' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_brk
/-- info: 'Solidity.XLower.Straight.lower_cont' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_cont
/-- info: 'Solidity.XLower.Straight.lower_ret' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_ret
/-- info: 'Solidity.XLower.Straight.lower_ite_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_ite_ok
/-- info: 'Solidity.XLower.Straight.lower_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_ite
/-- info: 'Solidity.XLower.Straight.lower_block_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_block_ok
/-- info: 'Solidity.XLower.Straight.lower_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.lower_block
/-- info: 'Solidity.XLower.Straight.one_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.one_run
/-- info: 'Solidity.XLower.Straight.set_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.set_run
/-- info: 'Solidity.XLower.Straight.ite_run_cond_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.ite_run_cond_error
/-- info: 'Solidity.XLower.Straight.ite_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.ite_run
/-- info: 'Solidity.XLower.Straight.ite_run_thn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.ite_run_thn
/-- info: 'Solidity.XLower.Straight.ite_run_thn_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.ite_run_thn_error
/-- info: 'Solidity.XLower.Straight.ite_run_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.ite_run_els
/-- info: 'Solidity.XLower.Straight.ite_run_els_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.ite_run_els_error
/-- info: 'Solidity.XLower.Straight.block_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.block_run
/-- info: 'Solidity.XLower.Straight.block_run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.block_run_ok
/-- info: 'Solidity.XLower.Straight.block_run_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.block_run_error
/-- info: 'Solidity.XLower.Straight.scope_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.scope_normal
/-- info: 'Solidity.XLower.Straight.scope_jump' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.scope_jump
/-- info: 'Solidity.XLower.Straight.scope_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.scope_error
/-- info: 'Solidity.XLower.Straight.src_stmt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_stmt_ok
/-- info: 'Solidity.XLower.Straight.src_stmt_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_stmt_error
/-- info: 'Solidity.XLower.Straight.src_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_brk
/-- info: 'Solidity.XLower.Straight.src_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_cont
/-- info: 'Solidity.XLower.Straight.src_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ret
/-- info: 'Solidity.XLower.Straight.src_ite_cond_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_cond_error
/-- info: 'Solidity.XLower.Straight.src_ite_thn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_thn
/-- info: 'Solidity.XLower.Straight.src_ite_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_els
/-- info: 'Solidity.XLower.Straight.src_ite_thn_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_thn_normal
/-- info: 'Solidity.XLower.Straight.src_ite_thn_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_thn_jump
/-- info: 'Solidity.XLower.Straight.src_ite_thn_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_thn_error
/-- info: 'Solidity.XLower.Straight.src_ite_els_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_els_normal
/-- info: 'Solidity.XLower.Straight.src_ite_els_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_els_jump
/-- info: 'Solidity.XLower.Straight.src_ite_els_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_ite_els_error
/-- info: 'Solidity.XLower.Straight.src_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_block
/-- info: 'Solidity.XLower.Straight.src_block_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_block_normal
/-- info: 'Solidity.XLower.Straight.src_block_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_block_jump
/-- info: 'Solidity.XLower.Straight.src_block_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Straight.src_block_error
