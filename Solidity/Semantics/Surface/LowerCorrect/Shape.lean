import Solidity.Semantics.Surface.LowerCorrect.DoWhileTarget
import Solidity.Semantics.Surface.LowerCorrect.Flags.Hidden
import Solidity.Semantics.Surface.LowerCorrect.ForTarget
import Solidity.Semantics.Surface.LowerCorrect.SequenceShape
import Solidity.Semantics.Surface.LowerCorrect.StraightShape

/-!
# The loop lowering's output: may-flags, scopes and hidden flags

Static facts about `XStmt.lower` and `XProg.lower`; no run, no state.  What
each statement lowers to is elsewhere, and used here: `XLower.Straight`
(`StraightShape.lean`) for `stmt`, `ite`, `block` and the jumps,
`XStmt.lower_loop_iff` (`ForTarget.lean`), `XLower.DoWhile.lower_ok_iff`
(`DoWhileTarget.lean`), and `XProg.lower_nil`, `XProg.lower_cons_ok_iff`
(`SequenceShape.lean`).

* May-flags: a false one is an intrinsic statement's (`XStmt.lower_false`).
* Sequences, read off `XProg.lower_cons_ok_iff` by the head's may-flag: the
  rest joined directly (`XProg.lower_cons_false`) or under `XLower.guard`
  (`XProg.lower_cons_true`), one of the two (`XProg.lower_cons`); the empty one,
  `XProg.lower_nil_iff`.
* Scopes: a lowered statement pushes what the statement pushes
  (`XStmt.lower_over`).
* Flags: every lowered statement keeps `XLower.Flags.Hidden`
  (`Flags.Hidden.lower`).  That it holds first, in a loop and past pushed
  locals is `Flags.hidden_top`, `Hidden.inner` and `Hidden.ofExt`
  (`Flags/Hidden.lean`).
-/

namespace Solidity

variable {C : Contract} {Γ Γt : Ctx}

open XLower
open XLower.Straight (lower_stmt lower_ite lower_block lower_brk lower_cont lower_ret)

section Inversion

variable {th : Thin Γ Γt} {f : Flags Γt}

/-! ## May-flags -/

/-- **Only an intrinsic statement is lowered with a false may-flag.** -/
theorem XStmt.lower_false {Γ' Γt' : Ctx} {s : XStmt C Γ Γ'} {th' : Thin Γ' Γt'}
    {s' : Prog C Γt Γt'} (h : XStmt.lower th f s = .ok ⟨Γt', th', s', false⟩) :
    ∃ s₀ : Stmt C Γ Γ', s = .stmt s₀ := by
  cases s with
  | stmt s₀ => exact ⟨s₀, rfl⟩
  | ite => obtain ⟨_, _, _, _, _, _, h⟩ := lower_ite.1 h; cases h
  | block => obtain ⟨_, _, _, h⟩ := lower_block.1 h; cases h
  | loop => obtain ⟨_, _, _, h⟩ := (XStmt.lower_loop_iff ..).1 h; cases h
  | doWhile => obtain ⟨_, _, _, h⟩ := (DoWhile.lower_ok_iff ..).1 h; cases h
  | brk => obtain ⟨_, _, _, h⟩ := lower_brk.1 h; cases h
  | cont => obtain ⟨_, _, _, h⟩ := lower_cont.1 h; cases h
  | ret => cases lower_ret.1 h

/-! ## Sequences -/

/-- The empty sequence lowers only to the empty sequence. -/
theorem XProg.lower_nil_iff {r : (Γt' : Ctx) × Prog C Γt Γt'} :
    XProg.lower th f (.nil : XProg C Γ Γ) = .ok r ↔ r = ⟨Γt, .nil⟩ := by
  rw [XProg.lower_nil, Except.ok.injEq, eq_comm]

section Cons

variable {Γ₁ Γ₂ Γt₁ : Ctx} {s : XStmt C Γ Γ₁} {P : XProg C Γ₁ Γ₂} {th₁ : Thin Γ₁ Γt₁}
  {s' : Prog C Γt Γt₁} {r : (Γt' : Ctx) × Prog C Γt Γt'}

/-- `XProg.lower_cons_ok_iff` for a head already lowered. -/
private theorem XProg.lower_cons_of {may : Bool}
    (hs : XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', may⟩) :
    XProg.lower th f (.cons s P) = .ok r ↔
      ∃ P', XProg.lower th₁ (f.ext s'.ext) P = .ok P' ∧
        r = if may then ⟨Γt₁, s'.join (guard (f.ext s'.ext) P'.2)⟩ else ⟨P'.1, s'.join P'.2⟩ := by
  refine XProg.lower_cons_ok_iff.trans ⟨?_, fun ⟨_, hP, hr⟩ => ⟨_, _, _, _, _, _, hs, hP, hr⟩⟩
  rintro ⟨_, _, _, _, _, _, h, hP, hr⟩
  cases hs.symm.trans h
  exact ⟨_, hP, hr⟩

/-- After a statement that sets no flag the rest is joined directly. -/
theorem XProg.lower_cons_false (hs : XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', false⟩) :
    XProg.lower th f (.cons s P) = .ok r ↔
      ∃ P', XProg.lower th₁ (f.ext s'.ext) P = .ok P' ∧ r = ⟨P'.1, s'.join P'.2⟩ :=
  XProg.lower_cons_of hs

/-- After a statement that may set a flag the rest is joined under the guard,
the rest's locals popped. -/
theorem XProg.lower_cons_true (hs : XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', true⟩) :
    XProg.lower th f (.cons s P) = .ok r ↔
      ∃ P', XProg.lower th₁ (f.ext s'.ext) P = .ok P' ∧
        r = ⟨Γt₁, s'.join (guard (f.ext s'.ext) P'.2)⟩ :=
  XProg.lower_cons_of hs

/-- **A lowered sequence, inverted**: both halves lowered, joined in one of the
two forms. -/
theorem XProg.lower_cons (h : XProg.lower th f (.cons s P) = .ok r) :
    ∃ (Γt₁ : Ctx) (th₁ : Thin Γ₁ Γt₁) (s' : Prog C Γt Γt₁) (P' : (Γt' : Ctx) × Prog C Γt₁ Γt'),
      XProg.lower th₁ (f.ext s'.ext) P = .ok P' ∧
      ((XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', false⟩ ∧ r = ⟨P'.1, s'.join P'.2⟩) ∨
       (XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', true⟩ ∧
          r = ⟨Γt₁, s'.join (guard (f.ext s'.ext) P'.2)⟩)) := by
  obtain ⟨_, _, _, _ | _, _, _, hs, hP, hr⟩ := XProg.lower_cons_ok_iff.1 h
  · exact ⟨_, _, _, _, hP, .inl ⟨hs, hr⟩⟩
  · exact ⟨_, _, _, _, hP, .inr ⟨hs, hr⟩⟩

end Cons

/-! ## Scopes -/

/-- **A lowered statement pushes what the statement pushes**, the thinning
kept over it. -/
theorem XStmt.lower_over {Γ' Γt' : Ctx} {s : XStmt C Γ Γ'} {th' : Thin Γ' Γt'}
    {s' : Prog C Γt Γt'} {may : Bool} (h : XStmt.lower th f s = .ok ⟨Γt', th', s', may⟩) :
    Thin.Over s.ext th s'.ext th' := by
  cases s with
  | stmt s₀ =>
    cases lower_stmt.1 h
    show Thin.Over s₀.ext th ((s₀.wk th).2.2.ext.trans .refl) (s₀.wk th).2.1
    exact Stmt.wk_over th s₀
  | ite => obtain ⟨_, _, _, _, _, _, h⟩ := lower_ite.1 h; cases h; exact .refl th
  | block => obtain ⟨_, _, _, h⟩ := lower_block.1 h; cases h; exact .refl th
  | loop => obtain ⟨_, _, _, h⟩ := (XStmt.lower_loop_iff ..).1 h; cases h; exact .refl th
  | doWhile => obtain ⟨_, _, _, h⟩ := (DoWhile.lower_ok_iff ..).1 h; cases h; exact .refl th
  | brk => obtain ⟨_, _, _, h⟩ := lower_brk.1 h; cases h; exact .refl th
  | cont => obtain ⟨_, _, _, h⟩ := lower_cont.1 h; cases h; exact .refl th
  | ret => cases lower_ret.1 h; exact .refl th

end Inversion

/-! ## Hidden, distinct flags -/

/-- **Every lowered statement keeps the flags hidden and different.** -/
theorem XLower.Flags.Hidden.lower {th : Thin Γ Γt} {f : Flags Γt} (hf : f.Hidden th)
    {Γ' Γt' : Ctx} {s : XStmt C Γ Γ'} {th' : Thin Γ' Γt'} {s' : Prog C Γt Γt'} {may : Bool}
    (h : XStmt.lower th f s = .ok ⟨Γt', th', s', may⟩) : (f.ext s'.ext).Hidden th' :=
  hf.over (XStmt.lower_over h)

/-! ## An instance: a declaration, a branch that breaks, a statement after it -/

namespace LowerShapeCheck

/-- A loop body's thinning and flags, the outermost loop of an empty scope. -/
def th : Thin [] (loopCtx [.val .bool]) := past (.drop .refl)
def f : Flags (loopCtx [.val .bool]) := inner ⟨.here, none⟩

def decl (C : Contract) : Stmt C [] [.val .uint] :=
  .declLocal .uint (.user "x") (some (.simple (.lit 1 rfl)))

def branch (C : Contract) : XStmt C [.val .uint] [.val .uint] :=
  .ite (.simple (.bool true)) (.cons .brk .nil) .nil

/-- `x = 7;`, the local `x` innermost. -/
def after (C : Contract) (Γ : Ctx) : Stmt C (.val .uint :: Γ) (.val .uint :: Γ) :=
  .assignLocal .here (.simple (.lit 7 rfl))

/-- `uint x = 1; if (true) { break; } x = 7;` -/
def seq (C : Contract) : XProg C [] [.val .uint] :=
  .cons (.stmt (decl C)) (.cons (branch C) (.cons (.stmt (after C [])) .nil))

/-- The target's scope after the declaration. -/
abbrev Δ : Ctx := .val .uint :: loopCtx [.val .bool]

/-- The flags after the declaration. -/
def f₁ : Flags Δ := ⟨.there (.there (.there (.there .here))),
  some (.there (.there (.there .here)), .there (.there .here))⟩

def declT (C : Contract) : Prog C (loopCtx [.val .bool]) Δ :=
  one (.declLocal .uint (.user "x") (some (.simple (.lit 1 rfl))))

def branchT (C : Contract) : Prog C Δ Δ :=
  let brk : Prog C Δ Δ := one (set (.there (.there (.there .here))) true)
  one (.ite (.simple (.bool true)) (brk.join (guard f₁ .nil)) .nil)

theorem decl_lower (C : Contract) :
    XStmt.lower th f (.stmt (decl C)) = .ok ⟨Δ, .keep th, declT C, false⟩ :=
  lower_stmt.2 rfl

theorem branch_lower (C : Contract) :
    XStmt.lower (.keep th) f₁ (branch C) = .ok ⟨Δ, .keep th, branchT C, true⟩ :=
  lower_ite.2 ⟨_, _, _, _,
    (XProg.lower_cons_true (lower_brk.2 ⟨_, _, rfl, rfl⟩)).2 ⟨_, XProg.lower_nil_iff.2 rfl, rfl⟩,
    XProg.lower_nil_iff.2 rfl, rfl⟩

/-- The declaration joined directly, the last statement under the guard. -/
theorem seq_lower (C : Contract) :
    XProg.lower th f (seq C) =
      .ok ⟨Δ, (declT C).join ((branchT C).join (guard f₁ (one (after C _))))⟩ :=
  (XProg.lower_cons_false (decl_lower C)).2 ⟨_, (XProg.lower_cons_true (branch_lower C)).2
    ⟨_, (XProg.lower_cons_false (lower_stmt.2 rfl)).2 ⟨_, XProg.lower_nil_iff.2 rfl, rfl⟩, rfl⟩,
    rfl⟩

/-- The declaration's scope ends together on both sides. -/
example (C : Contract) : Thin.Over (decl C).ext th (declT C).ext (.keep th) :=
  XStmt.lower_over (decl_lower C)

/-- The branch pushes nothing on either side. -/
example (C : Contract) : Thin.Over .refl (.keep th) (branchT C).ext (.keep th) :=
  XStmt.lower_over (branch_lower C)

theorem hidden : f.Hidden th := Flags.hidden_top.inner

/-- After the declaration and after the branch the flags are hidden; they are
the locals 4, 3 and 2, and `x` is read at 0. -/
example (C : Contract) : f₁.Hidden (.keep th) ∧ (f₁.ext (branchT C).ext).Hidden (.keep th) ∧
    f₁.ret.toNat = 4 ∧ f₁.loop.map (fun p => (p.1.toNat, p.2.toNat)) = some (3, 2) ∧
    ((.here : Idx [.val .uint] (.val .uint)).wk (.keep th)).toNat = 0 :=
  have h₁ : f₁.Hidden (.keep th) := hidden.lower (decl_lower C)
  ⟨h₁, h₁.lower (branch_lower C), rfl, rfl, rfl⟩

end LowerShapeCheck

end Solidity

/-- info: 'Solidity.XStmt.lower_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_false
/-- info: 'Solidity.XProg.lower_nil_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_nil_iff
/-- info: 'Solidity.XProg.lower_cons_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_cons_false
/-- info: 'Solidity.XProg.lower_cons_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_cons_true
/-- info: 'Solidity.XProg.lower_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_cons
/-- info: 'Solidity.XStmt.lower_over' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_over
/-- info: 'Solidity.XLower.Flags.Hidden.lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.lower
/-- info: 'Solidity.LowerShapeCheck.seq_lower' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.LowerShapeCheck.seq_lower
/-- info: 'Solidity.LowerShapeCheck.hidden' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.LowerShapeCheck.hidden
