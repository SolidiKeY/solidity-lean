import Solidity.Semantics.Surface.Lower
import Solidity.Semantics.Surface.LowerCorrect.Thinning

/-!
# The loop lowering's output: shape, scopes and hidden flags

Static facts about `XStmt.lower` and `XProg.lower`; no run, no state.

* Inversion: `XStmt.lower_stmt`, `_ite`, `_block`, `_brk`, `_cont`, `_ret`;
  `XProg.lower_nil`, `XProg.lower_cons_false` (the rest joined directly),
  `XProg.lower_cons_true` (joined under `XLower.guard`) and `XProg.lower_cons`
  (one of the two).  Of `loop` and `doWhile` only that the result is one block
  in the same scope (`XStmt.lower_loop_block`, `XStmt.lower_doWhile_block`).
  A false may-flag is an intrinsic statement's: `XStmt.lower_false`.
* Scopes: `XStmt.lower_over`.
* Flags: `XLower.Hidden th f`, the flags of `f` dropped by `th` and pairwise
  different.  It holds first (`Hidden.init`), after a lowered statement
  (`Hidden.lower`), in a loop (`Hidden.inner`) and past any locals pushed
  there (`Hidden.past`); `XLower.go_hidden` is the same for `go`.
-/

namespace Solidity

variable {C : Contract} {Γ Γt : Ctx}

open XLower

/-- What `XStmt.lower` returns: the target context, the thinning into it, the
lowered sequence and whether it may set a flag. -/
abbrev XLower.Lowered (C : Contract) (Γt Γ' : Ctx) : Type :=
  (Γt' : Ctx) × Thin Γ' Γt' × Prog C Γt Γt' × Bool

/-! ## Inversion -/

section Inversion

variable {th : Thin Γ Γt} {f : Flags Γt}

theorem XStmt.lower_stmt {Γ' : Ctx} {s : Stmt C Γ Γ'}
    {r : Lowered C Γt Γ'} :
    XStmt.lower th f (.stmt s) = .ok r ↔ r = ⟨_, (s.wk th).2.1, one (s.wk th).2.2, false⟩ :=
  ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

theorem XStmt.lower_ite {Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {thn : XProg C Γ Γ₁} {els : XProg C Γ Γ₂}
    {r : Lowered C Γt Γ} :
    XStmt.lower th f (.ite c thn els) = .ok r ↔
      ∃ thn' els', XProg.lower th f thn = .ok thn' ∧ XProg.lower th f els = .ok els' ∧
        r = ⟨Γt, th, one (.ite (c.wk th) thn'.2 els'.2), true⟩ := by
  simp only [XStmt.lower, bind, Except.bind, pure, Except.pure]
  cases XProg.lower th f thn <;> cases XProg.lower th f els <;>
    simp [eq_comm]

theorem XStmt.lower_block {Γ₁ : Ctx} {body : XProg C Γ Γ₁}
    {r : Lowered C Γt Γ} :
    XStmt.lower th f (.block body) = .ok r ↔
      ∃ body', XProg.lower th f body = .ok body' ∧ r = ⟨Γt, th, one (.block body'.2), true⟩ := by
  simp only [XStmt.lower, bind, Except.bind, pure, Except.pure]
  cases XProg.lower th f body <;> simp [eq_comm]

/-- Closes the inversion of a jump: it reads the innermost loop's flags. -/
local macro "loop_flags " f:ident : tactic => `(tactic| (
  simp only [XStmt.lower]
  rcases ($f).loop with _ | ⟨b, k⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨fun h => ⟨b, k, rfl, (Except.ok.inj h).symm⟩,
      fun ⟨_, _, ho, h⟩ => by cases ho; cases h; rfl⟩))

theorem XStmt.lower_brk {r : Lowered C Γt Γ} : XStmt.lower th f .brk = .ok r ↔
    ∃ b k, f.loop = some (b, k) ∧ r = ⟨Γt, th, one (set b true), true⟩ := by loop_flags f

theorem XStmt.lower_cont {r : Lowered C Γt Γ} : XStmt.lower th f .cont = .ok r ↔
    ∃ b k, f.loop = some (b, k) ∧ r = ⟨Γt, th, one (set k true), true⟩ := by loop_flags f

theorem XStmt.lower_ret {r : Lowered C Γt Γ} :
    XStmt.lower th f .ret = .ok r ↔ r = ⟨Γt, th, one (set f.ret true), true⟩ :=
  ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

/-- A lowered `for` is one block, in the same scope, that may set a flag. -/
theorem XStmt.lower_loop_block {Γc Γ₁ Γu : Ctx} {a : LoopAnn C Γ} {pre : Prog C Γ Γc}
    {c : Val C Γc .bool} {body : XProg C Γ Γ₁} {u : Prog C Γ Γu}
    {r : Lowered C Γt Γ}
    (h : XStmt.lower th f (.loop a pre c body u) = .ok r) :
    ∃ (Δ : Ctx) (B : Prog C Γt Δ), r = ⟨Γt, th, one (.block B), true⟩ := by
  simp only [XStmt.lower, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · exact ⟨_, _, (Except.ok.inj h).symm⟩

/-- A lowered `do … while` is one block, in the same scope, that may set a
flag. -/
theorem XStmt.lower_doWhile_block {Γ₁ Γc : Ctx} {a : LoopAnn C Γ} {body : XProg C Γ Γ₁}
    {pre : Prog C Γ Γc} {c : Val C Γc .bool}
    {r : Lowered C Γt Γ}
    (h : XStmt.lower th f (.doWhile a body pre c) = .ok r) :
    ∃ (Δ : Ctx) (B : Prog C Γt Δ), r = ⟨Γt, th, one (.block B), true⟩ := by
  simp only [XStmt.lower, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · exact ⟨_, _, (Except.ok.inj h).symm⟩

/-- **Only an intrinsic statement is lowered with a false may-flag.** -/
theorem XStmt.lower_false {Γ' Γt' : Ctx} {s : XStmt C Γ Γ'} {th' : Thin Γ' Γt'}
    {s' : Prog C Γt Γt'} (h : XStmt.lower th f s = .ok ⟨Γt', th', s', false⟩) :
    ∃ s₀ : Stmt C Γ Γ', s = .stmt s₀ := by
  cases s with
  | stmt s₀ => exact ⟨s₀, rfl⟩
  | ite => obtain ⟨_, _, _, _, h⟩ := XStmt.lower_ite.1 h; cases h
  | block => obtain ⟨_, _, h⟩ := XStmt.lower_block.1 h; cases h
  | loop => obtain ⟨_, _, h⟩ := XStmt.lower_loop_block h; cases h
  | doWhile => obtain ⟨_, _, h⟩ := XStmt.lower_doWhile_block h; cases h
  | brk => obtain ⟨_, _, _, h⟩ := XStmt.lower_brk.1 h; cases h
  | cont => obtain ⟨_, _, _, h⟩ := XStmt.lower_cont.1 h; cases h
  | ret => cases XStmt.lower_ret.1 h

theorem XProg.lower_nil {r : (Γt' : Ctx) × Prog C Γt Γt'} :
    XProg.lower th f (.nil : XProg C Γ Γ) = .ok r ↔ r = ⟨Γt, .nil⟩ :=
  ⟨fun h => (Except.ok.inj h).symm, fun h => h ▸ rfl⟩

section Cons

variable {Γ₁ Γ₂ Γt₁ : Ctx} {s : XStmt C Γ Γ₁} {P : XProg C Γ₁ Γ₂} {th₁ : Thin Γ₁ Γt₁}
  {s' : Prog C Γt Γt₁}

/-- After a statement that sets no flag the rest is joined directly. -/
theorem XProg.lower_cons_false (hs : XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', false⟩)
    {r : (Γt' : Ctx) × Prog C Γt Γt'} :
    XProg.lower th f (.cons s P) = .ok r ↔
      ∃ P', XProg.lower th₁ (f.ext s'.ext) P = .ok P' ∧ r = ⟨P'.1, s'.join P'.2⟩ := by
  simp only [XProg.lower, hs, bind, Except.bind, pure, Except.pure]
  cases XProg.lower th₁ (f.ext s'.ext) P <;> simp [eq_comm]

/-- After a statement that may set a flag the rest is joined under the guard,
its locals popped. -/
theorem XProg.lower_cons_true (hs : XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', true⟩)
    {r : (Γt' : Ctx) × Prog C Γt Γt'} :
    XProg.lower th f (.cons s P) = .ok r ↔
      ∃ P', XProg.lower th₁ (f.ext s'.ext) P = .ok P' ∧
        r = ⟨Γt₁, s'.join (guard (f.ext s'.ext) P'.2)⟩ := by
  simp only [XProg.lower, hs, bind, Except.bind, pure, Except.pure]
  cases XProg.lower th₁ (f.ext s'.ext) P <;> simp [eq_comm]

/-- **A lowered sequence, inverted**: both halves lowered, joined in one of the
two forms. -/
theorem XProg.lower_cons {r : (Γt' : Ctx) × Prog C Γt Γt'}
    (h : XProg.lower th f (.cons s P) = .ok r) :
    ∃ (Γt₁ : Ctx) (th₁ : Thin Γ₁ Γt₁) (s' : Prog C Γt Γt₁) (P' : (Γt' : Ctx) × Prog C Γt₁ Γt'),
      XProg.lower th₁ (f.ext s'.ext) P = .ok P' ∧
      ((XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', false⟩ ∧ r = ⟨P'.1, s'.join P'.2⟩) ∨
       (XStmt.lower th f s = .ok ⟨Γt₁, th₁, s', true⟩ ∧
          r = ⟨Γt₁, s'.join (guard (f.ext s'.ext) P'.2)⟩)) := by
  cases hs : XStmt.lower th f s with
  | error e => simp only [XProg.lower, hs, bind, Except.bind] at h; cases h
  | ok q =>
    obtain ⟨Γt₁, th₁, s', _ | _⟩ := q
    · obtain ⟨P', hP, hr⟩ := (XProg.lower_cons_false hs).1 h
      exact ⟨Γt₁, th₁, s', P', hP, .inl ⟨rfl, hr⟩⟩
    · obtain ⟨P', hP, hr⟩ := (XProg.lower_cons_true hs).1 h
      exact ⟨Γt₁, th₁, s', P', hP, .inr ⟨rfl, hr⟩⟩

end Cons

/-! ## Scopes -/

/-- **A lowered statement pushes what the statement pushes**, the thinning
kept over it. -/
theorem XStmt.lower_over {Γ' Γt' : Ctx} {s : XStmt C Γ Γ'} {th' : Thin Γ' Γt'}
    {s' : Prog C Γt Γt'} {may : Bool} (h : XStmt.lower th f s = .ok ⟨Γt', th', s', may⟩) :
    Thin.Over s.ext th s'.ext th' := by
  cases s with
  | stmt s₀ =>
    cases XStmt.lower_stmt.1 h
    show Thin.Over s₀.ext th ((s₀.wk th).2.2.ext.trans .refl) (s₀.wk th).2.1
    exact Stmt.wk_over th s₀
  | ite => obtain ⟨_, _, _, _, h⟩ := XStmt.lower_ite.1 h; cases h; exact .refl th
  | block => obtain ⟨_, _, h⟩ := XStmt.lower_block.1 h; cases h; exact .refl th
  | loop => obtain ⟨_, _, h⟩ := XStmt.lower_loop_block h; cases h; exact .refl th
  | doWhile => obtain ⟨_, _, h⟩ := XStmt.lower_doWhile_block h; cases h; exact .refl th
  | brk => obtain ⟨_, _, _, h⟩ := XStmt.lower_brk.1 h; cases h; exact .refl th
  | cont => obtain ⟨_, _, _, h⟩ := XStmt.lower_cont.1 h; cases h; exact .refl th
  | ret => cases XStmt.lower_ret.1 h; exact .refl th

end Inversion

/-! ## Hidden, distinct flags -/

theorem Idx.toNat_ext_ne {t u : LTy} {i : Idx Γ t} {j : Idx Γ u} (hn : i.toNat ≠ j.toNat)
    {Δ : Ctx} (h : Ext Γ Δ) : (i.ext h).toNat ≠ (j.ext h).toNat := by
  rw [h.toNat_idx, h.toNat_idx]
  exact fun he => hn (Nat.add_right_cancel he)

/-- A hidden local is hidden past locals the source does not have. -/
theorem Thin.Drops.past {th : Thin Γ Γt} {t : LTy} {i : Idx Γt t} (hi : th.Drops i) :
    {Δ : Ctx} → (h : Ext Γt Δ) → (th.trans (Thin.ofExt h)).Drops (i.ext h)
  | _, .refl => by rw [Thin.ofExt, Thin.trans]; exact hi
  | _, .push h => by rw [Thin.ofExt, Thin.trans]; exact (hi.past h).drop

namespace XLower

/-- Every flag of `f` is dropped by `th`, and the flags are pairwise
different locals. -/
structure Hidden (th : Thin Γ Γt) (f : Flags Γt) : Prop where
  ret : th.Drops f.ret
  brk : ∀ {b k}, f.loop = some (b, k) → th.Drops b
  cont : ∀ {b k}, f.loop = some (b, k) → th.Drops k
  brk_ret : ∀ {b k}, f.loop = some (b, k) → b.toNat ≠ f.ret.toNat
  cont_ret : ∀ {b k}, f.loop = some (b, k) → k.toNat ≠ f.ret.toNat
  brk_cont : ∀ {b k}, f.loop = some (b, k) → b.toNat ≠ k.toNat

namespace Hidden

variable {th : Thin Γ Γt} {f : Flags Γt}

/-- Flags stay hidden and different in a larger target scope whose thinning
drops them. -/
theorem ext (hf : Hidden th f) {Γ' Γt' : Ctx} {th' : Thin Γ' Γt'} {e : Ext Γt Γt'}
    (hd : ∀ i : Idx Γt (.val .bool), th.Drops i → th'.Drops (i.ext e)) :
    Hidden th' (f.ext e) := by
  obtain ⟨r, _ | ⟨b, k⟩⟩ := f
  · exact ⟨hd _ hf.ret, nofun, nofun, nofun, nofun, nofun⟩
  · constructor
    · exact hd _ hf.ret
    all_goals intro _ _ h; cases h
    · exact hd _ (hf.brk rfl)
    · exact hd _ (hf.cont rfl)
    · exact Idx.toNat_ext_ne (hf.brk_ret rfl) e
    · exact Idx.toNat_ext_ne (hf.cont_ret rfl) e
    · exact Idx.toNat_ext_ne (hf.brk_cont rfl) e

/-- The flags `XProg.lowerLoops` starts from. -/
theorem init : Hidden (.drop .refl : Thin Γ (.val .bool :: Γ)) ⟨.here, none⟩ :=
  ⟨.here _, nofun, nofun, nofun, nofun, nofun⟩

/-- Kept by a scope both sides push. -/
theorem over (hf : Hidden th f) {Γ' Γt' : Ctx} {e : Ext Γ Γ'} {e' : Ext Γt Γt'}
    {th' : Thin Γ' Γt'} (ho : Thin.Over e th e' th') : Hidden th' (f.ext e') :=
  hf.ext fun _ hi => hi.over ho

/-- **Kept by every lowered statement.** -/
theorem lower (hf : Hidden th f) {Γ' Γt' : Ctx} {s : XStmt C Γ Γ'} {th' : Thin Γ' Γt'}
    {s' : Prog C Γt Γt'} {may : Bool} (h : XStmt.lower th f s = .ok ⟨Γt', th', s', may⟩) :
    Hidden th' (f.ext s'.ext) :=
  hf.over (XStmt.lower_over h)

/-- Kept past locals only the target has. -/
theorem past (hf : Hidden th f) {Δ : Ctx} (h : Ext Γt Δ) :
    Hidden (th.trans (Thin.ofExt h)) (f.ext h) :=
  hf.ext fun _ hi => hi.past h

/-- **A loop's flags**: the outer `return` and the new `break` and `continue`. -/
theorem inner (hf : Hidden th f) : Hidden (XLower.past th) (XLower.inner f) := by
  constructor
  · exact hf.ret.drop.drop.drop
  all_goals intro _ _ h; cases h
  · exact (Thin.Drops.here th).drop.drop
  · exact (Thin.Drops.here _).drop
  all_goals simp only [XLower.inner, Idx.toNat, ne_eq, Nat.reduceAdd, Nat.reduceEqDiff,
    not_false_eq_true]

/-- A loop's flags past the locals of its condition prefix or lowered body. -/
theorem inner_past (hf : Hidden th f) {Δ : Ctx} (h : Ext (loopCtx Γt) Δ) :
    Hidden ((XLower.past th).trans (Thin.ofExt h)) ((XLower.inner f).ext h) :=
  hf.inner.past h

end Hidden

/-- The `go` flag, too, is hidden past any locals, and different from the
loop's other flags. -/
theorem go_hidden (th : Thin Γ Γt) (f : Flags Γt) {Δ : Ctx} (h : Ext (loopCtx Γt) Δ) :
    ((past th).trans (Thin.ofExt h)).Drops (go.ext h) ∧
      ((inner f).ext h).ret.toNat ≠ (go.ext h).toNat ∧
      ∀ {b k}, ((inner f).ext h).loop = some (b, k) →
        b.toNat ≠ (go.ext h).toNat ∧ k.toNat ≠ (go.ext h).toNat := by
  have hn (j : Idx (.val .bool :: .val .bool :: Γt) (.val .bool)) :
      (Idx.there j : Idx (loopCtx Γt) _).toNat ≠ (go (Γ := Γt)).toNat := by
    simp only [go, Idx.toNat, ne_eq, Nat.add_one_ne_zero, not_false_eq_true]
  refine ⟨(Thin.Drops.here _).past h, Idx.toNat_ext_ne (hn _) h, fun hl => ?_⟩
  cases hl
  exact ⟨Idx.toNat_ext_ne (hn _) h, Idx.toNat_ext_ne (hn _) h⟩

end XLower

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
  XStmt.lower_stmt.2 rfl

theorem branch_lower (C : Contract) :
    XStmt.lower (.keep th) f₁ (branch C) = .ok ⟨Δ, .keep th, branchT C, true⟩ :=
  XStmt.lower_ite.2 ⟨⟨_, _⟩, ⟨_, _⟩,
    (XProg.lower_cons_true (XStmt.lower_brk.2 ⟨_, _, rfl, rfl⟩)).2 ⟨_, XProg.lower_nil.2 rfl, rfl⟩,
    XProg.lower_nil.2 rfl, rfl⟩

/-- The declaration joined directly, the last statement under the guard. -/
theorem seq_lower (C : Contract) :
    XProg.lower th f (seq C) =
      .ok ⟨Δ, (declT C).join ((branchT C).join (guard f₁ (one (after C _))))⟩ :=
  (XProg.lower_cons_false (decl_lower C)).2 ⟨_, (XProg.lower_cons_true (branch_lower C)).2
    ⟨_, (XProg.lower_cons_false (XStmt.lower_stmt.2 rfl)).2 ⟨_, XProg.lower_nil.2 rfl, rfl⟩, rfl⟩,
    rfl⟩

/-- The declaration's scope ends together on both sides. -/
example (C : Contract) : Thin.Over (decl C).ext th (declT C).ext (.keep th) :=
  XStmt.lower_over (decl_lower C)

/-- The branch pushes nothing on either side. -/
example (C : Contract) : Thin.Over .refl (.keep th) (branchT C).ext (.keep th) :=
  XStmt.lower_over (branch_lower C)

theorem hidden : Hidden th f := Hidden.init.inner

/-- After the declaration and after the branch the flags are hidden; they are
the locals 4, 3 and 2, and `x` is read at 0. -/
example (C : Contract) : Hidden (.keep th) f₁ ∧ Hidden (.keep th) (f₁.ext (branchT C).ext) ∧
    f₁.ret.toNat = 4 ∧ f₁.loop.map (fun p => (p.1.toNat, p.2.toNat)) = some (3, 2) ∧
    ((.here : Idx [.val .uint] (.val .uint)).wk (.keep th)).toNat = 0 :=
  have h₁ : Hidden (.keep th) f₁ := hidden.lower (decl_lower C)
  ⟨h₁, h₁.lower (branch_lower C), rfl, rfl, rfl⟩

end LowerShapeCheck

end Solidity

/-- info: 'Solidity.XStmt.lower_stmt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_stmt
/-- info: 'Solidity.XStmt.lower_ite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_ite
/-- info: 'Solidity.XStmt.lower_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_block
/-- info: 'Solidity.XStmt.lower_brk' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_brk
/-- info: 'Solidity.XStmt.lower_cont' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_cont
/-- info: 'Solidity.XStmt.lower_ret' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_ret
/-- info: 'Solidity.XStmt.lower_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_false
/-- info: 'Solidity.XProg.lower_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_nil
/-- info: 'Solidity.XProg.lower_cons_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.lower_cons_false
/-- info: 'Solidity.XProg.lower_cons_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.lower_cons_true
/-- info: 'Solidity.XProg.lower_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.lower_cons
/-- info: 'Solidity.XStmt.lower_over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_over
/-- info: 'Solidity.XLower.Hidden.init' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.XLower.Hidden.init
/-- info: 'Solidity.XLower.Hidden.lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Hidden.lower
/-- info: 'Solidity.XLower.Hidden.inner' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Hidden.inner
/-- info: 'Solidity.XLower.Hidden.past' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Hidden.past
/-- info: 'Solidity.XLower.Hidden.inner_past' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Hidden.inner_past
/-- info: 'Solidity.XLower.go_hidden' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.go_hidden
/-- info: 'Solidity.LowerShapeCheck.seq_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.LowerShapeCheck.seq_lower
/-- info: 'Solidity.LowerShapeCheck.hidden' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.LowerShapeCheck.hidden
