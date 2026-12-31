import Solidity.Semantics.DeferredSource
import Solidity.Semantics.Surface.Lower

/-!
# Lowered sequences: their shape and their runs

What `XProg.lower` makes of a sequence, how the two joined sequences it makes
run, and how the surface sequence runs.  No relation between surface and target
states, and no claim about when `clear` is true: it is a hypothesis here.

* Shape: `XProg.lower_nil`, `XProg.lower_cons_ok_iff`; the locals a guarded
  rest leaves, `XLower.guard_ext`, `XLower.join_guard_ext`.
* Target, any rest `Q` (guarded or not): `XLower.join_run_head_halt`,
  `XLower.join_run_head_ok`, `XLower.join_run_rest_ok`,
  `XLower.join_run_rest_halt`.
* Target, guarded rest: `XLower.guard_run_true`, `XLower.guard_run_false`,
  `XLower.join_guard_run_true`, `XLower.join_guard_run_rest_ok`,
  `XLower.join_guard_run_rest_halt`, `XLower.join_guard_run_false`.  A halt of
  the head is `XLower.join_run_head_halt`.
* Source: `XProg.run_nil`, `XProg.run_cons`, `XProg.run_cons_halt`,
  `XProg.run_cons_jump`, `XProg.run_cons_normal_ok`,
  `XProg.run_cons_normal_jump`, `XProg.run_cons_normal_halt`.
-/

namespace Solidity

variable {C : Contract}

/-! ## Shape -/

/-- The empty sequence lowers to the empty sequence. -/
theorem XProg.lower_nil {Γ Γt : Ctx} (th : Thin Γ Γt) (f : XLower.Flags Γt) :
    XProg.lower th f (.nil : XProg C Γ Γ) = .ok ⟨Γt, .nil⟩ := rfl

/-- **A sequence lowers to `r` exactly when** its head lowers to some `s'`, its
rest lowers past `s'` to some `P'`, and `r` is `s'` then `P'`, guarded when the
head may set a flag. -/
theorem XProg.lower_cons_ok_iff {Γ Γt Γ₁ Δ : Ctx} {th : Thin Γ Γt} {f : XLower.Flags Γt}
    {s : XStmt C Γ Γ₁} {P : XProg C Γ₁ Δ} {r : (Γt' : Ctx) × Prog C Γt Γt'} :
    XProg.lower th f (.cons s P) = .ok r ↔
      ∃ (Γ₁' : Ctx) (th₁ : Thin Γ₁ Γ₁') (s' : Prog C Γt Γ₁') (may : Bool)
        (Γt' : Ctx) (P' : Prog C Γ₁' Γt'),
        XStmt.lower th f s = .ok ⟨Γ₁', th₁, s', may⟩ ∧
        XProg.lower th₁ (f.ext s'.ext) P = .ok ⟨Γt', P'⟩ ∧
        r = if may then ⟨Γ₁', s'.join (XLower.guard (f.ext s'.ext) P')⟩
          else ⟨Γt', s'.join P'⟩ := by
  rw [XProg.lower]
  constructor
  · intro h
    cases hs : XStmt.lower th f s with
    | error e => rw [hs] at h; cases h
    | ok a =>
      obtain ⟨Γ₁', th₁, s', may⟩ := a
      rw [hs] at h
      dsimp only [bind, Except.bind] at h
      cases hP : XProg.lower th₁ (f.ext s'.ext) P with
      | error e => rw [hP] at h; cases h
      | ok b =>
        obtain ⟨Γt', P'⟩ := b
        rw [hP] at h
        refine ⟨Γ₁', th₁, s', may, Γt', P', rfl, hP, ?_⟩
        cases may <;> cases h <;> rfl
  · rintro ⟨Γ₁', th₁, s', may, Γt', P', hs, hP, rfl⟩
    rw [hs]
    dsimp only [bind, Except.bind]
    rw [hP]
    cases may <;> rfl

namespace XLower

variable {Γ Γ₁ Γ₂ : Ctx}

/-- A guarded rest leaves no local. -/
theorem guard_ext (g : Flags Γ) (P : Prog C Γ Γ₁) : (guard g P).ext = .refl := rfl

/-- A sequence with a guarded rest leaves the locals of its head. -/
theorem join_guard_ext (s : Prog C Γ Γ₁) (g : Flags Γ₁) (P : Prog C Γ₁ Γ₂) :
    (s.join (guard g P)).ext = s.ext := by
  rw [DeferredSource.join_ext]; rfl

/-! ## Target runs: any rest -/

/-- A halt of the head halts the sequence, whatever the rest, guarded or not. -/
theorem join_run_head_halt {s : Prog C Γ Γ₁} {σ : State C Γ} {e : THalt}
    (h : s.run σ = .error e) (Q : Prog C Γ₁ Γ₂) : (s.join Q).run σ = .error e := by
  rw [DeferredSource.join_run, TRun.seq, show s.runR σ = _ from h]

/-- After a head that ends in `o`, the rest runs from `o`'s state. -/
theorem join_run_head_ok {s : Prog C Γ Γ₁} {σ : State C Γ} {o : Out C σ.H Γ₁}
    (h : s.run σ = .ok o) (Q : Prog C Γ₁ Γ₂) :
    (s.join Q).run σ = (Q.run o.st).map o.cat := by
  rw [DeferredSource.join_run, TRun.seq, show s.runR σ = _ from h]; rfl

/-- Head and rest end: the rest's state, over both heap growths. -/
theorem join_run_rest_ok {s : Prog C Γ Γ₁} {Q : Prog C Γ₁ Γ₂} {σ : State C Γ}
    {o : Out C σ.H Γ₁} {o' : Out C o.st.H Γ₂}
    (h : s.run σ = .ok o) (hQ : Q.run o.st = .ok o') : (s.join Q).run σ = .ok (o.cat o') := by
  rw [join_run_head_ok h, hQ]; rfl

/-- A halt of the rest halts the sequence. -/
theorem join_run_rest_halt {s : Prog C Γ Γ₁} {Q : Prog C Γ₁ Γ₂} {σ : State C Γ}
    {o : Out C σ.H Γ₁} {e : THalt}
    (h : s.run σ = .ok o) (hQ : Q.run o.st = .error e) : (s.join Q).run σ = .error e := by
  rw [join_run_head_ok h, hQ]; rfl

/-! ## Target runs: a guarded rest -/

/-- No flag set: the guarded rest runs, its locals popped. -/
theorem guard_run_true {g : Flags Γ} {σ : State C Γ}
    (hg : (clear (C := C) g).evalT σ = .ok true) (P : Prog C Γ Γ₁) :
    (guard g P).run σ = (P.run σ).map (Out.drop P.ext) := by
  show TRun.seq (TRun.ite (clear g) P.ext P.runR .refl TRun.nil) TRun.nil σ = _
  rw [TRun.seq, TRun.ite_eval, hg]
  dsimp only [Prog.run]
  cases P.runR σ <;> rfl

/-- A flag set: the guarded rest is skipped, the state kept. -/
theorem guard_run_false {g : Flags Γ} {σ : State C Γ}
    (hg : (clear (C := C) g).evalT σ = .ok false) (P : Prog C Γ Γ₁) :
    (guard g P).run σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  show TRun.seq (TRun.ite (clear g) P.ext P.runR .refl TRun.nil) TRun.nil σ = _
  rw [TRun.seq, TRun.ite_eval, hg]
  rfl

section Guarded

variable {s : Prog C Γ Γ₁} {g : Flags Γ₁} {σ : State C Γ} {o : Out C σ.H Γ₁}

/-- **No flag set after the head**: the rest runs from its state, the rest's
locals popped. -/
theorem join_guard_run_true (h : s.run σ = .ok o)
    (hg : (clear (C := C) g).evalT o.st = .ok true) (P : Prog C Γ₁ Γ₂) :
    (s.join (guard g P)).run σ = (P.run o.st).map fun o' => Out.drop P.ext (o.cat o') := by
  rw [join_run_head_ok h, guard_run_true hg]
  cases P.run o.st <;> rfl

/-- No flag set after the head, and the rest ends. -/
theorem join_guard_run_rest_ok {P : Prog C Γ₁ Γ₂} {o' : Out C o.st.H Γ₂} (h : s.run σ = .ok o)
    (hg : (clear (C := C) g).evalT o.st = .ok true) (hP : P.run o.st = .ok o') :
    (s.join (guard g P)).run σ = .ok (Out.drop P.ext (o.cat o')) := by
  rw [join_guard_run_true h hg, hP]; rfl

/-- No flag set after the head, and the rest halts. -/
theorem join_guard_run_rest_halt {P : Prog C Γ₁ Γ₂} {e : THalt} (h : s.run σ = .ok o)
    (hg : (clear (C := C) g).evalT o.st = .ok true) (hP : P.run o.st = .error e) :
    (s.join (guard g P)).run σ = .error e := by
  rw [join_guard_run_true h hg, hP]; rfl

/-- **A flag set after the head**: the rest is skipped, the head's outcome kept. -/
theorem join_guard_run_false (h : s.run σ = .ok o)
    (hg : (clear (C := C) g).evalT o.st = .ok false) (P : Prog C Γ₁ Γ₂) :
    (s.join (guard g P)).run σ = .ok o := by
  rw [join_run_head_ok h, guard_run_false hg]; rfl

end Guarded

end XLower

/-! ## Source runs -/

namespace XProg

variable {Γ Γ₁ Γ₂ : Ctx}

/-- The empty sequence ends normally, the state unchanged. -/
theorem run_nil (σ : State C Γ) :
    (XProg.nil : XProg C Γ Γ).run σ = .ok (.normal ⟨σ, List.prefix_refl _⟩) := rfl

/-- A sequence runs as `XRun.seq` of its head and its rest. -/
theorem run_cons (s : XStmt C Γ Γ₁) (P : XProg C Γ₁ Γ₂) :
    (XProg.cons s P).run = XRun.seq s.ext s.run P.run := rfl

variable {s : XStmt C Γ Γ₁} {σ : State C Γ}

/-- A halt of the head halts the sequence. -/
theorem run_cons_halt {e : THalt} (h : s.run σ = .error e) (P : XProg C Γ₁ Γ₂) :
    (XProg.cons s P).run σ = .error e := by
  rw [run_cons, XRun.seq, h]

/-- A jump of the head skips the rest. -/
theorem run_cons_jump {j : Jump} {o : Out C σ.H Γ} (h : s.run σ = .ok (.jump j o))
    (P : XProg C Γ₁ Γ₂) : (XProg.cons s P).run σ = .ok (.jump j o) := by
  rw [run_cons, XRun.seq, h]

variable {P : XProg C Γ₁ Γ₂} {o : Out C σ.H Γ₁}

/-- Head and rest end normally: the rest's state, over both heap growths. -/
theorem run_cons_normal_ok {o' : Out C o.st.H Γ₂} (h : s.run σ = .ok (.normal o))
    (hP : P.run o.st = .ok (.normal o')) :
    (XProg.cons s P).run σ = .ok (.normal (o.cat o')) := by
  rw [run_cons, XRun.seq, h]; dsimp only; rw [hP]

/-- After a normal head, a jump of the rest pops the head's locals. -/
theorem run_cons_normal_jump {j : Jump} {o' : Out C o.st.H Γ₁} (h : s.run σ = .ok (.normal o))
    (hP : P.run o.st = .ok (.jump j o')) :
    (XProg.cons s P).run σ = .ok (.jump j (Out.drop s.ext (o.cat o'))) := by
  rw [run_cons, XRun.seq, h]; dsimp only; rw [hP]

/-- After a normal head, a halt of the rest halts the sequence. -/
theorem run_cons_normal_halt {e : THalt} (h : s.run σ = .ok (.normal o))
    (hP : P.run o.st = .error e) : (XProg.cons s P).run σ = .error e := by
  rw [run_cons, XRun.seq, h]; dsimp only; rw [hP]

end XProg

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.XProg.lower_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_nil
/-- info: 'Solidity.XProg.lower_cons_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_cons_ok_iff
/-- info: 'Solidity.XLower.guard_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.guard_ext
/-- info: 'Solidity.XLower.join_guard_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.join_guard_ext
/-- info: 'Solidity.XLower.join_run_head_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_run_head_halt
/-- info: 'Solidity.XLower.join_run_head_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_run_head_ok
/-- info: 'Solidity.XLower.join_run_rest_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_run_rest_ok
/-- info: 'Solidity.XLower.join_run_rest_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_run_rest_halt
/-- info: 'Solidity.XLower.guard_run_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.guard_run_true
/-- info: 'Solidity.XLower.guard_run_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.guard_run_false
/-- info: 'Solidity.XLower.join_guard_run_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_guard_run_true
/-- info: 'Solidity.XLower.join_guard_run_rest_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_guard_run_rest_ok
/-- info: 'Solidity.XLower.join_guard_run_rest_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_guard_run_rest_halt
/-- info: 'Solidity.XLower.join_guard_run_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_guard_run_false
/-- info: 'Solidity.XProg.run_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_nil
/-- info: 'Solidity.XProg.run_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_cons
/-- info: 'Solidity.XProg.run_cons_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_cons_halt
/-- info: 'Solidity.XProg.run_cons_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_cons_jump
/-- info: 'Solidity.XProg.run_cons_normal_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_cons_normal_ok
/-- info: 'Solidity.XProg.run_cons_normal_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_cons_normal_jump
/-- info: 'Solidity.XProg.run_cons_normal_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_cons_normal_halt
