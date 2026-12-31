import Solidity.Semantics.Surface.Lower

/-!
# A lowered surface body has no stray jump

A loop never ends by `break` or `continue` (`XRun.loop_noStray`,
`XRun.doWhile_noStray`), and what lowers outside every loop does not either
(`XStmt.lower_noStray`, `XProg.lower_noStray`).  So where `XProg.lowerLoops`
succeeds, `XProg.runTop` only sees a halt, a normal end or a `return`
(`XProg.lowerLoops_runTop`).  Nothing here is about the run of the lowered
statement.
-/

namespace Solidity

variable {C : Contract}

namespace XRun

variable {H : HTy} {Γ Γ' : Ctx}

/-- The run does not end by a `break` or `continue`: its only jump is `return`. -/
def NoStray (r : TRes (XOut C H Γ Γ')) : Prop :=
  ∀ (j : Jump) (o : Out C H Γ), r = .ok (.jump j o) → j = .ret

/-- `NoStray` spelled out: neither jump is an outcome. -/
theorem noStray_iff {r : TRes (XOut C H Γ Γ')} :
    NoStray r ↔ (∀ o, r ≠ .ok (.jump .brk o)) ∧ (∀ o, r ≠ .ok (.jump .cont o)) := by
  constructor
  · exact fun h => ⟨fun o e => (nomatch h _ o e), fun o e => (nomatch h _ o e)⟩
  · rintro ⟨hb, hc⟩ (_ | _ | _) o e
    · exact absurd e (hb o)
    · exact absurd e (hc o)
    · rfl

theorem leave_noStray (r : TRes (Out C H Γ × Stop)) : NoStray (leave r) := by
  intro j o h
  rcases r with e | ⟨o', _ | _ | _⟩ <;> cases h
  rfl

/-- A `for`/`while` loop catches its body's `break` and `continue`. -/
theorem loop_noStray {Γc Γ₁ Γu : Ctx} (hc : Ext Γ Γc) (pre : TStep C Γ Γc)
    (c : Val C Γc .bool) (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hu : Ext Γ Γu)
    (u : TStep C Γ Γu) (σ : State C Γ) : NoStray (loop hc pre c h₁ body hu u σ) :=
  leave_noStray _

/-- A `do … while` loop catches its body's `break` and `continue`. -/
theorem doWhile_noStray {Γ₁ Γc : Ctx} (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc)
    (pre : TStep C Γ Γc) (c : Val C Γc .bool) (σ : State C Γ) :
    NoStray (doWhile h₁ body hc pre c σ) :=
  leave_noStray _

theorem scope_noStray {Γ₁ : Ctx} (h : Ext Γ Γ₁) {r : TRes (XOut C H Γ Γ₁)}
    (hr : NoStray r) : NoStray (scope h r) := by
  intro j o e
  rcases r with _ | _ | ⟨j', o'⟩ <;> cases e
  exact hr _ _ rfl

theorem ite_noStray {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) {thn : XStep C Γ Γ₁}
    (h₂ : Ext Γ Γ₂) {els : XStep C Γ Γ₂} (σ : State C Γ) (ht : NoStray (thn σ))
    (he : NoStray (els σ)) : NoStray (ite c h₁ thn h₂ els σ) := by
  simp only [ite]
  cases c.evalT σ with
  | error e => exact fun _ _ h => nomatch h
  | ok v =>
    show NoStray (if boolT v then scope h₁ (thn σ) else scope h₂ (els σ))
    split
    · exact scope_noStray h₁ ht
    · exact scope_noStray h₂ he

theorem seq_noStray {Γ₁ Γ₂ : Ctx} (h : Ext Γ Γ₁) {s : XStep C Γ Γ₁} {P : XStep C Γ₁ Γ₂}
    (σ : State C Γ) (hs : NoStray (s σ)) (hP : ∀ σ', NoStray (P σ')) :
    NoStray (seq h s P σ) := by
  intro j o e
  simp only [seq] at e
  split at e
  · cases e
  · next h' => cases e; exact hs _ _ h'
  · split at e
    · cases e
    · cases e
    · next h' => cases e; exact hP _ _ _ h'

end XRun

/-- A successful bind's first part succeeded. -/
private theorem bind_ok {ε α β : Type _} {x : Except ε α} {k : α → Except ε β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual

/-- A statement that lowers outside every loop does not end by `break` or
`continue`. -/
theorem XStmt.lower_noStray {Γ Γt : Ctx} (th : Thin Γ Γt) (f : XLower.Flags Γt)
    (hf : f.loop = none) : {Γ' : Ctx} → (s : XStmt C Γ Γ') →
    {r : (Γt' : Ctx) × Thin Γ' Γt' × Prog C Γt Γt' × Bool} → s.lower th f = .ok r →
    (σ : State C Γ) → XRun.NoStray (s.run σ)
  | _, .stmt s, _, _, σ => by
    intro j o e
    simp only [XStmt.run, XRun.stmt] at e
    cases h : s.runR σ <;> rw [h] at e <;> cases e
  | _, .ite c thn els, _, h, σ => by
    simp only [XStmt.lower] at h
    obtain ⟨_, ht, h⟩ := bind_ok h
    obtain ⟨_, he, _⟩ := bind_ok h
    simp only [XStmt.run]
    exact XRun.ite_noStray c _ _ σ (XProg.lower_noStray th f hf thn ht σ)
      (XProg.lower_noStray th f hf els he σ)
  | _, .block body, _, h, σ => by
    simp only [XStmt.lower] at h
    obtain ⟨_, hb, _⟩ := bind_ok h
    simp only [XStmt.run]
    exact XRun.scope_noStray _ (XProg.lower_noStray th f hf body hb σ)
  | _, .brk, _, h, _ => by
    simp only [XStmt.lower, hf] at h
    cases h
  | _, .cont, _, h, _ => by
    simp only [XStmt.lower, hf] at h
    cases h
  | _, .ret, _, _, _ => by
    intro j o e
    simp only [XStmt.run, XRun.jump] at e
    cases e
    rfl
  | _, .loop .., _, _, σ => by
    simp only [XStmt.run]
    exact XRun.loop_noStray _ _ _ _ _ _ _ σ
  | _, .doWhile .., _, _, σ => by
    simp only [XStmt.run]
    exact XRun.doWhile_noStray _ _ _ _ _ σ

/-- A sequence that lowers outside every loop does not end by `break` or
`continue`: its rest is lowered with the flags extended, still outside. -/
theorem XProg.lower_noStray {Γ Γt : Ctx} (th : Thin Γ Γt) (f : XLower.Flags Γt)
    (hf : f.loop = none) : {Δ : Ctx} → (P : XProg C Γ Δ) →
    {r : (Γt' : Ctx) × Prog C Γt Γt'} → P.lower th f = .ok r →
    (σ : State C Γ) → XRun.NoStray (P.run σ)
  | _, .nil, _, _, _ => by
    intro j o e
    simp only [XProg.run] at e
    cases e
  | _, .cons s P, _, h, σ => by
    simp only [XProg.lower] at h
    obtain ⟨⟨_, th₁, s', _⟩, hs, h⟩ := bind_ok h
    obtain ⟨_, hP, _⟩ := bind_ok h
    simp only [XProg.run]
    exact XRun.seq_noStray _ σ (XStmt.lower_noStray th f hf s hs σ)
      (XProg.lower_noStray th₁ (f.ext s'.ext)
        (by simp only [XLower.Flags.ext, hf, Option.map]) P hP)

end

section Top

variable {Γ Δ : Ctx} {X : XProg C Γ Δ} {s : Stmt C Γ Γ}

/-- **No stray jump**: every jump of a body that lowers is a `return`. -/
theorem XProg.lowerLoops_noStray (h : X.lowerLoops = .ok s) (σ : State C Γ) :
    XRun.NoStray (X.run σ) := by
  simp only [XProg.lowerLoops] at h
  obtain ⟨_, hb, _⟩ := bind_ok h
  exact X.lower_noStray _ _ rfl hb σ

/-- **The outcomes of a body that lowers**: it halts, ends normally with its
locals popped, or ends by `return`. -/
theorem XProg.lowerLoops_runTop (h : X.lowerLoops = .ok s) (σ : State C Γ) :
    (∃ e, X.run σ = .error e ∧ X.runTop σ = .error e) ∨
    (∃ o, X.run σ = .ok (.normal o) ∧ X.runTop σ = .ok (Out.drop X.ext o)) ∨
    (∃ o, X.run σ = .ok (.jump .ret o) ∧ X.runTop σ = .ok o) := by
  have hj := XProg.lowerLoops_noStray h σ
  simp only [XProg.runTop]
  cases hr : X.run σ with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok x =>
    cases x with
    | normal o => exact .inr (.inl ⟨o, rfl, rfl⟩)
    | jump j o =>
      cases hj j o hr
      exact .inr (.inr ⟨o, rfl, rfl⟩)

end Top

/-! ## Checked instances -/

namespace SurfaceJumpChecks

private def C0 : Contract := {vars := []}

/-- `if (true) { break; }`. -/
private def brkIf : XProg C0 [] [] :=
  .cons (.ite (.simple (.bool true)) (.cons .brk .nil) .nil) .nil

/-- Outside a loop it is refused, though its run does end by `break`. -/
example : brkIf.lowerLoops = .error "break outside a loop" := rfl

example (σ : State C0 []) : ¬ XRun.NoStray (brkIf.run σ) :=
  fun h => nomatch h .brk ⟨σ, List.prefix_refl _⟩ rfl

/-- `while (true) { if (true) { break; } }`. -/
private def brkLoop : XProg C0 [] [] :=
  .cons (.loop .auto .nil (.simple (.bool true)) brkIf .nil) .nil

/-- Inside a loop it is accepted, so the loop's run has no stray jump. -/
private theorem brkLoop_lowers : ∃ s, brkLoop.lowerLoops = .ok s := ⟨_, rfl⟩

example (σ : State C0 []) : XRun.NoStray (brkLoop.run σ) :=
  let ⟨_, h⟩ := brkLoop_lowers
  XProg.lowerLoops_noStray h σ

end SurfaceJumpChecks

/-- info: 'Solidity.XProg.lowerLoops_runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.lowerLoops_runTop

end Solidity
