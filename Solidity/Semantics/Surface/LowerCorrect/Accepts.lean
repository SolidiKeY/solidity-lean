import Solidity.Semantics.Surface.Lower

/-!
# The loop lowering refuses exactly the stray jumps

A jump is *stray* when it is a `break` or `continue` outside every loop
(`XStmt.strayJump`, `XProg.strayJump`).  The lowering decides just that
(`XStmt.lower_decides`, `XProg.lower_decides`): inside a loop it always
succeeds, outside it succeeds iff there is no stray jump, and an error is one
of its two texts.  So the premise of `LowerLoopsCorrect` holds of a body
iff the body has no stray jump (`XProg.lowerLoops_ok_iff`).  Nothing here is
about runs.
-/

namespace Solidity

variable {C : Contract}

/-! ## Stray jumps -/

mutual

/-- A `break` or `continue` of the statement is outside all its loops. -/
def XStmt.strayJump : {Γ Γ' : Ctx} → XStmt C Γ Γ' → Bool
  | _, _, .stmt _ | _, _, .ret | _, _, .loop .. | _, _, .doWhile .. => false
  | _, _, .brk | _, _, .cont => true
  | _, _, .ite _ thn els => thn.strayJump || els.strayJump
  | _, _, .block body => body.strayJump

/-- A `break` or `continue` of the sequence is outside all its loops. -/
def XProg.strayJump : {Γ Γ' : Ctx} → XProg C Γ Γ' → Bool
  | _, _, .nil => false
  | _, _, .cons s P => s.strayJump || P.strayJump

end

/-! ## The lowering decides them -/

namespace XLower

/-- `r` is an error iff `bad`, and then with one of the two refusal texts. -/
def Decides {α : Type} (bad : Bool) : Except String α → Prop
  | .ok _ => bad = false
  | .error e => bad = true ∧ (e = "break outside a loop" ∨ e = "continue outside a loop")

theorem Decides.bind {α β : Type} {b b' : Bool} {r : Except String α} {g : α → Except String β}
    (hr : Decides b r) (hg : ∀ a, Decides b' (g a)) : Decides (b || b') (r >>= g) := by
  match r, hr with
  | .ok a, hr => cases (hr : b = false); exact hg a
  | .error _, hr => exact ⟨by rw [hr.1, Bool.true_or], hr.2⟩

theorem Decides.ok_iff {α : Type} {b : Bool} {r : Except String α} (h : Decides b r) :
    (∃ a, r = .ok a) ↔ b = false := by
  match r, h with
  | .ok a, h => exact ⟨fun _ => h, fun _ => ⟨a, rfl⟩⟩
  | .error _, h => exact ⟨nofun, fun hb => nomatch hb.symm.trans h.1⟩

end XLower

open XLower

mutual

/-- **A statement's lowering is refused iff no loop is around it and it has a
stray jump.** -/
theorem XStmt.lower_decides {Γ Γt : Ctx} (th : Thin Γ Γt) (f : Flags Γt) :
    {Γ' : Ctx} → (s : XStmt C Γ Γ') → Decides (f.loop.isNone && s.strayJump) (s.lower th f)
  | _, .stmt _ => Bool.and_false _
  | _, .ret => Bool.and_false _
  | _, .brk => by
    unfold XStmt.lower
    split <;> rename_i h <;> rw [h]
    · rfl
    · exact ⟨rfl, .inl rfl⟩
  | _, .cont => by
    unfold XStmt.lower
    split <;> rename_i h <;> rw [h]
    · rfl
    · exact ⟨rfl, .inr rfl⟩
  | _, .ite _ thn els => by
    unfold XStmt.lower XStmt.strayJump
    rw [Bool.and_or_distrib_left, ← Bool.or_false (_ && els.strayJump)]
    exact (thn.lower_decides th f).bind fun _ => (els.lower_decides th f).bind fun _ => rfl
  | _, .block body => by
    unfold XStmt.lower XStmt.strayJump
    rw [← Bool.or_false (_ && _)]
    exact (body.lower_decides th f).bind fun _ => rfl
  | _, .loop _ _ _ body _ => by
    unfold XStmt.lower XStmt.strayJump
    rw [Bool.and_false]
    exact (body.lower_decides _ _).bind (b' := false) fun _ => rfl
  | _, .doWhile _ body _ _ => by
    unfold XStmt.lower XStmt.strayJump
    rw [Bool.and_false]
    exact (body.lower_decides _ _).bind (b' := false) fun _ => rfl

/-- **A sequence's lowering is refused iff no loop is around it and it has a
stray jump.** -/
theorem XProg.lower_decides {Γ Γt : Ctx} (th : Thin Γ Γt) (f : Flags Γt) :
    {Δ : Ctx} → (P : XProg C Γ Δ) → Decides (f.loop.isNone && P.strayJump) (P.lower th f)
  | _, .nil => Bool.and_false _
  | _, .cons s P => by
    unfold XProg.lower XProg.strayJump
    rw [Bool.and_or_distrib_left]
    refine (s.lower_decides th f).bind fun ⟨_, th₁, s', may⟩ => ?_
    have hP := P.lower_decides th₁ (f.ext s'.ext)
    rw [show (f.ext s'.ext).loop.isNone = f.loop.isNone from Option.isNone_map] at hP
    rw [← Bool.or_false (_ && _)]
    exact hP.bind fun _ => by cases may <;> rfl

end

/-! ## Inside and outside a loop -/

/-- Inside a loop every statement lowers. -/
theorem XStmt.lower_ok_of_loop {Γ Γt Γ' : Ctx} (th : Thin Γ Γt) (f : Flags Γt)
    (hf : f.loop.isSome) (s : XStmt C Γ Γ') : ∃ r, s.lower th f = .ok r :=
  (s.lower_decides th f).ok_iff.2 (by rw [Option.isNone_eq_false_iff.2 hf, Bool.false_and])

/-- Inside a loop every sequence lowers. -/
theorem XProg.lower_ok_of_loop {Γ Γt Δ : Ctx} (th : Thin Γ Γt) (f : Flags Γt)
    (hf : f.loop.isSome) (P : XProg C Γ Δ) : ∃ r, P.lower th f = .ok r :=
  (P.lower_decides th f).ok_iff.2 (by rw [Option.isNone_eq_false_iff.2 hf, Bool.false_and])

/-- Outside every loop a statement lowers iff it has no stray jump. -/
theorem XStmt.lower_ok_iff {Γ Γt Γ' : Ctx} (th : Thin Γ Γt) (f : Flags Γt)
    (hf : f.loop = none) (s : XStmt C Γ Γ') :
    (∃ r, s.lower th f = .ok r) ↔ s.strayJump = false := by
  have h := (s.lower_decides th f).ok_iff
  rwa [hf] at h

/-- Outside every loop a sequence lowers iff it has no stray jump. -/
theorem XProg.lower_ok_iff {Γ Γt Δ : Ctx} (th : Thin Γ Γt) (f : Flags Γt)
    (hf : f.loop = none) (P : XProg C Γ Δ) :
    (∃ r, P.lower th f = .ok r) ↔ P.strayJump = false := by
  have h := (P.lower_decides th f).ok_iff
  rwa [hf] at h

/-! ## The whole pass -/

/-- The pass is refused iff the body has a stray jump. -/
theorem XProg.lowerLoops_decides {Γ Δ : Ctx} (X : XProg C Γ Δ) :
    Decides X.strayJump X.lowerLoops := by
  rw [← Bool.or_false X.strayJump]
  exact (X.lower_decides (.drop .refl) ⟨.here, none⟩).bind fun _ => rfl

/-- **The typed loop lowering succeeds iff the body has no stray jump.** -/
theorem XProg.lowerLoops_ok_iff {Γ Δ : Ctx} (X : XProg C Γ Δ) :
    (∃ s, X.lowerLoops = .ok s) ↔ X.strayJump = false :=
  X.lowerLoops_decides.ok_iff

/-- **Its only errors are the two refusal texts.** -/
theorem XProg.lowerLoops_error {Γ Δ : Ctx} {X : XProg C Γ Δ} {e : String}
    (h : X.lowerLoops = .error e) :
    e = "break outside a loop" ∨ e = "continue outside a loop" := by
  have hd := X.lowerLoops_decides
  rw [h] at hd
  exact hd.2

/-! ## Checked instances -/

namespace AcceptsCheck

def C0 : Contract := {vars := []}

/-- `if (true) { continue; }`. -/
def contIf : XProg C0 [] [] :=
  .cons (.ite (.simple (.bool true)) (.cons .cont .nil) .nil) .nil

/-- Outside every loop it is refused. -/
theorem contIf_refused : contIf.lowerLoops = .error "continue outside a loop" := rfl

/-- `do { if (true) { continue; } } while (false);` is accepted. -/
theorem contIf_doWhile_accepted :
    ∃ s, (XProg.cons (.doWhile .auto contIf .nil (.simple (.bool false))) .nil).lowerLoops = .ok s :=
  (XProg.lowerLoops_ok_iff _).2 rfl

/-- `return;` outside every loop is accepted. -/
theorem ret_accepted : ∃ s, (XProg.cons .ret .nil : XProg C0 [] []).lowerLoops = .ok s :=
  (XProg.lowerLoops_ok_iff _).2 rfl

end AcceptsCheck

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.XStmt.lower_ok_of_loop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_ok_of_loop
/-- info: 'Solidity.XProg.lower_ok_of_loop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_ok_of_loop
/-- info: 'Solidity.XStmt.lower_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.lower_ok_iff
/-- info: 'Solidity.XProg.lower_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lower_ok_iff
/-- info: 'Solidity.XProg.lowerLoops_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lowerLoops_ok_iff
/-- info: 'Solidity.XProg.lowerLoops_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lowerLoops_error
/-- info: 'Solidity.AcceptsCheck.contIf_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.AcceptsCheck.contIf_refused
/-- info: 'Solidity.AcceptsCheck.contIf_doWhile_accepted' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.AcceptsCheck.contIf_doWhile_accepted
/-- info: 'Solidity.AcceptsCheck.ret_accepted' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.AcceptsCheck.ret_accepted
