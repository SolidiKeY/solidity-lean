import Solidity.Semantics.Surface.Lower

/-!
# Loop annotations change neither the surface run nor the lowered run

`XStmt.AnnEq` and `XProg.AnnEq` relate surface programs that differ only in
the annotations of their surface loops; embedded intrinsic statements are
equal.  Related programs

* push the same locals and run the same: `XProg.AnnEq.ext_eq`,
  `XProg.AnnEq.run_eq`, `XProg.AnnEq.runTop_eq`;
* are accepted or refused together by `XProg.lowerLoops`, with the same
  error: `XProg.AnnEq.lowerLoops_ok_iff`, `XProg.AnnEq.lowerLoops_error_iff`;
* have lowered statements with the same `Stmt.run`:
  `XProg.AnnEq.lowerLoops_run_eq`.

`Stmt.AnnEq` and `Prog.AnnEq` are the matching relation on lowered code.  They
go only under the statements the lowering builds (`if`, block, loop, sequence),
not into call bodies or `try` branches.  That the lowered run is the surface
run is not proved here (`LowerLoopsCorrect`).
-/

namespace Solidity

variable {C : Contract}

/-! ## Surface programs -/

mutual

/-- Surface statements equal up to the annotations of surface loops. -/
inductive XStmt.AnnEq : {Γ Γ' : Ctx} → XStmt C Γ Γ' → XStmt C Γ Γ' → Prop where
  | stmt {Γ Γ' : Ctx} (s : Stmt C Γ Γ') : XStmt.AnnEq (.stmt s) (.stmt s)
  | ite {Γ Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) {thn thn' : XProg C Γ Γ₁} {els els' : XProg C Γ Γ₂}
      (ht : XProg.AnnEq thn thn') (he : XProg.AnnEq els els') :
      XStmt.AnnEq (.ite c thn els) (.ite c thn' els')
  | block {Γ Γ₁ : Ctx} {body body' : XProg C Γ Γ₁} (h : XProg.AnnEq body body') :
      XStmt.AnnEq (.block body) (.block body')
  | loop {Γ Γc Γ₁ Γu : Ctx} (a a' : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
      {body body' : XProg C Γ Γ₁} (upd : Prog C Γ Γu) (h : XProg.AnnEq body body') :
      XStmt.AnnEq (.loop a pre c body upd) (.loop a' pre c body' upd)
  | doWhile {Γ Γ₁ Γc : Ctx} (a a' : LoopAnn C Γ) {body body' : XProg C Γ Γ₁}
      (pre : Prog C Γ Γc) (c : Val C Γc .bool) (h : XProg.AnnEq body body') :
      XStmt.AnnEq (.doWhile a body pre c) (.doWhile a' body' pre c)
  | brk {Γ : Ctx} : XStmt.AnnEq (.brk : XStmt C Γ Γ) .brk
  | cont {Γ : Ctx} : XStmt.AnnEq (.cont : XStmt C Γ Γ) .cont
  | ret {Γ : Ctx} : XStmt.AnnEq (.ret : XStmt C Γ Γ) .ret

/-- Surface sequences equal up to the annotations of surface loops. -/
inductive XProg.AnnEq : {Γ Γ' : Ctx} → XProg C Γ Γ' → XProg C Γ Γ' → Prop where
  | nil {Γ : Ctx} : XProg.AnnEq (.nil : XProg C Γ Γ) .nil
  | cons {Γ Γ₁ Γ₂ : Ctx} {s s' : XStmt C Γ Γ₁} {P P' : XProg C Γ₁ Γ₂}
      (hs : XStmt.AnnEq s s') (hP : XProg.AnnEq P P') : XProg.AnnEq (.cons s P) (.cons s' P')

end

mutual

theorem XStmt.AnnEq.refl : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → s.AnnEq s
  | _, _, .stmt s => .stmt s
  | _, _, .ite c thn els => .ite c (XProg.AnnEq.refl thn) (XProg.AnnEq.refl els)
  | _, _, .block body => .block (XProg.AnnEq.refl body)
  | _, _, .loop a pre c body upd => .loop a a pre c upd (XProg.AnnEq.refl body)
  | _, _, .doWhile a body pre c => .doWhile a a pre c (XProg.AnnEq.refl body)
  | _, _, .brk => .brk
  | _, _, .cont => .cont
  | _, _, .ret => .ret

theorem XProg.AnnEq.refl : {Γ Γ' : Ctx} → (P : XProg C Γ Γ') → P.AnnEq P
  | _, _, .nil => .nil
  | _, _, .cons s P => .cons (XStmt.AnnEq.refl s) (XProg.AnnEq.refl P)

end

/-- Related statements push the same locals: only `stmt` pushes any. -/
theorem XStmt.AnnEq.ext_eq {Γ Γ' : Ctx} {s t : XStmt C Γ Γ'} (h : s.AnnEq t) : s.ext = t.ext := by
  cases h <;> rfl

/-- **Related sequences push the same locals.** -/
theorem XProg.AnnEq.ext_eq : {Γ Γ' : Ctx} → {P Q : XProg C Γ Γ'} → P.AnnEq Q → P.ext = Q.ext
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons hs hP => by simp only [XProg.ext, hs.ext_eq, hP.ext_eq]

mutual

/-- Related statements have the same run. -/
theorem XStmt.AnnEq.run_eq : {Γ Γ' : Ctx} → {s t : XStmt C Γ Γ'} → s.AnnEq t → s.run = t.run
  | _, _, _, _, .stmt _ => rfl
  | _, _, _, _, .ite _ ht he => by
    simp only [XStmt.run, ht.ext_eq, he.ext_eq, XProg.AnnEq.run_eq ht, XProg.AnnEq.run_eq he]
  | _, _, _, _, .block h => by simp only [XStmt.run, h.ext_eq, XProg.AnnEq.run_eq h]
  | _, _, _, _, .loop _ _ _ _ _ h => by simp only [XStmt.run, h.ext_eq, XProg.AnnEq.run_eq h]
  | _, _, _, _, .doWhile _ _ _ _ h => by simp only [XStmt.run, h.ext_eq, XProg.AnnEq.run_eq h]
  | _, _, _, _, .brk | _, _, _, _, .cont | _, _, _, _, .ret => rfl

/-- **Related sequences have the same run**, from every state. -/
theorem XProg.AnnEq.run_eq : {Γ Γ' : Ctx} → {P Q : XProg C Γ Γ'} → P.AnnEq Q → P.run = Q.run
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons hs hP => by
    simp only [XProg.run, hs.ext_eq, XStmt.AnnEq.run_eq hs, XProg.AnnEq.run_eq hP]

end

/-- **Related bodies run the same as a whole.** -/
theorem XProg.AnnEq.runTop_eq {Γ Δ : Ctx} {X Y : XProg C Γ Δ} (h : X.AnnEq Y) (σ : State C Γ) :
    X.runTop σ = Y.runTop σ := by
  simp only [XProg.runTop, h.run_eq, h.ext_eq]

/-! ## Lowered programs -/

mutual

/-- Lowered statements equal up to loop annotations, outside call bodies and
`try` branches. -/
inductive Stmt.AnnEq : {Γ Γ' : Ctx} → Stmt C Γ Γ' → Stmt C Γ Γ' → Prop where
  | refl {Γ Γ' : Ctx} (s : Stmt C Γ Γ') : Stmt.AnnEq s s
  | ite {Γ Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) {thn thn' : Prog C Γ Γ₁} {els els' : Prog C Γ Γ₂}
      (ht : Prog.AnnEq thn thn') (he : Prog.AnnEq els els') :
      Stmt.AnnEq (.ite c thn els) (.ite c thn' els')
  | block {Γ Γ₁ : Ctx} {body body' : Prog C Γ Γ₁} (h : Prog.AnnEq body body') :
      Stmt.AnnEq (.block body) (.block body')
  | loop {Γ Γ₁ : Ctx} (a a' : LoopAnn C Γ) (c : Val C Γ .bool) {body body' : Prog C Γ Γ₁}
      (h : Prog.AnnEq body body') : Stmt.AnnEq (.loop a c body) (.loop a' c body')

/-- Lowered sequences, statement by statement. -/
inductive Prog.AnnEq : {Γ Γ' : Ctx} → Prog C Γ Γ' → Prog C Γ Γ' → Prop where
  | nil {Γ : Ctx} : Prog.AnnEq (.nil : Prog C Γ Γ) .nil
  | cons {Γ Γ₁ Γ₂ : Ctx} {s s' : Stmt C Γ Γ₁} {P P' : Prog C Γ₁ Γ₂}
      (hs : Stmt.AnnEq s s') (hP : Prog.AnnEq P P') : Prog.AnnEq (.cons s P) (.cons s' P')

end

theorem Prog.AnnEq.refl : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → P.AnnEq P
  | _, _, .nil => .nil
  | _, _, .cons s P => .cons (.refl s) (Prog.AnnEq.refl P)

theorem Prog.AnnEq.one {Γ Γ' : Ctx} {s t : Stmt C Γ Γ'} (h : s.AnnEq t) :
    (XLower.one s).AnnEq (XLower.one t) := .cons h .nil

theorem Prog.AnnEq.join : {Γ Δ Ε : Ctx} → {P P' : Prog C Γ Δ} → {Q Q' : Prog C Δ Ε} →
    P.AnnEq P' → Q.AnnEq Q' → (P.join Q).AnnEq (P'.join Q')
  | _, _, _, _, _, _, _, .nil, hQ => hQ
  | _, _, _, _, _, _, _, .cons hs hP, hQ => .cons hs (Prog.AnnEq.join hP hQ)

theorem Stmt.AnnEq.ext_eq {Γ Γ' : Ctx} {s t : Stmt C Γ Γ'} (h : s.AnnEq t) : s.ext = t.ext := by
  cases h <;> rfl

theorem Prog.AnnEq.ext_eq : {Γ Γ' : Ctx} → {P Q : Prog C Γ Γ'} → P.AnnEq Q → P.ext = Q.ext
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons (s := s) (s' := s') (P := P) (P' := P') hs hP => by
    show s.ext.trans P.ext = s'.ext.trans P'.ext
    rw [hs.ext_eq, hP.ext_eq]

mutual

/-- Related lowered statements have the same run. -/
theorem Stmt.AnnEq.runR_eq : {Γ Γ' : Ctx} → {s t : Stmt C Γ Γ'} → s.AnnEq t → s.runR = t.runR
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .ite (thn := thn) (thn' := thn') (els := els) (els' := els') c ht he => by
    show TRun.ite c thn.ext thn.runR els.ext els.runR =
      TRun.ite c thn'.ext thn'.runR els'.ext els'.runR
    rw [ht.ext_eq, he.ext_eq, Prog.AnnEq.runR_eq ht, Prog.AnnEq.runR_eq he]
  | _, _, _, _, .block (body := P) (body' := Q) h => by
    show TRun.block P.ext P.runR = TRun.block Q.ext Q.runR
    rw [h.ext_eq, Prog.AnnEq.runR_eq h]
  | _, _, _, _, .loop (body := P) (body' := Q) _ _ c h => by
    show TRun.loop c P.ext P.runR = TRun.loop c Q.ext Q.runR
    rw [h.ext_eq, Prog.AnnEq.runR_eq h]

/-- Related lowered sequences have the same run. -/
theorem Prog.AnnEq.runR_eq : {Γ Γ' : Ctx} → {P Q : Prog C Γ Γ'} → P.AnnEq Q → P.runR = Q.runR
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons (s := s) (s' := s') (P := P) (P' := P') hs hP => by
    show TRun.seq s.runR P.runR = TRun.seq s'.runR P'.runR
    rw [Stmt.AnnEq.runR_eq hs, Prog.AnnEq.runR_eq hP]

end

/-! ## The lowering -/

namespace XLower

/-- Two lowering results: the same error, or both accepted and related. -/
inductive Agree {α β : Type} (S : α → β → Prop) : Except String α → Except String β → Prop where
  | error (e : String) : Agree S (.error e) (.error e)
  | ok {a : α} {b : β} (h : S a b) : Agree S (.ok a) (.ok b)

theorem Agree.bind {α β γ δ : Type} {S : α → β → Prop} {T : γ → δ → Prop}
    {x : Except String α} {y : Except String β} {f : α → Except String γ} {g : β → Except String δ}
    (h : Agree S x y) (hfg : ∀ a b, S a b → Agree T (f a) (g b)) : Agree T (x >>= f) (y >>= g) := by
  cases h with
  | error e => exact .error e
  | ok h => exact hfg _ _ h

/-- Results of `XStmt.lower`: the same context, thinning and flag, related code. -/
inductive SOut {Γ' Γt : Ctx} : ((Γt' : Ctx) × Thin Γ' Γt' × Prog C Γt Γt' × Bool) →
    ((Γt' : Ctx) × Thin Γ' Γt' × Prog C Γt Γt' × Bool) → Prop where
  | mk {Γt' : Ctx} (th : Thin Γ' Γt') {P Q : Prog C Γt Γt'} (may : Bool) (h : P.AnnEq Q) :
      SOut ⟨Γt', th, P, may⟩ ⟨Γt', th, Q, may⟩

/-- Results of `XProg.lower`: the same context, related code. -/
inductive POut {Γt : Ctx} : ((Γt' : Ctx) × Prog C Γt Γt') → ((Γt' : Ctx) × Prog C Γt Γt') →
    Prop where
  | mk {Γt' : Ctx} {P Q : Prog C Γt Γt'} (h : P.AnnEq Q) : POut ⟨Γt', P⟩ ⟨Γt', Q⟩

end XLower

open XLower

theorem XLower.declFlags_annEq {Γ Γ₁ : Ctx} {P Q : Prog C (loopCtx Γ) Γ₁} (h : P.AnnEq Q) :
    (declFlags P).AnnEq (declFlags Q) :=
  .cons (.refl _) (.cons (.refl _) (.cons (.refl _) h))

mutual

/-- Related statements lower alike. -/
theorem XStmt.AnnEq.lower : {Γ Γ' : Ctx} → {s t : XStmt C Γ Γ'} → s.AnnEq t → {Γt : Ctx} →
    (th : Thin Γ Γt) → (f : Flags Γt) → Agree SOut (s.lower th f) (t.lower th f)
  | _, _, _, _, .stmt s, _, th, f => by
    simp only [XStmt.lower]
    exact .ok (.mk _ _ (.refl _))
  | _, _, _, _, .ite c ht he, _, th, f => by
    simp only [XStmt.lower]
    refine (XProg.AnnEq.lower ht th f).bind ?_
    rintro _ _ ⟨h₁⟩
    refine (XProg.AnnEq.lower he th f).bind ?_
    rintro _ _ ⟨h₂⟩
    exact .ok (.mk _ _ (.one (.ite _ h₁ h₂)))
  | _, _, _, _, .block h, _, th, f => by
    simp only [XStmt.lower]
    refine (XProg.AnnEq.lower h th f).bind ?_
    rintro _ _ ⟨h₁⟩
    exact .ok (.mk _ _ (.one (.block h₁)))
  | _, _, _, _, .loop a a' pre c u h, _, th, f => by
    simp only [XStmt.lower]
    refine (XProg.AnnEq.lower h _ _).bind ?_
    rintro _ _ ⟨h₁⟩
    dsimp only
    rw [h₁.ext_eq]
    exact .ok (.mk _ _ (.one (.block (declFlags_annEq (.one (.loop _ _ _
      (.join (.refl _) (.cons (.refl _) (.one (.ite _ (.join h₁ (.refl _)) .nil))))))))))
  | _, _, _, _, .doWhile a a' pre c h, _, th, f => by
    simp only [XStmt.lower]
    refine (XProg.AnnEq.lower h _ _).bind ?_
    rintro _ _ ⟨h₁⟩
    dsimp only
    rw [h₁.ext_eq]
    exact .ok (.mk _ _ (.one (.block (declFlags_annEq (.one (.loop _ _ _
      (.join h₁ (.refl _))))))))
  | _, _, _, _, .brk, _, th, f => by
    simp only [XStmt.lower]
    cases f.loop with
    | none => exact .error _
    | some => exact .ok (.mk _ _ (.refl _))
  | _, _, _, _, .cont, _, th, f => by
    simp only [XStmt.lower]
    cases f.loop with
    | none => exact .error _
    | some => exact .ok (.mk _ _ (.refl _))
  | _, _, _, _, .ret, _, th, f => by
    simp only [XStmt.lower]
    exact .ok (.mk _ _ (.refl _))

/-- Related sequences lower alike. -/
theorem XProg.AnnEq.lower : {Γ Γ' : Ctx} → {P Q : XProg C Γ Γ'} → P.AnnEq Q → {Γt : Ctx} →
    (th : Thin Γ Γt) → (f : Flags Γt) → Agree POut (P.lower th f) (Q.lower th f)
  | _, _, _, _, .nil, _, th, f => by
    simp only [XProg.lower]
    exact .ok (.mk .nil)
  | _, _, _, _, .cons hs hP, _, th, f => by
    simp only [XProg.lower]
    refine (XStmt.AnnEq.lower hs th f).bind ?_
    rintro _ _ ⟨th₁, may, h₁⟩
    dsimp only
    rw [h₁.ext_eq]
    refine (XProg.AnnEq.lower hP th₁ _).bind ?_
    rintro _ _ ⟨h₂⟩
    cases may with
    | true => exact .ok (.mk (.join h₁ (.one (.ite _ h₂ .nil))))
    | false => exact .ok (.mk (.join h₁ h₂))

end

/-- Related bodies: both refused with the same error, or both accepted with
related statements. -/
theorem XProg.AnnEq.lowerLoops {Γ Δ : Ctx} {X Y : XProg C Γ Δ} (h : X.AnnEq Y) :
    Agree Stmt.AnnEq X.lowerLoops Y.lowerLoops := by
  refine (h.lower _ _).bind ?_
  rintro _ _ ⟨h₁⟩
  exact .ok (.block (.cons (.refl _) h₁))

/-- **Related bodies are refused together, with the same error.** -/
theorem XProg.AnnEq.lowerLoops_error_iff {Γ Δ : Ctx} {X Y : XProg C Γ Δ} (h : X.AnnEq Y)
    (e : String) : X.lowerLoops = .error e ↔ Y.lowerLoops = .error e := by
  have hl := h.lowerLoops
  generalize X.lowerLoops = x at hl ⊢
  generalize Y.lowerLoops = y at hl ⊢
  cases hl with
  | error => exact .rfl
  | ok => exact ⟨nofun, nofun⟩

/-- **Related bodies are accepted together.** -/
theorem XProg.AnnEq.lowerLoops_ok_iff {Γ Δ : Ctx} {X Y : XProg C Γ Δ} (h : X.AnnEq Y) :
    (∃ s, X.lowerLoops = .ok s) ↔ ∃ t, Y.lowerLoops = .ok t := by
  have hl := h.lowerLoops
  generalize X.lowerLoops = x at hl ⊢
  generalize Y.lowerLoops = y at hl ⊢
  cases hl with
  | error => exact ⟨nofun, nofun⟩
  | ok => exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

/-- **The lowered statements of related bodies run the same** from every
state. -/
theorem XProg.AnnEq.lowerLoops_run_eq {Γ Δ : Ctx} {X Y : XProg C Γ Δ} (h : X.AnnEq Y)
    {s t : Stmt C Γ Γ} (hs : X.lowerLoops = .ok s) (ht : Y.lowerLoops = .ok t) (σ : State C Γ) :
    s.run σ = t.run σ := by
  have hl := h.lowerLoops
  rw [hs, ht] at hl
  cases hl with
  | ok h => exact congrFun h.runR_eq σ

/-! ## Instances -/

namespace SurfaceAnnotations

/-- `while (true) { do { break; } while (false); return; }`, its loops
annotated `a` and `b`. -/
def nested (C : Contract) (a b : LoopAnn C [.val .uint]) : XProg C [.val .uint] [.val .uint] :=
  .cons (.loop a .nil (.simple (.bool true))
    (.cons (.doWhile b (.cons .brk .nil) .nil (.simple (.bool false))) (.cons .ret .nil)) .nil) .nil

theorem nested_annEq (C : Contract) (a a' b b' : LoopAnn C [.val .uint]) :
    (nested C a b).AnnEq (nested C a' b') :=
  .cons (.loop _ _ _ _ _ (.cons (.doWhile _ _ _ _ (.refl _)) (.refl _))) .nil

/-- The lowering accepts `nested`, so `lowerLoops_run_eq` applies to it. -/
example (C : Contract) (a b : LoopAnn C [.val .uint]) : ∃ s, (nested C a b).lowerLoops = .ok s :=
  ⟨_, rfl⟩

/-- The relation holds of different programs. -/
example (C : Contract) : nested C .auto .auto ≠ nested C (.unwind 3) .auto := by
  intro h; cases h

end SurfaceAnnotations

/-- info: 'Solidity.XProg.AnnEq.ext_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms XProg.AnnEq.ext_eq
/-- info: 'Solidity.XProg.AnnEq.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XProg.AnnEq.run_eq
/-- info: 'Solidity.XProg.AnnEq.runTop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XProg.AnnEq.runTop_eq
/-- info: 'Solidity.XProg.AnnEq.lowerLoops_error_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms XProg.AnnEq.lowerLoops_error_iff
/-- info: 'Solidity.XProg.AnnEq.lowerLoops_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms XProg.AnnEq.lowerLoops_ok_iff
/-- info: 'Solidity.XProg.AnnEq.lowerLoops_run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XProg.AnnEq.lowerLoops_run_eq

end Solidity
