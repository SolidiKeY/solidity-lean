import Solidity.Semantics.RunFuel
import Solidity.Semantics.Surface.Run

/-!
# The run of surface statements with fuel

`XStmt.run` iterates a loop by `TLoop.run`, which the kernel cannot evaluate
in general.  `XStmt.runF n` is the same run with each loop, on the surface and
in the intrinsic parts (`Stmt.runF`, `Prog.runF`), entered at most `n`
iterations (`TLoop.runF`); a loop not done by then is `diverge`.  At every
fuel the outcome is `diverge` or the typed run's (`XStmt.runF_approx`,
`XProg.runF_approx`, `XProg.runTopF_approx`), so an outcome other than
`diverge` is the typed run's (`XStmt.run_of_runF`, `XProg.run_of_runF`,
`XProg.runTop_of_runTopF`).
-/

namespace Solidity

variable {C : Contract}

/-- Two surface steps that agree as `TRes.Approx` says, from every state. -/
def XStep.Approx {Γ Γ' : Ctx} (f g : XStep C Γ Γ') : Prop := ∀ σ, TRes.Approx (f σ) (g σ)

namespace XRun

variable {Γ : Ctx}

/-- `XRun.loop` with at most `n` iterations. -/
def loopF (n : Nat) {Γc Γ₁ Γu : Ctx} (hc : Ext Γ Γc) (pre : TStep C Γ Γc) (c : Val C Γc .bool)
    (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hu : Ext Γ Γu) (u : TStep C Γ Γu) : XStep C Γ Γ :=
  fun σ => leave <| TLoop.runF
    (fun x : Out C σ.H Γ × Stop => do
      let (o, b) ← cond hc pre c x.1
      if b then
        let (o', k) ← turn h₁ body o
        match k with
        | .go => do pure (← upd hu u o', .go)
        | k => pure (o', k)
      else pure (o, .done))
    (fun x => .ok (x.2 == .go)) n (⟨σ, List.prefix_refl _⟩, .go)

/-- `XRun.doWhile` with at most `n` iterations. -/
def doWhileF (n : Nat) {Γ₁ Γc : Ctx} (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc)
    (pre : TStep C Γ Γc) (c : Val C Γc .bool) : XStep C Γ Γ :=
  fun σ => leave <| TLoop.runF
    (fun x : Out C σ.H Γ × Stop => do
      let (o', k) ← turn h₁ body x.1
      match k with
      | .go => do
        let (o'', b) ← cond hc pre c o'
        pure (o'', if b then .go else .done)
      | k => pure (o', k))
    (fun x => .ok (x.2 == .go)) n (⟨σ, List.prefix_refl _⟩, .go)

theorem stmt_approx {Γ' : Ctx} {f g : TStep C Γ Γ'} (hfg : TStep.Approx f g) :
    XStep.Approx (stmt f) (stmt g) := fun σ => (hfg σ).map _

theorem seq_approx {Γ₁ Γ₂ : Ctx} (h : Ext Γ Γ₁) {s s' : XStep C Γ Γ₁} {P P' : XStep C Γ₁ Γ₂}
    (hs : XStep.Approx s s') (hP : XStep.Approx P P') :
    XStep.Approx (seq h s P) (seq h s' P') := fun σ => by
  simp only [seq]
  rcases hs σ with e | e
  · rw [e]; exact .inl rfl
  · rw [e]
    split
    · exact .refl _
    · exact .refl _
    · rename_i o _
      rcases hP o.st with e' | e'
      · rw [e']; exact .inl rfl
      · rw [e']; exact .refl _

theorem ite_approx {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (h₂ : Ext Γ Γ₂)
    {f g : XStep C Γ Γ₁} {f' g' : XStep C Γ Γ₂} (hf : XStep.Approx f g)
    (hf' : XStep.Approx f' g') : XStep.Approx (ite c h₁ f h₂ f') (ite c h₁ g h₂ g') := fun σ =>
  (TRes.Approx.refl _).bind fun v => by
    cases boolT v
    · exact (hf' σ).map _
    · exact (hf σ).map _

theorem block_approx {Γ₁ : Ctx} (h : Ext Γ Γ₁) {f g : XStep C Γ Γ₁} (hfg : XStep.Approx f g) :
    XStep.Approx (block h f) (block h g) := fun σ => (hfg σ).map _

theorem cond_approx {H : HTy} {Γc : Ctx} (hc : Ext Γ Γc) {pre pre' : TStep C Γ Γc}
    (c : Val C Γc .bool) (hp : TStep.Approx pre pre') (o : Out C H Γ) :
    TRes.Approx (cond hc pre c o) (cond hc pre' c o) :=
  (hp o.st).bind fun _ => .refl _

theorem loopF_approx (n : Nat) {Γc Γ₁ Γu : Ctx} (hc : Ext Γ Γc) (c : Val C Γc .bool)
    (h₁ : Ext Γ Γ₁) (hu : Ext Γ Γu) {pre pre' : TStep C Γ Γc} {f g : XStep C Γ Γ₁}
    {u u' : TStep C Γ Γu} (hp : TStep.Approx pre pre') (hfg : XStep.Approx f g)
    (huu : TStep.Approx u u') :
    XStep.Approx (loopF n hc pre c h₁ f hu u) (loop hc pre' c h₁ g hu u') := fun σ => by
  refine TRes.Approx.map _ (TLoop.runF_approx (fun x => ?_) n _)
  refine (cond_approx hc c hp x.1).bind fun (o, b) => ?_
  cases b
  · exact .refl _
  · refine TRes.Approx.bind ((hfg o.st).map _) fun (o', k) => ?_
    cases k
    · exact TRes.Approx.bind ((huu o'.st).map _) fun _ => .refl _
    · exact .refl _
    · exact .refl _

theorem doWhileF_approx (n : Nat) {Γ₁ Γc : Ctx} (h₁ : Ext Γ Γ₁) (hc : Ext Γ Γc)
    (c : Val C Γc .bool) {f g : XStep C Γ Γ₁} {pre pre' : TStep C Γ Γc}
    (hfg : XStep.Approx f g) (hp : TStep.Approx pre pre') :
    XStep.Approx (doWhileF n h₁ f hc pre c) (doWhile h₁ g hc pre' c) := fun σ => by
  refine TRes.Approx.map _ (TLoop.runF_approx (fun x => ?_) n _)
  refine TRes.Approx.bind ((hfg x.1.st).map _) fun (o', k) => ?_
  cases k
  · exact (cond_approx hc c hp o').bind fun _ => .refl _
  · exact .refl _
  · exact .refl _

end XRun

mutual

/-- The typed run of a surface statement with each loop entered at most `n`
iterations (`XStmt.run`, its loops `XRun.loopF` and `XRun.doWhileF`). -/
def XStmt.runF (n : Nat) : {Γ Γ' : Ctx} → XStmt C Γ Γ' → XStep C Γ Γ'
  | _, _, .stmt s => XRun.stmt (Stmt.runF n s)
  | _, _, .ite c thn els => XRun.ite c thn.ext (XProg.runF n thn) els.ext (XProg.runF n els)
  | _, _, .block body => XRun.block body.ext (XProg.runF n body)
  | _, _, .loop _ pre c body u =>
    XRun.loopF n pre.ext (Prog.runF n pre) c body.ext (XProg.runF n body) u.ext (Prog.runF n u)
  | _, _, .doWhile _ body pre c =>
    XRun.doWhileF n body.ext (XProg.runF n body) pre.ext (Prog.runF n pre) c
  | _, _, .brk => XRun.jump .brk
  | _, _, .cont => XRun.jump .cont
  | _, _, .ret => XRun.jump .ret

/-- The typed run of a surface sequence with fuel. -/
def XProg.runF (n : Nat) : {Γ Γ' : Ctx} → XProg C Γ Γ' → XStep C Γ Γ'
  | _, _, .nil => fun σ => .ok (.normal ⟨σ, List.prefix_refl _⟩)
  | _, _, .cons s P => XRun.seq s.ext (XStmt.runF n s) (XProg.runF n P)

end

/-- `XProg.runTop` with fuel. -/
def XProg.runTopF (n : Nat) {Γ Δ : Ctx} (σ : State C Γ) (X : XProg C Γ Δ) : TRes (Out C σ.H Γ) :=
  (X.runF n σ).map fun
    | .normal o => Out.drop X.ext o
    | .jump _ o => o

mutual

/-- **A surface run with fuel agrees with the typed run**: it is `diverge`
or the same outcome. -/
theorem XStmt.runF_approx (n : Nat) : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') →
    XStep.Approx (XStmt.runF n s) (XStmt.run s)
  | _, _, .stmt s => XRun.stmt_approx (Stmt.runF_approx n s)
  | _, _, .ite c thn els =>
    XRun.ite_approx c thn.ext els.ext (XProg.runF_approx n thn) (XProg.runF_approx n els)
  | _, _, .block body => XRun.block_approx body.ext (XProg.runF_approx n body)
  | _, _, .loop _ pre c body u =>
    XRun.loopF_approx n pre.ext c body.ext u.ext (Prog.runF_approx n pre)
      (XProg.runF_approx n body) (Prog.runF_approx n u)
  | _, _, .doWhile _ body pre c =>
    XRun.doWhileF_approx n body.ext pre.ext c (XProg.runF_approx n body) (Prog.runF_approx n pre)
  | _, _, .brk | _, _, .cont | _, _, .ret => fun _ => .refl _

/-- The same for a surface sequence. -/
theorem XProg.runF_approx (n : Nat) : {Γ Γ' : Ctx} → (P : XProg C Γ Γ') →
    XStep.Approx (XProg.runF n P) (XProg.run P)
  | _, _, .nil => fun _ => .refl _
  | _, _, .cons s P => XRun.seq_approx s.ext (XStmt.runF_approx n s) (XProg.runF_approx n P)

end

/-- The same for a surface body run as a whole. -/
theorem XProg.runTopF_approx (n : Nat) {Γ Δ : Ctx} (σ : State C Γ) (X : XProg C Γ Δ) :
    TRes.Approx (X.runTopF n σ) (X.runTop σ) :=
  (XProg.runF_approx n X σ).map _

/-- An outcome with fuel other than `diverge` is the typed run's. -/
theorem XStmt.run_of_runF {n : Nat} {Γ Γ' : Ctx} {s : XStmt C Γ Γ'} {σ : State C Γ}
    {r : TRes (XOut C σ.H Γ Γ')} (h : s.runF n σ = r) (hr : r ≠ .error .diverge) :
    s.run σ = r :=
  h ▸ ((XStmt.runF_approx n s σ).eq (h ▸ hr)).symm

/-- The same for a surface sequence. -/
theorem XProg.run_of_runF {n : Nat} {Γ Γ' : Ctx} {P : XProg C Γ Γ'} {σ : State C Γ}
    {r : TRes (XOut C σ.H Γ Γ')} (h : P.runF n σ = r) (hr : r ≠ .error .diverge) :
    P.run σ = r :=
  h ▸ ((XProg.runF_approx n P σ).eq (h ▸ hr)).symm

/-- The same for a surface body run as a whole. -/
theorem XProg.runTop_of_runTopF {n : Nat} {Γ Δ : Ctx} {X : XProg C Γ Δ} {σ : State C Γ}
    {r : TRes (Out C σ.H Γ)} (h : X.runTopF n σ = r) (hr : r ≠ .error .diverge) :
    X.runTop σ = r :=
  h ▸ ((X.runTopF_approx n σ).eq (h ▸ hr)).symm

end Solidity
