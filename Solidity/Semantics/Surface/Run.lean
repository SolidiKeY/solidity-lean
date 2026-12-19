import Solidity.Semantics.Run
import Solidity.Semantics.Surface.Syntax

/-!
# The run of surface statements

The typed run of `XStmt`/`XProg` (`Surface/Syntax.lean`), on the states
and results of `Semantics/Run.lean`: intrinsic statements run as
`Stmt.run`, and a jump is an abrupt completion (`XOut.jump`) carrying the
state with the statement's own locals popped.  There is no `stuck` and no
fuel: a loop runs as `Stmt.loop` does (`TLoop.run`, `diverge` when no
iteration ends it), its state paired with whether a `break` or `return`
stopped it (`Stop`).

This run is what `break`, `continue`, `return`, `for` and `do … while`
mean; the lowering to `Stmt.loop` with flags is stated against it
(`Surface/Lower.lean`, `LowerLoopsCorrect`).
-/

namespace Solidity

variable {C : Contract}

/-- A jump out of a statement. -/
inductive Jump where
  | brk
  | cont
  | ret
  deriving DecidableEq, Repr

/-- How a surface statement from `Γ` to `Γ'` ends: normally in `Γ'`, or
by a jump, its own locals popped. -/
inductive XOut (C : Contract) (H : HTy) (Γ Γ' : Ctx) where
  | normal (o : Out C H Γ')
  | jump (j : Jump) (o : Out C H Γ)

/-- A surface step: from a state, how the statement ends over a grown heap. -/
abbrev XStep (C : Contract) (Γ Γ' : Ctx) : Type := (σ : State C Γ) → TRes (XOut C σ.H Γ Γ')

/-- Whether a loop goes on, ended normally (`break` or a false condition),
or ended by `return`. -/
inductive Stop where
  | go
  | done
  | ret
  deriving DecidableEq, Repr

namespace XRun

variable {Γ : Ctx}

/-- An outcome over a later state, as one over an earlier heap. -/
def after {H : HTy} {Γ' : Ctx} (o : Out C H Γ) (o' : Out C o.st.H Γ') : Out C H Γ' :=
  ⟨o'.st, o.ext.trans o'.ext⟩

/-- An outcome with the locals `h` pushed popped. -/
def pop {H : HTy} {Γ' : Ctx} (h : Ext Γ Γ') (o : Out C H Γ') : Out C H Γ :=
  ⟨o.st.drop h, o.ext⟩

/-- An intrinsic statement: it ends normally or halts. -/
def stmt {Γ' : Ctx} (s : TStep C Γ Γ') : XStep C Γ Γ' := fun σ =>
  (s σ).map .normal

/-- A jump, the state unchanged. -/
def jump {Γ' : Ctx} (j : Jump) : XStep C Γ Γ' := fun σ =>
  .ok (.jump j ⟨σ, List.prefix_refl _⟩)

/-- A sequence: a jump of the first statement skips the rest; a jump of
the rest pops the first statement's locals. -/
def seq {Γ₁ Γ₂ : Ctx} (h : Ext Γ Γ₁) (s : XStep C Γ Γ₁) (P : XStep C Γ₁ Γ₂) : XStep C Γ Γ₂ :=
  fun σ =>
  match s σ with
  | .error e => .error e
  | .ok (.jump j o) => .ok (.jump j o)
  | .ok (.normal o) =>
    match P o.st with
    | .error e => .error e
    | .ok (.normal o') => .ok (.normal (after o o'))
    | .ok (.jump j o') => .ok (.jump j (pop h (after o o')))

/-- A scope: its locals popped at its end, a jump passed on. -/
def scope {Γ₁ : Ctx} (h : Ext Γ Γ₁) (r : TRes (XOut C H Γ Γ₁)) : TRes (XOut C H Γ Γ) :=
  r.map fun
    | .normal o => .normal (pop h o)
    | .jump j o => .jump j o

def ite {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : XStep C Γ Γ₁)
    (h₂ : Ext Γ Γ₂) (els : XStep C Γ Γ₂) : XStep C Γ Γ := fun σ => do
  let v ← c.evalT σ
  if boolT v then scope h₁ (thn σ) else scope h₂ (els σ)

def block {Γ₁ : Ctx} (h : Ext Γ Γ₁) (body : XStep C Γ Γ₁) : XStep C Γ Γ := fun σ =>
  scope h (body σ)

/-- A loop's condition: `pre` in its own scope, then `c`; its locals popped. -/
def cond {H : HTy} {Γc : Ctx} (hc : Ext Γ Γc) (pre : TStep C Γ Γc) (c : Val C Γc .bool)
    (o : Out C H Γ) : TRes (Out C H Γ × Bool) := do
  let oc ← pre o.st
  let v ← c.evalT oc.st
  pure (pop hc (after o oc), boolT v)

/-- A loop's body from `o`: where it goes on, and whether it stopped. -/
def turn {H : HTy} {Γ₁ : Ctx} (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (o : Out C H Γ) :
    TRes (Out C H Γ × Stop) :=
  (body o.st).map fun
    | .normal o' => (pop h₁ (after o o'), .go)
    | .jump .cont o' => (after o o', .go)
    | .jump .brk o' => (after o o', .done)
    | .jump .ret o' => (after o o', .ret)

/-- A scope of the update run from `o`, its locals popped. -/
def upd {H : HTy} {Γu : Ctx} (hu : Ext Γ Γu) (u : TStep C Γ Γu) (o : Out C H Γ) :
    TRes (Out C H Γ) :=
  (u o.st).map fun o' => pop hu (after o o')

/-- A loop's result: a `return` passed on, else a normal end. -/
def leave {H : HTy} (r : TRes (Out C H Γ × Stop)) : TRes (XOut C H Γ Γ) :=
  r.map fun
    | (o, .ret) => .jump .ret o
    | (o, _) => .normal o

/-- `for (; c; upd) body`: each turn the condition, the body, the update. -/
def loop {Γc Γ₁ Γu : Ctx} (hc : Ext Γ Γc) (pre : TStep C Γ Γc) (c : Val C Γc .bool)
    (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hu : Ext Γ Γu) (u : TStep C Γ Γu) : XStep C Γ Γ :=
  fun σ => leave <| TLoop.run
    (fun x : Out C σ.H Γ × Stop => do
      let (o, b) ← cond hc pre c x.1
      if b then
        let (o', k) ← turn h₁ body o
        match k with
        | .go => do pure (← upd hu u o', .go)
        | k => pure (o', k)
      else pure (o, .done))
    (fun x => .ok (x.2 == .go)) (⟨σ, List.prefix_refl _⟩, .go)

/-- `do body while (c)`: each turn the body, then the condition. -/
def doWhile {Γ₁ Γc : Ctx} (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc)
    (pre : TStep C Γ Γc) (c : Val C Γc .bool) : XStep C Γ Γ :=
  fun σ => leave <| TLoop.run
    (fun x : Out C σ.H Γ × Stop => do
      let (o', k) ← turn h₁ body x.1
      match k with
      | .go => do
        let (o'', b) ← cond hc pre c o'
        pure (o'', if b then .go else .done)
      | k => pure (o', k))
    (fun x => .ok (x.2 == .go)) (⟨σ, List.prefix_refl _⟩, .go)

end XRun

mutual

/-- The typed run of a surface statement. -/
def XStmt.run : {Γ Γ' : Ctx} → XStmt C Γ Γ' → XStep C Γ Γ'
  | _, _, .stmt s => XRun.stmt (Stmt.runR s)
  | _, _, .ite c thn els => XRun.ite c thn.ext (XProg.run thn) els.ext (XProg.run els)
  | _, _, .block body => XRun.block body.ext (XProg.run body)
  | _, _, .loop _ pre c body u =>
    XRun.loop pre.ext (Prog.runR pre) c body.ext (XProg.run body) u.ext (Prog.runR u)
  | _, _, .doWhile _ body pre c =>
    XRun.doWhile body.ext (XProg.run body) pre.ext (Prog.runR pre) c
  | _, _, .brk => XRun.jump .brk
  | _, _, .cont => XRun.jump .cont
  | _, _, .ret => XRun.jump .ret

/-- The typed run of a surface sequence. -/
def XProg.run : {Γ Γ' : Ctx} → XProg C Γ Γ' → XStep C Γ Γ'
  | _, _, .nil => fun σ => .ok (.normal ⟨σ, List.prefix_refl _⟩)
  | _, _, .cons s P => XRun.seq s.ext (XStmt.run s) (XProg.run P)

end

/-- A surface body run as a whole, its locals popped: a `return` ends it
early.  A `break` or `continue` outside every loop also ends it there;
the lowering refuses those (`Surface/Lower.lean`). -/
def XProg.runTop {Γ Δ : Ctx} (σ : State C Γ) (X : XProg C Γ Δ) : TRes (Out C σ.H Γ) :=
  (X.run σ).map fun
    | .normal o => XRun.pop X.ext o
    | .jump _ o => o

end Solidity

namespace Solidity

variable {C : Contract}

/-- **An intrinsic sequence runs on the surface as it runs**: the
embedding `Prog.surface` ends normally exactly where `Prog.run` ends, and
halts as it halts. -/
theorem Prog.surface_run : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → (σ : State C Γ) →
    P.surface.run σ = (P.run σ).map .normal
  | _, _, .nil, _ => rfl
  | _, _, .cons s P, σ => by
    show XRun.seq s.ext (XRun.stmt s.runR) P.surface.run σ = _
    cases hs : s.run σ with
    | error e =>
      simp only [Stmt.run] at hs
      show _ = (TRun.seq s.runR P.runR σ).map _
      simp only [XRun.seq, XRun.stmt, TRun.seq, hs, Except.map]
    | ok o =>
      rw [Prog.run_cons_ok hs]
      simp only [Stmt.run] at hs
      simp only [XRun.seq, XRun.stmt, hs, Except.map, Prog.surface_run P o.st]
      cases P.run o.st <;> rfl

/-- The embedding pushes the locals the sequence pushes. -/
theorem Prog.surface_ext : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → P.surface.ext = P.ext
  | _, _, .nil => rfl
  | _, _, .cons s P => by
    show s.ext.trans P.surface.ext = s.ext.trans P.ext
    rw [Prog.surface_ext P]

/-- A surface body that is an intrinsic sequence runs as its block. -/
theorem Prog.surface_runTop {Γ Δ : Ctx} (P : Prog C Γ Δ) (σ : State C Γ) :
    P.surface.runTop σ = (Stmt.block P).run σ := by
  simp only [XProg.runTop, Prog.surface_run]
  show _ = TRun.block P.ext P.runR σ
  cases h : P.run σ <;> simp only [Except.map, TRun.block, Prog.run] at h ⊢ <;> rw [h]
  simp only [XRun.pop, Prog.surface_ext]

end Solidity

