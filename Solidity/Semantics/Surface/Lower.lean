import Solidity.Semantics.Surface.Run

/-!
# Lowering surface loops to `Stmt.loop` with flags

The typed lowering of `docs/audits/one-source-semantics.md`: a surface
body (`XProg`, `Surface/Syntax.lean`) becomes one intrinsic block, the
syntax the calculus verifies, in the flag encoding solkey's
`LoopLowering` and `Syntax/Elab/Lower.lean` use.

* A body declares a `return` flag; `return` sets it.
* A loop declares `break` and `continue` flags and a `go` flag, its one
  `Stmt.loop` condition.  A turn runs the condition (`pre`, then `go := c`)
  and, if `go`, the body, then resets `continue`, runs the update unless
  `break` or `return` is set, and sets `go := ¬break ∧ ¬return`.
  `do … while` runs the body first and the condition after it.
* After a statement that may set a flag, the rest of its sequence runs
  only when no flag is set (`XLower.guard`).
* A `break` or `continue` outside every loop is refused.

The source is lowered through a thinning into the target context, which
holds the flags as well (`Stmt.wk`, `Prog.wk`); nothing is renamed or
re-elaborated.  Annotations are the surface ones weakened past the flags:
they do not change the run.  The pass is total and structural.
Its correctness against the surface run is `LowerLoopsCorrect`.
-/

namespace Solidity

variable {C : Contract}

namespace XLower

/-- The flags in scope: `return`, and the innermost loop's `break` and
`continue`. -/
structure Flags (Γ : Ctx) where
  ret : Idx Γ (.val .bool)
  loop : Option (Idx Γ (.val .bool) × Idx Γ (.val .bool))

/-- The flags read past locals pushed on top. -/
def Flags.ext {Γ Δ : Ctx} (f : Flags Γ) (h : Ext Γ Δ) : Flags Δ :=
  ⟨f.ret.ext h, f.loop.map fun (b, k) => (b.ext h, k.ext h)⟩

/-- A flag read. -/
def flag {Γ : Ctx} (i : Idx Γ (.val .bool)) : Val C Γ .bool :=
  .simple (.local i)

/-- `¬x`. -/
def vnot {Γ : Ctx} (v : Val C Γ .bool) : Val C Γ .bool :=
  .unop .not rfl rfl v

/-- `x ∧ y`. -/
def vand {Γ : Ctx} (a b : Val C Γ .bool) : Val C Γ .bool :=
  .binop .and rfl rfl a b

/-- A flag set to `b`. -/
def set {Γ : Ctx} (i : Idx Γ (.val .bool)) (b : Bool) : Stmt C Γ Γ :=
  .assignLocal i (.simple (.bool b))

/-- No flag of `f` is set. -/
def clear {Γ : Ctx} (f : Flags Γ) : Val C Γ .bool :=
  match f.loop with
  | none => vnot (flag f.ret)
  | some (b, k) => vand (vnot (flag f.ret)) (vand (vnot (flag b)) (vnot (flag k)))

/-- Neither `return` nor the loop's `break` is set. -/
def goOn {Γ : Ctx} (r b : Idx Γ (.val .bool)) : Val C Γ .bool :=
  vand (vnot (flag r)) (vnot (flag b))

/-- One statement. -/
def one {Γ Γ' : Ctx} (s : Stmt C Γ Γ') : Prog C Γ Γ' := .cons s .nil

/-- Two sequences, one after the other. -/
def app {Γ Γ₁ : Ctx} : {Γ₂ : Ctx} → Prog C Γ Γ₁ → Prog C Γ₁ Γ₂ → Prog C Γ Γ₂
  | _, .nil, Q => Q
  | _, .cons s P, Q => .cons s (app P Q)

/-- The rest of a sequence, run only while no flag is set. -/
def guard {Γ Γ₁ : Ctx} (f : Flags Γ) (rest : Prog C Γ Γ₁) : Prog C Γ Γ :=
  one (.ite (clear f) rest .nil)

/-- The three loop flags, `break`, `continue`, `go`, pushed on `Γ`. -/
abbrev loopCtx (Γ : Ctx) : Ctx := .val .bool :: .val .bool :: .val .bool :: Γ

/-- `Γ` thinned past the three loop flags. -/
def past {Γ Δ : Ctx} (th : Thin Γ Δ) : Thin Γ (loopCtx Δ) := .drop (.drop (.drop th))

/-- The flags of a loop body: the outer `return`, the new `break` and
`continue`. -/
def inner {Γ : Ctx} (f : Flags Γ) : Flags (loopCtx Γ) :=
  ⟨f.ret.there.there.there, some (Idx.here.there.there, Idx.here.there)⟩

/-- The three loop flags declared: `break` and `continue` unset, `go` set. -/
def declFlags {Γ Γ₁ : Ctx} (body : Prog C (loopCtx Γ) Γ₁) : Prog C Γ Γ₁ :=
  .cons (.declLocal .bool (.user "brk") (some (.simple (.bool false))))
    (.cons (.declLocal .bool (.user "cnt") (some (.simple (.bool false))))
      (.cons (.declLocal .bool (.user "go") (some (.simple (.bool true)))) body))

/-- The `go` flag in the loop context. -/
def go {Γ : Ctx} : Idx (loopCtx Γ) (.val .bool) := .here

end XLower

open XLower in
mutual

/-- A surface statement lowered through `th`: the target context after it,
the thinning there, the lowered sequence, and whether it may set a flag. -/
def XStmt.lower {Γ Γt : Ctx} (th : Thin Γ Γt) (f : Flags Γt) :
    {Γ' : Ctx} → XStmt C Γ Γ' →
    Except String ((Γt' : Ctx) × Thin Γ' Γt' × Prog C Γt Γt' × Bool)
  | _, .stmt s =>
    let ⟨Γt', th', s'⟩ := s.wk th
    pure ⟨Γt', th', one s', false⟩
  | _, .ite c thn els => do
    let ⟨_, thn'⟩ ← XProg.lower th f thn
    let ⟨_, els'⟩ ← XProg.lower th f els
    pure ⟨Γt, th, one (.ite (c.wk th) thn' els'), true⟩
  | _, .block body => do
    let ⟨_, body'⟩ ← XProg.lower th f body
    pure ⟨Γt, th, one (.block body'), true⟩
  | _, .brk =>
    match f.loop with
    | some (b, _) => pure ⟨Γt, th, one (set b true), true⟩
    | none => throw "break outside a loop"
  | _, .cont =>
    match f.loop with
    | some (_, k) => pure ⟨Γt, th, one (set k true), true⟩
    | none => throw "continue outside a loop"
  | _, .ret => pure ⟨Γt, th, one (set f.ret true), true⟩
  | _, .loop a pre c body u => do
    let fl := inner f
    let r : Idx (loopCtx Γt) (.val .bool) := fl.ret
    let b : Idx (loopCtx Γt) (.val .bool) := Idx.here.there.there
    let k : Idx (loopCtx Γt) (.val .bool) := Idx.here.there
    let ⟨_, thc, pre'⟩ := pre.wk (past th)
    let hc := pre'.ext
    let ⟨_, body'⟩ ← XProg.lower ((past th).trans (Thin.ofExt hc)) (fl.ext hc) body
    let tail : Prog C _ _ :=
      app body'
        (.cons (set ((k.ext hc).ext body'.ext) false)
          (.cons (.ite (goOn ((r.ext hc).ext body'.ext) ((b.ext hc).ext body'.ext))
              (u.wk ((past th).trans (Thin.ofExt (hc.trans body'.ext)))).2.2 .nil)
            (one (.assignLocal ((go.ext hc).ext body'.ext)
              (goOn ((r.ext hc).ext body'.ext) ((b.ext hc).ext body'.ext))))))
    let iter : Prog C (loopCtx Γt) _ :=
      app pre' (.cons (.assignLocal (go.ext hc) (c.wk thc))
        (one (.ite (flag (go.ext hc)) tail .nil)))
    pure ⟨Γt, th, one (.block (declFlags (one (.loop (a.wk (past th)) (flag go) iter)))), true⟩
  | _, .doWhile a body pre c => do
    let fl := inner f
    let r : Idx (loopCtx Γt) (.val .bool) := fl.ret
    let b : Idx (loopCtx Γt) (.val .bool) := Idx.here.there.there
    let k : Idx (loopCtx Γt) (.val .bool) := Idx.here.there
    let ⟨_, body'⟩ ← XProg.lower (past th) fl body
    let hb := body'.ext
    let ⟨_, thc, pre'⟩ := pre.wk ((past th).trans (Thin.ofExt hb))
    let cond : Prog C _ _ :=
      app pre' (one (.assignLocal ((go.ext hb).ext pre'.ext) (c.wk thc)))
    let iter : Prog C (loopCtx Γt) _ :=
      app body'
        (.cons (set (k.ext hb) false)
          (one (.ite (goOn (r.ext hb) (b.ext hb)) cond (one (set (go.ext hb) false)))))
    pure ⟨Γt, th, one (.block (declFlags (one (.loop (a.wk (past th)) (flag go) iter)))), true⟩

/-- A surface sequence lowered through `th`: the rest after a statement
that may set a flag guarded. -/
def XProg.lower {Γ Γt : Ctx} (th : Thin Γ Γt) (f : Flags Γt) :
    {Δ : Ctx} → XProg C Γ Δ → Except String ((Γt' : Ctx) × Prog C Γt Γt')
  | _, .nil => pure ⟨Γt, .nil⟩
  | _, .cons s P => do
    let ⟨_, th₁, s', may⟩ ← XStmt.lower th f s
    let ⟨_, P'⟩ ← XProg.lower th₁ (f.ext s'.ext) P
    if may then pure ⟨_, app s' (guard (f.ext s'.ext) P')⟩ else pure ⟨_, app s' P'⟩

end

/-- **The typed loop lowering** of a surface body: one block that declares
the `return` flag and runs the lowered body.  Refused exactly when a
`break` or `continue` stands outside every loop. -/
def XProg.lowerLoops {Γ Δ : Ctx} (X : XProg C Γ Δ) : Except String (Stmt C Γ Γ) := do
  let ⟨_, body⟩ ← X.lower (.drop .refl) ⟨.here, none⟩
  pure (.block (.cons (.declLocal .bool (.user "ret") (some (.simple (.bool false)))) body))

/-- **The loop lowering is correct**: wherever the typed lowering of a
surface body succeeds, its block runs as the body does, from every
state, to the same final state or the same halt (`revert`, `revertWith`,
`panic`, `exhausted`) or `diverge`.  The statement of
`Solidity.Goals.lowerLoopsCorrect` once its pin is reviewed
(`docs/audits/one-source-semantics.md`); not proved here. -/
def LowerLoopsCorrect : Prop :=
  ∀ (C : Contract) (Γ Δ : Ctx) (X : XProg C Γ Δ) (s : Stmt C Γ Γ) (σ : State C Γ),
    X.lowerLoops = .ok s → s.run σ = X.runTop σ

end Solidity
