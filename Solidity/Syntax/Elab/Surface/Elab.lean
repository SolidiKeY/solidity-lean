import Solidity.Syntax.Elab
import Solidity.Semantics.Surface.Lower
import Solidity.Syntax.Elab.ProgramSeed

/-!
# Elaborating raw statements to surface loops

A second path beside production's, not used by it: `elabXProgS` types a raw
statement list as an `XProg`, and `elabLowered` runs `XProg.lowerLoops` on the
result.  A list without a loop or a jump is production's (`elabStmtsP`,
`Plain.lean`).  An `if`'s condition and a loop's condition and
annotation are read by production's own arms, on the statement with empty
bodies; a loop that production refuses for them is refused here.

Two statements keep the raw pass, because an `XProg` has no place for them: a
loop inside a `try`'s clause, and a loop in a callee's body, which production
inlines.  A `return` inside a `try` is refused, where production takes one
outside every loop.
-/

namespace Solidity

variable {C : Contract}

/-- A loop, a `break`, a `continue` or a `return` occurs in the statement, at
any depth. -/
def RawStmt.needsSurface (s : RawStmt) : Bool :=
  s.hasJump || s.anyDeep (· matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..)

/-- Two surface sequences, one after the other. -/
def XProg.join {Γ Γ₁ Γ₂ : Ctx} : XProg C Γ Γ₁ → XProg C Γ₁ Γ₂ → XProg C Γ Γ₂
  | .nil, Q => Q
  | .cons s P, Q => .cons s (P.join Q)

/-! ### `checked { … }` and `ignoringOverflow { … }` on the surface -/

/-- A condition's prefix guarded, then the condition's own guard. -/
def Prog.guardCond {Γ Γc : Ctx} (o : OFMode) (sf : Bool) (pre : Prog C Γ Γc) (c : Val C Γc .bool) :
    Prog C Γ Γc :=
  (pre.withOF o sf).snocGuard o sf c.guard

/-- What a surface statement's own checked operations need before it
(`Stmt.guard`); a loop's condition is guarded in its prefix, at each turn. -/
def XStmt.guard {Γ Γ' : Ctx} : XStmt C Γ Γ' → Option (Val C Γ .bool)
  | .stmt s => s.guard
  | .ite c _ _ => c.guard
  | _ => none

mutual

/-- `Stmt.withOF` on the surface. -/
def XStmt.withOF {Γ Γ' : Ctx} (o : OFMode) (sf : Bool) : XStmt C Γ Γ' → XStmt C Γ Γ'
  | .stmt s => .stmt (s.withOF o sf)
  | .ite c thn els => .ite c (thn.withOF o sf) (els.withOF o sf)
  | .block body => .block (body.withOF o sf)
  | .loop a pre c body upd => .loop a (pre.guardCond o sf c) c (body.withOF o sf) (upd.withOF o sf)
  | .doWhile a body pre c => .doWhile a (body.withOF o sf) (pre.guardCond o sf c) c
  | .brk => .brk
  | .cont => .cont
  | .ret => .ret

/-- `Prog.withOF` on the surface: each statement after its guard's. -/
def XProg.withOF {Γ Γ' : Ctx} (o : OFMode) (sf : Bool) : XProg C Γ Γ' → XProg C Γ Γ'
  | .nil => .nil
  | .cons s P =>
    match s.guard with
    | none => .cons (s.withOF o sf) (P.withOF o sf)
    | some g => .cons (.stmt (o.guardStmt g sf)) (.cons (s.withOF o sf) (P.withOF o sf))

end

/-! ### The elaborator -/

/-- A surface sequence read in `Δ`, the context it leaves and its names. -/
structure XBlk (C : Contract) (Δ : Ctx) where
  ctx : Ctx
  prog : XProg C Δ ctx
  names : List Var

/-- An `if`'s condition read in `Δ`: its captures, then the condition after them. -/
structure XCond (C : Contract) (Δ : Ctx) where
  ctx : Ctx
  pre : Prog C Δ ctx
  names : List Var
  c : Val C ctx .bool

section
variable [FreshNames]

/-- `x` run as a scope: the locals it declares dropped at its end, no
deployment inside (as `elabBranchWith`). -/
def ElabM.scoped {α : Type} (x : ElabM α) : ElabM α := do
  let (Γ, _) ← get
  let r ← withReader (fun sc => { sc with top := false }) x
  modify fun (_, k) => (Γ, k)
  pure r

variable (C)

/-- A block chained as an intrinsic sequence, embedded on the surface. -/
def Blk.surface (ns : List Var) {Δ : Ctx} (b : Blk C Δ) : XBlk C Δ :=
  ⟨b.1, b.2.surface, b.2.outNames ns⟩

/-- Statements without a loop or a jump: production's block (`elabStmtsP`). -/
def elabPlain (un : Bool) (ns : List Var) (Δ : Ctx) (ss : List RawStmt) : ElabM (Blk C Δ) := do
  let ss ← if un then ElabM.lift (uncheckStmts ss) else pure ss
  let P ← elabStmtsP C ss
  ElabM.lift (SProg.chain ns Δ P)

/-- The condition `c`, read by production's `if (c) {}`. -/
def elabXCond (ns : List Var) (Δ : Ctx) (c : RawExpr) : ElabM (XCond C Δ) := do
  let P ← elabStmtP C (.ite c [] [])
  let some last := P.getLast? | throw "internal: an `if` elaborated to nothing"
  let ⟨Δ₁, pre⟩ ← ElabM.lift (SProg.chain ns Δ P.dropLast)
  let ns₁ := pre.outNames ns
  match ← ElabM.lift (last.place ns₁ Δ₁) with
  | ⟨_, .ite c _ _⟩ => pure ⟨Δ₁, pre, ns₁, c⟩
  | _ => throw "internal: an `if` did not elaborate to one"

/-- A loop's annotation and condition, read by production's loop on an empty
body, which refuses a condition that needs a statement before it. -/
def elabXHead (ns : List Var) (Δ : Ctx) (a : RawLoopSpec) (c : RawExpr) :
    ElabM (LoopAnn C Δ × Val C Δ .bool) := do
  let [p] ← elabStmtP C (.loop a c []) | throw "internal: a loop did not elaborate to one statement"
  match ← ElabM.lift (p.place ns Δ) with
  | ⟨_, .loop a c _⟩ => pure (a, c)
  | _ => throw "internal: a loop did not elaborate to one"

/-- Whether production tests a `while`'s condition inside the loop
(`lowerLoop`): it has an effect, and the loop no annotation. -/
def condInside (a : RawLoopSpec) (c : RawExpr) : Bool :=
  c.hasIncDec && a.inv.isEmpty && a.qinv.isEmpty && a.dec.isNone && a.unwind.isNone

mutual

/-- **A raw block as a surface sequence**, placed at `Δ` named `ns`.  `rs` are
the return variables of the body it is in, none outside a function; `lp`,
inside a loop; `un`, inside `unchecked { … }`.  What follows a jump is dropped
unread; production still reads it after a `return` outside every loop, and
refuses a `break` or `continue` there. -/
def elabXStmts (rs : Option (List String)) (lp un : Bool) (ns : List Var) (Δ : Ctx)
    (ss : List RawStmt) : ElabM (XBlk C Δ) := do
  if !ss.any RawStmt.needsSurface then
    return (← elabPlain C un ns Δ ss).surface C ns
  match ss with
  | [] => pure ⟨Δ, .nil, ns⟩
  | s :: ss => do
    let ⟨Δ₁, P, ns₁⟩ ← elabXStmt rs lp un ns Δ s
    if s.isJump then return ⟨Δ₁, P, ns₁⟩
    let ⟨Δ₂, Q, ns₂⟩ ← elabXStmts rs lp un ns₁ Δ₁ ss
    pure ⟨Δ₂, P.join Q, ns₂⟩
termination_by sizeOf ss

/-- A raw statement as a surface sequence.  A block's locals stay in the
context, hidden, as production leaves them (`SProg.chain`). -/
def elabXStmt (rs : Option (List String)) (lp un : Bool) (ns : List Var) (Δ : Ctx)
    (s : RawStmt) : ElabM (XBlk C Δ) := do
  if !s.needsSurface then return (← elabPlain C un ns Δ [s]).surface C ns
  let arith (e : RawExpr) : ElabM RawExpr := if un then ElabM.lift e.uncheck else pure e
  match s with
  | .brk =>
    if lp then pure ⟨Δ, .cons .brk .nil, ns⟩ else throw "`break` outside a loop"
  | .cont =>
    if lp then pure ⟨Δ, .cons .cont .nil, ns⟩ else throw "`continue` outside a loop"
  | .ret e => do
    let some rs := rs | throw "`return` outside a function's body"
    let pre ← match e with
      | none => pure []
      | some e => ElabM.lift (lowerReturn rs e)
    let ⟨Δ₁, P⟩ ← elabPlain C un ns Δ pre
    pure ⟨Δ₁, P.surface.join (.cons .ret .nil), P.outNames ns⟩
  | .block b => ElabM.scoped (elabXStmts rs lp un ns Δ b)
  | .unchecked b =>
    withReader (fun sc => { sc with unchecked := true }) (ElabM.scoped (elabXStmts rs lp true ns Δ b))
  | .checked o b => do
    if un && o == .checking then
      throw "`checked { … }` inside `unchecked { … }`: its operations wrap there"
    match (← read).overflow with
    | some o' =>
      if o' == o then ElabM.scoped (elabXStmts rs lp un ns Δ b)
      else throw "`checked { … }` and `ignoringOverflow { … }` do not nest in each other"
    | none =>
      let ⟨Δ₁, P, ns₁⟩ ← withReader (fun sc => { sc with overflow := some o })
        (ElabM.scoped (elabXStmts rs lp un ns Δ b))
      let sc ← read
      pure ⟨Δ₁, P.withOF o (sc.selfFrame || sc.retainFailureData), ns₁⟩
  | .ite c t e => do
    let ⟨Δ₁, pre, ns₁, c⟩ ← elabXCond C ns Δ (← arith c)
    let t ← ElabM.scoped (elabXStmts rs lp un ns₁ Δ₁ t)
    let e ← ElabM.scoped (elabXStmts rs lp un ns₁ Δ₁ e)
    pure ⟨Δ₁, pre.surface.join (.cons (.ite c t.prog e.prog) .nil), ns₁⟩
  | .whileLoop a c b | .loop a c b => do
    let c ← arith c
    if (s matches .whileLoop ..) && condInside a c then
      -- the condition's captures in the loop's prefix, out of the body's scope
      let q ← ElabM.scoped (elabXCond C ns Δ c)
      let b ← ElabM.scoped (elabXStmts rs true un ns Δ b)
      return ⟨Δ, .cons (.loop .auto q.pre q.c b.prog .nil) .nil, ns⟩
    let (a, c) ← elabXHead C ns Δ a c
    let b ← ElabM.scoped (elabXStmts rs true un ns Δ b)
    pure ⟨Δ, .cons (.loop a .nil c b.prog .nil) .nil, ns⟩
  | .forLoop a i c u b => ElabM.scoped do
    let ⟨Δ₁, i⟩ ← elabPlain C un ns Δ i
    let ns₁ := i.outNames ns
    let (a, c) ← elabXHead C ns₁ Δ₁ a (← arith (c.getD (.bool true)))
    let b ← ElabM.scoped (elabXStmts rs true un ns₁ Δ₁ b)
    let ⟨_, u⟩ ← ElabM.scoped (elabPlain C un ns₁ Δ₁ u)
    pure ⟨Δ₁, i.surface.join (.cons (.loop a .nil c b.prog u) .nil), ns₁⟩
  | .doWhile a b c => do
    let (a, c) ← elabXHead C ns Δ a (← arith c)
    let b ← ElabM.scoped (elabXStmts rs true un ns Δ b)
    pure ⟨Δ, .cons (.doWhile a b.prog .nil c) .nil, ns⟩
  | .tryCall .. =>
    if lp && s.hasJump then
      throw "`break`, `continue` or `return` inside `try` inside a loop"
    else if s.hasReturn then throw "`return` inside `try` on the surface"
    else return (← elabPlain C un ns Δ [s]).surface C ns
  -- no other statement holds one
  | s => return (← elabPlain C un ns Δ [s]).surface C ns
termination_by sizeOf s

end

/-! ### Entries -/

/-- **A block outside a function as a surface body**: `elabProgS`'s, its loops
typed. -/
def elabXProgS (ss : List RawStmt) : Except String (XBlk C []) := do
  let k := callBinderSeed C (RawStmt.maxIdxs ss + 1)
  let ss ← freshenBlocks (C.vars.map (·.1)) [] ss
  (elabXStmts C none false false [] [] ss).runFrom' { funs := C.funs } ([], k)

/-- **A block elaborated with its loops lowered typed**: one statement, the
block that `XProg.lowerLoops` makes of the surface body. -/
def elabLowered (ss : List RawStmt) : Except String (Stmt C [] []) := do
  (← elabXProgS C ss).prog.lowerLoops

end

end Solidity
