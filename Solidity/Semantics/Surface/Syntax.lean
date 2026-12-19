import Solidity.Syntax.Scoped

/-!
# Surface statements: loops with jumps

The typed surface layer of `docs/audits/one-source-semantics.md`: the
intrinsic statements (`Stmt`, `Prog`) plus the loop forms Solidity writes
and the calculus does not see, `for`/`while` and `do … while`, with
`break`, `continue` and `return`.  The calculus verifies the lowered
program (`Stmt.loop` with flags, as solkey's `LoopLowering`); this layer
is the source of that lowering, typed as the calculus's syntax is.

* `XStmt.stmt` embeds an intrinsic statement.  Its nested programs (call
  bodies, `try` branches) are intrinsic: a jump never crosses them, as the
  elaborator refuses a jump inside `try` in a loop.
* `XStmt.loop a pre c body upd` is `for (; c; upd) body`, `while (c) body`
  when `upd` is empty.  The condition runs `pre` first, in its own scope:
  the elaborator moves an effectful condition there (`Syntax/Elab/Lower.lean`).
* `XStmt.doWhile a body pre c` is `do body while (c)`.
* `ret` is a bare `return`: `return e` assigns the named return locals
  first, as `lowerReturns` does, so no value travels with the jump.

Every constructor is typed by its scopes, as `Stmt` is (Gate G0).
Annotations (`LoopAnn`) are the surface ones; they do not change the run.
-/

namespace Solidity

variable {C : Contract}

mutual

/-- A surface statement from scope `Γ` to `Γ'`. -/
inductive XStmt (C : Contract) : Ctx → Ctx → Type where
  /-- An intrinsic statement. -/
  | stmt {Γ Γ' : Ctx} (s : Stmt C Γ Γ') : XStmt C Γ Γ'
  /-- `if (c) thn else els`, whose branches may jump. -/
  | ite {Γ Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (thn : XProg C Γ Γ₁) (els : XProg C Γ Γ₂) :
      XStmt C Γ Γ
  /-- `{ … }`, which may jump. -/
  | block {Γ Γ₁ : Ctx} (body : XProg C Γ Γ₁) : XStmt C Γ Γ
  /-- `for (; c; upd) body`: each turn `pre`, then `c` in its scope, then
  `body`, then `upd`; `continue` goes on at `upd`. -/
  | loop {Γ Γc Γ₁ Γu : Ctx} (a : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
      (body : XProg C Γ Γ₁) (upd : Prog C Γ Γu) : XStmt C Γ Γ
  /-- `do body while (c)`: each turn `body`, then `pre` and `c`;
  `continue` goes on at the condition. -/
  | doWhile {Γ Γ₁ Γc : Ctx} (a : LoopAnn C Γ) (body : XProg C Γ Γ₁) (pre : Prog C Γ Γc)
      (c : Val C Γc .bool) : XStmt C Γ Γ
  /-- `break`. -/
  | brk {Γ : Ctx} : XStmt C Γ Γ
  /-- `continue`. -/
  | cont {Γ : Ctx} : XStmt C Γ Γ
  /-- A bare `return`. -/
  | ret {Γ : Ctx} : XStmt C Γ Γ

/-- A surface sequence. -/
inductive XProg (C : Contract) : Ctx → Ctx → Type where
  | nil {Γ : Ctx} : XProg C Γ Γ
  | cons {Γ Γ₁ Γ₂ : Ctx} (s : XStmt C Γ Γ₁) (P : XProg C Γ₁ Γ₂) : XProg C Γ Γ₂

end

/-- The locals a surface statement pushes. -/
def XStmt.ext {Γ Γ' : Ctx} : XStmt C Γ Γ' → Ext Γ Γ'
  | .stmt s => s.ext
  | .ite .. => .refl
  | .block .. => .refl
  | .loop .. => .refl
  | .doWhile .. => .refl
  | .brk => .refl
  | .cont => .refl
  | .ret => .refl

/-- The locals a surface sequence pushes. -/
def XProg.ext : {Γ Γ' : Ctx} → XProg C Γ Γ' → Ext Γ Γ'
  | _, _, .nil => .refl
  | _, _, .cons s P => s.ext.trans P.ext

/-- An intrinsic sequence as a surface one. -/
def Prog.surface : {Γ Γ' : Ctx} → Prog C Γ Γ' → XProg C Γ Γ'
  | _, _, .nil => .nil
  | _, _, .cons s P => .cons (.stmt s) P.surface

end Solidity
