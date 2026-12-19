import Solidity.Syntax.Scoped

/-!
# Surface statements: loops with jumps

Intrinsic statements plus `for`/`while` (`loop`, its condition `pre` then
`c`), `do … while`, `break`, `continue` and a bare `return` (`return e`
assigns the return locals first).  The calculus verifies their lowering
(`Surface/Lower.lean`); design in `docs/audits/one-source-semantics.md`.
Nested intrinsic programs (call bodies, `try` branches) take no jump.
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
