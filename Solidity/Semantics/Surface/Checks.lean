import Solidity.Semantics.Surface.Lower

/-! Checks of the surface loops (`Surface/Lower.lean`): a loop with
`break` lowers, a stray `break` is refused, an intrinsic body runs on the
surface as its block, and `LowerLoopsCorrect` is the stated equality. -/

namespace Solidity.SurfaceChecks

def C0 : Contract := {vars := []}
abbrev G : Ctx := [.val .uint]

/-- `while (true) { break; }`. -/
def brkLoop : XProg C0 G G := .cons (.loop .auto .nil (.simple (.bool true)) (.cons .brk .nil) .nil) .nil

theorem brkLoop_lowers : (match brkLoop.lowerLoops with | .ok _ => true | .error _ => false) = true :=
  by decide

theorem stray_refused : (XProg.cons .brk .nil : XProg C0 G G).lowerLoops = .error "break outside a loop" :=
  rfl

theorem intrinsic_body (σ : State C0 G) :
    XProg.runTop σ (Prog.surface (Prog.nil : Prog C0 G G)) = (Stmt.block .nil).run σ :=
  Prog.surface_runTop _ _

theorem statement : LowerLoopsCorrect ↔ ∀ (C : Contract) (Γ Δ : Ctx) (X : XProg C Γ Δ)
    (s : Stmt C Γ Γ) (σ : State C Γ), X.lowerLoops = .ok s → s.run σ = X.runTop σ :=
  Iff.rfl

end Solidity.SurfaceChecks
