import Solidity.Semantics.Surface.Lower

/-! Checks of the surface loops (`Surface/Lower.lean`): a loop with
`break` lowers, a stray `break` is refused, and an intrinsic body runs on
the surface as its block. -/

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

/-- info: 'Solidity.Prog.surface_runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prog.surface_runTop

end Solidity.SurfaceChecks
