import Solidity.Semantics.Surface.Lower

/-! Checks of the surface loops (`Surface/Lower.lean`): `while (true) { break; }`
lowers and its surface run ends, a stray `break` is refused, and the axioms of
`Prog.surface_runTop`. No check here runs a lowered program. -/

namespace Solidity.SurfaceChecks

def C0 : Contract := {vars := []}
abbrev G : Ctx := [.val .uint]

/-- `while (true) { break; }`. -/
def brkLoop : XProg C0 G G := .cons (.loop .auto .nil (.simple (.bool true)) (.cons .brk .nil) .nil) .nil

theorem brkLoop_lowers : (match brkLoop.lowerLoops with | .ok _ => true | .error _ => false) = true :=
  by decide

theorem stray_refused : (XProg.cons .brk .nil : XProg C0 G G).lowerLoops = .error "break outside a loop" :=
  rfl

/-- On the surface, `brkLoop` ends normally with the state unchanged. -/
theorem brkLoop_runs (σ : State C0 G) : brkLoop.runTop σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  simp only [XProg.runTop, brkLoop, XProg.run, XStmt.run, XRun.seq, XRun.loop]
  rw [TLoop.run_of_iterN (n := 2) rfl]
  rfl

/-- info: 'Solidity.Prog.surface_runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prog.surface_runTop

end Solidity.SurfaceChecks
