import Solidity.Semantics.Surface.LowerCorrect.SourceTurn

/-!
# The source `for` loop: a stopped run and its body

Two facts beside the turns of `SourceTurn.lean`, which has the turn of
`XRun.loop` (`XRun.loopTurn`), its equations and `XRun.leave`:

* `XRun.forRun_stopped`: from a flag other than `.go` the loop's run ends where
  it is, whatever its turn;
* `XRun.loop_congr_body`: a body that agrees on every state gives the same
  loop.
-/

namespace Solidity.XRun

variable {C : Contract} {Γ Γc Γ₁ Γu : Ctx} {H : HTy}

/-- **From a flag other than `.go` no turn is run**: whatever the turn `f`,
the run ends where it started. -/
theorem forRun_stopped {f : Out C H Γ × Stop → TRes (Out C H Γ × Stop)} {o : Out C H Γ}
    {k : Stop} (h : k ≠ .go) : TLoop.run f goOn (o, k) = .ok (o, k) :=
  TLoop.run_of_iterN (n := 1) (by simp only [TLoop.iterN, step_stop h])

/-- **The loop reads its body only as a function of the state**: one that
agrees with it on every state gives the same loop. -/
theorem loop_congr_body {hc : Ext Γ Γc} {pre : TStep C Γ Γc} {c : Val C Γc .bool}
    {h₁ : Ext Γ Γ₁} {body body' : XStep C Γ Γ₁} {hu : Ext Γ Γu} {u : TStep C Γ Γu}
    (h : ∀ σ, body σ = body' σ) :
    loop hc pre c h₁ body hu u = loop hc pre c h₁ body' hu u := by
  rw [show body = body' from funext h]

end Solidity.XRun

/-! ## Axioms -/

/-- info: 'Solidity.XRun.forRun_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forRun_stopped
/-- info: 'Solidity.XRun.loop_congr_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loop_congr_body
