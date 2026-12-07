import Solidity.Semantics.RunFuel

/-! Capture-preserving adapters for the unchecked signed-negation producer.
These equations retain both producer temporaries and the complete target state.
The receipt-derived producer equation and Source simulation are separate obligations.
-/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerNegation

variable {C : Contract} {Γ : Ctx}

/-- The two captures precede the destination write, including when it aliases
an operand. The second expression reads the context extended by the first. -/
def captures (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (first : Val C Γ .uint) (second : Val C (.val .uint :: Γ) .int) :
    Prog C Γ (.val .int :: .val .uint :: Γ) :=
  .cons (.declLocal .uint unsignedName (some first))
    (.cons (.declLocal .int signedName (some second))
      (.cons (.assignLocal (.there (.there out)) (.simple (.local .here))) .nil))

/-- Exact execution, including the first failing cast, with no projection of
successful states and no removal of either capture. -/
theorem captures_run (unsignedName signedName : Var) (out : Idx Γ (.val .int))
    (first : Val C Γ .uint) (second : Val C (.val .uint :: Γ) .int)
    (target : State C Γ) (fuel : Nat) :
    (captures unsignedName signedName out first second).runF fuel target = (do
      let u ← first.evalT target
      let v ← second.evalT (target.push (t := .val .uint) u)
      pure (⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
        List.prefix_refl _⟩ : Out C target.H (.val .int :: .val .uint :: Γ))) := by
  change (captures unsignedName signedName out first second).run target = _
  change TRun.seq (TRun.declLocal .uint (some first))
    (TRun.seq (TRun.declLocal .int (some second))
      (TRun.seq (TRun.assignLocal (.there (.there out)) (.simple (.local .here))) TRun.nil)) target = _
  unfold TRun.seq TRun.declLocal TRun.assignLocal TRun.nil
  dsimp only
  cases hfirst : first.evalT target with
  | error err => rfl
  | ok u =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases hsecond : second.evalT (target.push (t := .val .uint) u) with
    | error err => rfl
    | ok v => rfl

#print axioms captures_run
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerNegation
