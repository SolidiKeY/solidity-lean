import Solidity.Semantics.Surface.Lower

/-!
# The loop lowering on embedded intrinsic programs

The case of `LowerLoopsCorrect` (`Surface/Lower.lean`) whose surface body is
`P.surface`, for an intrinsic sequence `P`: no loop, no jump, no surface `if`
or block (a loop, `if` or block inside `P` is an intrinsic statement).

* `Prog.surface_lower`: through every thinning and flags the lowering is the
  weakening `P.wk th`, so no guard is inserted.
* `Prog.surface_lowerLoops`: the whole body's lowering succeeds, with the block
  `Prog.retBlock P`.
* `Prog.surface_lowerLoops_run`: that block runs as `P.surface.runTop`, every
  halt included.
* `IntrinsicCheck`: an instance with a declaration, a storage write and a
  statement that reverts, and its prefix that ends normally.
-/

namespace Solidity

variable {C : Contract} {Γ Δ : Ctx}

/-- **An embedded sequence lowers to its weakening**, whatever the thinning
and the flags: same target context, no guard. -/
theorem Prog.surface_lower : {Γ Δ : Ctx} → (P : Prog C Γ Δ) → ∀ {Γt : Ctx} (th : Thin Γ Γt)
    (f : XLower.Flags Γt), P.surface.lower th f = .ok ⟨(P.wk th).1, (P.wk th).2.2⟩
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons s P, _, th, f => by
    simp only [Prog.surface, XProg.lower, XStmt.lower, pure, Except.pure, bind, Except.bind,
      Prog.surface_lower P]
    rfl

/-- What `P.surface` lowers to: the `return` flag declared, then `P` weakened
past it. -/
def Prog.retBlock (P : Prog C Γ Δ) : Stmt C Γ Γ :=
  .block (.cons (.declLocal .bool (.user "ret") (some (.simple (.bool false))))
    (P.wk (.drop .refl)).2.2)

/-- **The lowering of an embedded sequence succeeds.** -/
theorem Prog.surface_lowerLoops (P : Prog C Γ Δ) : P.surface.lowerLoops = .ok P.retBlock := by
  simp only [XProg.lowerLoops, Prog.surface_lower, bind, Except.bind]
  rfl

/-- The block under the `return` flag runs as the block of the sequence: the
flag is popped with the block's locals. -/
theorem Prog.retBlock_run (P : Prog C Γ Δ) (σ : State C Γ) :
    P.retBlock.run σ = (Stmt.block P).run σ := by
  have hr : TWkRel (.drop .refl) _ ((P.run σ).map (Out.drop P.ext))
      (((P.wk (.drop .refl)).2.2.run (σ.push (t := .val .bool) false)).map (Out.drop _)) :=
    TWkRel.drop (Prog.wk_over P (.drop .refl))
      (Prog.run_wk P (.drop .refl) σ (σ.push (t := .val .bool) false).env)
  show (((P.wk (.drop .refl)).2.2.run (σ.push (t := .val .bool) false)).map _).map
    (Out.drop ((Ext.push .refl).trans _)) = (P.run σ).map (Out.drop P.ext)
  revert hr
  cases P.run σ <;> cases (P.wk (.drop .refl)).2.2.run (σ.push (t := .val .bool) false) <;>
    intro hr
  · exact congrArg Except.error (Eq.symm hr)
  · cases hr
  · cases hr
  · obtain ⟨d, _, hb⟩ := hr
    have hb' := congrArg (Out.drop (.push .refl)) hb
    simp only [Out.drop, State.drop, ← TEnv.drop_trans] at hb'
    exact congrArg Except.ok hb'

/-- **The lowering is correct on embedded intrinsic sequences**: whatever it
returns runs as the surface body from every state, the same final state or the
same halt, `diverge` included. -/
theorem Prog.surface_lowerLoops_run (P : Prog C Γ Δ) {s : Stmt C Γ Γ}
    (hs : P.surface.lowerLoops = .ok s) (σ : State C Γ) : s.run σ = P.surface.runTop σ := by
  rw [Prog.surface_lowerLoops] at hs
  cases hs
  rw [Prog.retBlock_run, Prog.surface_runTop]

/-! ## An instance -/

namespace IntrinsicCheck

/-- `uint x;` -/
def C1 : Contract := {vars := [("x", .prim .uint)]}

/-- `uint y = 7; x = y;` -/
def write : Prog C1 [] [.val .uint] :=
  .cons (.declLocal .uint (.user "y") (some (.simple (.lit 7 rfl))))
    (.cons (.assign (.root "x" rfl) (.val (.simple (.local .here)))) .nil)

/-- `uint y = 7; x = y; require(false);` -/
def halting : Prog C1 [] [.val .uint] :=
  .cons (.declLocal .uint (.user "y") (some (.simple (.lit 7 rfl))))
    (.cons (.assign (.root "x" rfl) (.val (.simple (.local .here))))
      (.cons (.require (.simple (.bool false))) .nil))

/-- `x` and the locals left after a run from the initial state. -/
def seen (r : TRes (Out C1 (State.init C1).H [])) : TRes (PrimTy.uint.Denote × Unit) := do
  let o ← r
  pure (← (Val.read (.root "x" rfl) : Val C1 [] .uint).evalT o.st, o.st.env)

/-- The first two statements lowered: two declarations, the flag's first, and
the write of the second local. -/
example : write.surface.lowerLoops = .ok (.block
    (.cons (.declLocal .bool (.user "ret") (some (.simple (.bool false))))
      (.cons (.declLocal .uint (.user "y") (some (.simple (.lit 7 rfl))))
        (.cons (.assign (.root "x" rfl) (.val (.simple (.local .here)))) .nil)))) := rfl

/-- Computed: the lowered block and the surface body both write 7 to `x` and
leave no local. -/
theorem write_runs : seen (write.retBlock.run (.init C1)) = .ok (⟨7, rfl⟩, ()) ∧
    seen (write.surface.runTop (.init C1)) = .ok (⟨7, rfl⟩, ()) := ⟨rfl, rfl⟩

/-- Computed: with the `require` both revert. -/
theorem halting_reverts : halting.retBlock.run (.init C1) = .error .revert ∧
    halting.surface.runTop (.init C1) = .error .revert := ⟨rfl, rfl⟩

/-- The theorem at the instance, from every state. -/
example (s : Stmt C1 [] []) (hs : halting.surface.lowerLoops = .ok s) (σ : State C1 []) :
    s.run σ = halting.surface.runTop σ :=
  halting.surface_lowerLoops_run hs σ

end IntrinsicCheck

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.Prog.surface_lower' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Prog.surface_lower
/-- info: 'Solidity.Prog.surface_lowerLoops' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Prog.surface_lowerLoops
/-- info: 'Solidity.Prog.retBlock_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.retBlock_run
/-- info: 'Solidity.Prog.surface_lowerLoops_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.surface_lowerLoops_run
/-- info: 'Solidity.IntrinsicCheck.write_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.IntrinsicCheck.write_runs
/-- info: 'Solidity.IntrinsicCheck.halting_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.IntrinsicCheck.halting_reverts
