import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes

/-! Controls for the scope executions of `w3l-control-scope-execution`: a
nested block shadowing a name, an unchecked overflow that wraps, a checked
overflow that fails, an ignoring-mode scope, and a body failure leaving its
block, on both executors. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlScope

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlScope

/-! ## Intrinsic -/

section Intrinsic

variable {C : Contract} {Γ Δ : Ctx}

/-- The `uint` literal `n`. -/
abbrev litU (n : Int) (h : PrimTy.uint.inRange n = true) : Val C Γ .uint := .simple (.lit n h)

/-- `{ uint x = 2; }`, emitted spliced after `uint x = 1;` (`elabBranch`). -/
def inner : Prog C (.val .uint :: Γ) (.val .uint :: .val .uint :: Γ) :=
  .cons (.declLocal .uint (.user "x") (some (litU 2 (by decide)))) .nil

/-- `uint x = 1; { uint x = 2; }`: the nested block shadows `x`. -/
def shadow : Prog C Γ (.val .uint :: .val .uint :: Γ) :=
  (Prog.cons (.declLocal .uint (.user "x") (some (litU 1 (by decide)))) .nil).join inner

/-- The inner `x` (2) is on top; the outer one (1) stays below it, and the
code after the block, weakened past the inner local (`SStmt.place`), reads it
there. -/
theorem shadow_run (σ : State C Γ) :
    ∃ o, Prog.run σ (shadow (C := C)) = .ok o ∧ o.st.env.1.val = 2 ∧
      ((Val.simple (.local (.there .here)) : Val C (.val .uint :: .val .uint :: Γ) .uint).evalT
        o.st).map Subtype.val = .ok 1 :=
  ⟨_, rfl, rfl, rfl⟩

/-- `type(uint256).max`. -/
def maxU : PrimTy.uint.Denote := ⟨2 ^ 256 - 1, by decide +kernel⟩

/-- `1`. -/
def oneU : PrimTy.uint.Denote := ⟨1, by decide⟩

/-- `unchecked { x = type(uint256).max + 1; }`: `uncheckStmts` makes the sum
`+%`, which wraps to 0 (the operation a `.binop` evaluates, `Val.evalT`). -/
theorem unchecked_wraps : ((BinOp.addW.evalT (p := .uint) rfl maxU oneU).map Subtype.val) = some 0 := by
  decide +kernel

/-- The same sum, checked: out of range, it has no value (the guard of
`Prog.withOF` stops the run before it). -/
theorem checked_add_fails : BinOp.add.evalT (p := .uint) rfl maxU oneU = none := by
  decide +kernel

/-- `checked { … }`: a failing overflow guard panics, its continuation unrun. -/
theorem checked_guard_fails (k : TStep C Γ Γ) (σ : State C Γ) :
    TRun.seq (OFMode.checking.guardStmt (.simple (.bool false)) false).runR k σ =
      .error .panic :=
  Tgt.guard_fail .checking false _ k σ rfl

/-- `ignoringOverflow { … }`: a failing guard is exhaustion, not divergence. -/
theorem ignoring_guard (k : TStep C Γ Γ) (σ : State C Γ) :
    TRun.seq (OFMode.ignoring.guardStmt (.simple (.bool false)) false).runR k σ =
      .error .exhausted :=
  Tgt.guard_fail .ignoring false _ k σ rfl

/-- `{ uint x = 1; revert(); } rest`: the body's revert leaves the scope, the
rest unrun and the state discarded. -/
theorem body_failure {Δ : Ctx} (rest : Prog C (.val .uint :: Γ) Δ) (σ : State C Γ) :
    (Prog.join (.cons (.declLocal .uint (.user "x") (some (litU 1 (by decide))))
      (.cons .revert .nil)) rest).run σ = .error .revert :=
  (Tgt.scope_error_iff _ rest σ .revert).mpr (.inl rfl)

/-! ### Placement after a scope (`SStmt.place`) -/

/-- `uint x; { uint y = 2; } s`: `s`, elaborated at `x`, is placed past `y`
(`NCtx.thinInto` drops it), which stays in the typed state. -/
theorem after_block_thin :
    NCtx.thinInto [(.user "x", .val .uint)] [.user "y", .user "x"] [.val .uint, .val .uint] =
      some (.drop (.keep .refl)) := rfl

/-- Names alone select the newest `x`: placement relies on the elaborator never
placing a statement past a local that shadows one it reads. `sol[…]{ uint x = 1;
{ uint x = 2; } z = x; }` is rejected ("already declared"); in `contract!{ … }`,
`#run` gives `z = 1`, the outer `x`. -/
theorem shadow_thin :
    NCtx.thinInto [(.user "x", .val .uint)] [.user "x", .user "x"] [.val .uint, .val .uint] =
      some (.keep (.drop .refl)) := rfl

/-- `{ … } revert();`: the placed, weakened `revert` halts as it does where it
was elaborated. -/
theorem after_block_revert (th : Thin [.val .uint] Δ) (τ : State C [.val .uint])
    (d : TEnv C τ.H Δ) :
    ((Stmt.revert : Stmt C [.val .uint] [.val .uint]).wk th).2.2.run (τ.lift th d) =
      .error .revert :=
  Tgt.place_wk_error (SStmt.of [(.user "x", .val .uint)] .revert) th τ d rfl

end Intrinsic

/-! ## Source -/

section Source

open Solidity.Source

variable {D : Layout}

/-- `unchecked { uint8 x = 255 + 1; }`: the sum wraps to 0. -/
theorem source_unchecked_wraps :
    ((intBin (D := D) IntTy.u8 false .add 255 1).map Val.key) = .ok (some 0) := by
  rfl

/-- The same sum, checked: an arithmetic panic. -/
theorem source_checked_fails :
    intBin (D := D) IntTy.u8 true .add 255 1 = panic .arithmetic := by
  rfl

variable {E : Env}

/-- `uint8 x; { uint8 x; }` in the source: the nested block's `x` is popped at
its close; the outer locals (its own `x` included) and the whole state come
back as they were. -/
theorem source_block_shadow (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    {k : SCtx} {Γ : RCtx} (l : Locals E.layout (.int IntTy.u8 :: Γ))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (x : EMState E []) :
    (execS (R := []) (M := false) G F (n + 4) nps ph
      (.block (k := k) (.stmt (.declVar (.int IntTy.u8)) .nil)) l plan known).run x =
      (.ok (.normal l), x) := by
  rw [Src.block_run G F (n + 3) nps ph _ l plan known x rfl]
  exact Src.close_normal _ _ ((Src.restore_cons _ _ (Nat.le_refl _)).trans (Src.restore_self l))

/-- `unchecked { … } rest`: the inner items run unchecked, and `rest` in the
original frame after the scope closes, from the inner state. -/
theorem source_unchecked_mode (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    {Rs : List STy} {M : Bool} {lp : Bool} {Γ Γ₂ : RCtx}
    (inner : RItems E Rs M ⟨lp, true⟩ Γ Γ) (rest : RItems E Rs M ⟨lp, false⟩ Γ Γ₂)
    (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan) (known : Bool)
    (x y : EMState E [])
    (h : (execItems G { F with checked := false } n nps ph inner l plan known).run x =
      (.ok (.normal l), y)) :
    (execItems G F (n + 1) nps ph (.unchecked inner rest) l plan known).run x =
      (execItems G F n nps ph rest l plan known).run y := by
  rw [Src.unchecked_run G F n nps ph inner rest l plan known x h]
  simp only [Src.uncheckedResult, Src.restore_self]

end Source

#print axioms Src.close_error
#print axioms Src.close_state
#print axioms Src.close_timeout_iff
#print axioms Src.unchecked_timeout_iff
#print axioms Tgt.wrap_ops
#print axioms Tgt.guard_pass
#print axioms Tgt.place_self
#print axioms Tgt.place_wk
#print axioms after_block_thin
#print axioms shadow_thin
#print axioms after_block_revert
#print axioms shadow_run
#print axioms unchecked_wraps
#print axioms checked_add_fails
#print axioms checked_guard_fails
#print axioms ignoring_guard
#print axioms body_failure
#print axioms source_unchecked_wraps
#print axioms source_checked_fails
#print axioms source_block_shadow
#print axioms source_unchecked_mode

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlScope
