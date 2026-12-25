import Solidity.Semantics.Surface.Lower
import Solidity.Backend.Passes.WholeProgram.Correct
import Solidity.Backend.Payments.EntrySuccess

/-!
# Surface loops: the compiled code agrees with the surface run

For a surface body `X` with `X.lowerLoops = .ok s` and a compilation of the
one-statement program `XLower.one s`, the machine code agrees with
`X.runTop`: the typed loop lowering composed with the whole-program theorems
of the checked compiler entry (`Backend/Passes/WholeProgram/Correct.lean`).

**Conditional.** Every theorem about `X.runTop` here takes
`LowerLoopsCorrect` as the explicit hypothesis `lowering`. It is the open
goal `Solidity.Goals.lowerLoopsCorrectV2`; until the plan step
`ss4e-surface-lower-assembly` proves it, these results are conditional on it.
The compiler's own premise `Compilation.Input` also stays a hypothesis.

`Witness` gives one body with a loop, a `break` and a `continue` whose
lowering the compiler accepts, with a state and machine that meet `Input`
and a successful surface run.
-/

namespace Solidity.SurfaceCompiled

open Solidity.Evm Solidity.Evm.Compiler Solidity.Backend.Passes

variable {C : Contract} {Γ Δ : Ctx} {X : XProg C Γ Δ} {s : Stmt C Γ Γ}

/-- **The compiled program runs as the surface body**, conditional on
`LowerLoopsCorrect`: the one-statement program of the lowered block runs as
the block (`run_singleton`, unconditional), and the block as `X.runTop`. Both are
equalities of `TRes`, so they cover the normal result and every `THalt`. -/
theorem one_run (lowering : LowerLoopsCorrect) (lowered : X.lowerLoops = .ok s)
    (σ : State C Γ) :
    (XLower.one s).run σ = s.run σ ∧ (XLower.one s).run σ = X.runTop σ :=
  have single := Memory.LoopScopes.run_singleton s σ
  ⟨single, single.trans (lowering C Γ Δ X s σ lowered)⟩

variable {b L frame : Nat} {F : Frag Γ} {base : Nat → Fin W} {σ : State C Γ} {m : Machine}

/-- **The three outcomes**, conditional on `LowerLoopsCorrect`: at a state and
machine that meet the compilation's `Input`, the surface run and the machine
both succeed in related states; or the surface run reverts or panics and the
machine reverts; or the surface run diverges and the machine faults. -/
theorem exact (lowering : LowerLoopsCorrect) (lowered : X.lowerLoops = .ok s)
    (result : Compilation b F (XLower.one s)) (input : result.Input L frame base σ m) :
    (∃ o m', X.runTop σ = .ok o ∧ run result.code m = .ok m' 0 ∧ m'.stack = m.stack ∧
      result.Rep (L + Evm.Prog.pushes (XLower.one s)) frame base σ m o.st m') ∨
    ((X.runTop σ = .error .revert ∨
        ((XLower.one s).asserts = true ∧ X.runTop σ = .error .panic)) ∧
      run result.code m = .revert) ∨
    (X.runTop σ = .error .diverge ∧ run result.code m = .fault) := by
  simpa only [(one_run lowering lowered σ).2] using WholeProgram.exact result input

/-- **Success**, conditional on `LowerLoopsCorrect`: a successful surface run
is matched by a successful machine run, its stack as it was, in the state the
compilation's `Rep` relates. -/
theorem success (lowering : LowerLoopsCorrect) (lowered : X.lowerLoops = .ok s)
    (result : Compilation b F (XLower.one s)) (input : result.Input L frame base σ m)
    {o : Solidity.Out C σ.H Γ} (ran : X.runTop σ = .ok o) :
    ∃ m', run result.code m = .ok m' 0 ∧ m'.stack = m.stack ∧
      result.Rep (L + Evm.Prog.pushes (XLower.one s)) frame base σ m o.st m' :=
  WholeProgram.success result input ((one_run lowering lowered σ).2.trans ran)

/-- **Revert**, conditional on `LowerLoopsCorrect`: the machine reverts exactly
when the surface run reverts, or the lowered program has an `assert` and the
surface run panics. -/
theorem revert_iff (lowering : LowerLoopsCorrect) (lowered : X.lowerLoops = .ok s)
    (result : Compilation b F (XLower.one s)) (input : result.Input L frame base σ m) :
    run result.code m = .revert ↔
      X.runTop σ = .error .revert ∨
        ((XLower.one s).asserts = true ∧ X.runTop σ = .error .panic) := by
  simpa only [(one_run lowering lowered σ).2] using WholeProgram.revert_iff result input

/-- **Divergence**, conditional on `LowerLoopsCorrect`: the machine faults
exactly when the surface run diverges. -/
theorem fault_iff (lowering : LowerLoopsCorrect) (lowered : X.lowerLoops = .ok s)
    (result : Compilation b F (XLower.one s)) (input : result.Input L frame base σ m) :
    run result.code m = .fault ↔ X.runTop σ = .error .diverge := by
  rcases exact lowering lowered result input with
    ⟨_, _, hs, ht, _⟩ | ⟨hs | ⟨_, hs⟩, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht]

/-! ## The result is not empty -/

namespace Witness

/-- A contract with no state variables. -/
def C0 : Contract := {vars := []}

/-- `bool x = false; for (; true; x = true) { if (x) { break; } continue; }`:
the first turn continues, the second breaks. -/
def body : XProg C0 [] [.val .bool] :=
  .cons (.stmt (.declLocal .bool (.user "x") (some (.simple (.bool false)))))
    (.cons (.loop .auto .nil (.simple (.bool true))
        (.cons (.ite (.simple (.local .here)) (.cons .brk .nil) .nil) (.cons .cont .nil))
        (.cons (.assignLocal .here (.simple (.bool true))) .nil))
      .nil)

/-- Its lowered block. -/
def block : Stmt C0 [] [] :=
  match body.lowerLoops with
  | .ok s => s
  | .error _ => .revert

theorem lowers : body.lowerLoops = .ok block := rfl

/-- A fresh contract with no funds, and a fresh machine. -/
abbrev state : State C0 [] := freshT C0 0 W_pos ⟨0, W_pos⟩
abbrev machine : Machine := Machine.init (fun _ => 0) ⟨0, W_pos⟩

theorem in_fragment : (inFragP (Frag.init []) (XLower.one block)).isSome = true := by
  decide +kernel

/-- **The checked entry accepts the lowered loop**, by its core branch, and a
fresh state and machine meet the compilation's `Input`. -/
theorem accepted (base : Nat → Fin W) :
    ∃ result, Compiler.compile 0 (Frag.init []) (XLower.one block) = some result ∧
      result.Input 1 0 base state machine :=
  have cert := (Option.some_get in_fragment).symm
  ⟨.core _ cert, compile_core_some cert,
    Sim.init C0 0 W_pos _ ⟨0, W_pos⟩ rfl, by decide +kernel⟩

/-- The surface run of `body` succeeds, unconditionally. -/
theorem runs : ∃ o, body.runTop state = .ok o := by
  simp only [XProg.runTop, body, XProg.run, XStmt.run, XRun.seq, XRun.loop]
  rw [show XRun.stmt _ state = .ok (.normal _) from rfl]
  dsimp only
  rw [TLoop.run_of_iterN (n := 3) rfl]
  exact ⟨_, rfl⟩

/-- The success theorem applied to the witness, conditional on
`LowerLoopsCorrect`: the code compiled for `body` runs to success. -/
theorem compiled_runs (lowering : LowerLoopsCorrect) :
    ∃ result, Compiler.compile 0 (Frag.init []) (XLower.one block) = some result ∧
      ∃ m', run result.code machine = .ok m' 0 := by
  obtain ⟨result, compiled, input⟩ := accepted fun _ => ⟨0, W_pos⟩
  obtain ⟨_, ran⟩ := runs
  obtain ⟨m', ok, _⟩ := success lowering lowers result input ran
  exact ⟨result, compiled, m', ok⟩

end Witness

end Solidity.SurfaceCompiled

/-! ## Axioms: Lean's three -/

/-- info: 'Solidity.SurfaceCompiled.one_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.one_run

/-- info: 'Solidity.SurfaceCompiled.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.exact

/-- info: 'Solidity.SurfaceCompiled.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.success

/-- info: 'Solidity.SurfaceCompiled.revert_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.revert_iff

/-- info: 'Solidity.SurfaceCompiled.fault_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.fault_iff

/-- info: 'Solidity.SurfaceCompiled.Witness.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.Witness.accepted

/-- info: 'Solidity.SurfaceCompiled.Witness.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.Witness.runs

/-- info: 'Solidity.SurfaceCompiled.Witness.compiled_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceCompiled.Witness.compiled_runs
