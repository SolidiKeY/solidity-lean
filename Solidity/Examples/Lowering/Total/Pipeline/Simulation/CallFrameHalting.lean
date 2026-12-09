import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameHalting

/-! Kernel-checked controls for halting arguments, a missing callee and a
memory return slot, on the Source result functions and on actual intrinsic
`Stmt.call` runs. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallFrameHalting

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameHalting

namespace SourceControls

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx}

/-- A reverting first argument: its data and state are the call's; the callee
(here one that would succeed) never runs. -/
example (st : AssumptionV2.State E Γ) (data : Roadmap.Bytes)
    (convert : RVal E.layout .bool → AM E Γ (Source.Val E.layout .bool))
    (rest : AM E Γ (Vals E.layout [])) :
    SourceCall.argument (AM.halt (.revert data)) convert rest st =
        (.error (.source (.revert data)), st) ∧
      SourceCall.call (rs := [.bool]) (AM.halt (.revert data) : AM E Γ (Vals E.layout [.bool]))
        (fun _ => pure (.val (.bool true))) st = (.error (.source (.revert data)), st) :=
  ⟨rfl, rfl⟩

/-- A panicking remainder (the second argument) after a first argument that
runs and converts: the panic payload, in the state they left. -/
example (st : AssumptionV2.State E Γ) :
    SourceCall.argument (τ := .bool) (pure (.val (.bool true)))
        (fun _ => pure (.bool true))
        (AM.halt (.revert (panicData .divZero)) : AM E Γ (Vals E.layout [.bool])) st =
      (.error (.source (.revert (panicData .divZero))), st) := rfl

/-- A missing callee: `InternalStep.run` is stuck without zeroing, and the
exit puts the payload on the caller's locals with the global state unchanged. -/
example (G : Glob E) (F : Fr) (n : Nat) (bodyCall : BodyCall G) (path : List Nat) (d : Decl)
    (outer : Locals E.layout Γ) (global : AssumptionV2.State E [])
    (missing : G.prog.body (G.dispatchFn F.contract d) = none) :
    SourceCall.exit outer ((InternalStep.run G F n true bodyCall path d (.nil : Vals E.layout [])
        [.bool]).run (L0 E, global.2)) =
      (.error (.source (.stuck "function without a body")), (outer, global.2)) := by
  rw [SourceCall.internal_missing G F n true bodyCall path d _ _ missing]; rfl

end SourceControls

namespace IntrinsicControls

variable {C : Contract}

/-- Solidity: `1 / 0`, which reverts in the typed semantics (solc: `Panic(0x12)`). -/
private def divZero {Γ : Ctx} : Val C Γ .uint :=
  .binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide)))

/-- `f(1 / 0, 2)`: the first argument reverts, nothing else runs. -/
example {Γ : Ctx} (σ : State C Γ) (f : Name) (x y : Var) :
    Stmt.run σ (.call f ((Args.nil.snoc .uint x divZero).snoc .uint y
      (.simple (.lit 2 (by decide)))) .none (.cons (.assert (.simple (.bool false))) .nil)) =
      .error .revert := rfl

/-- `f(2, 1 / 0)`: the first argument is read, the second reverts (where
Source and solc panic: an intrinsic argument halts only by `revert`). -/
example {Γ : Ctx} (σ : State C Γ) (f : Name) (x y : Var) :
    Stmt.run σ (.call f ((Args.nil.snoc .uint x (.simple (.lit 2 (by decide)))).snoc .uint y
      divZero) .none .nil) = .error .revert := rfl

/-- `uint[] memory r = f();` with `f` returning its fresh default array: the
slot's reference lands on top of the caller's locals. -/
example (σ : State C [.val .bool]) (f : Name) (r : Var) :
    Stmt.run σ (.call f .nil (.mem (.array (.prim .uint)) r rfl rfl) .nil) =
      .ok ⟨((σ.withEnv (Δ := []) ()).allocDefaultG (.array (.prim .uint)) rfl).st.withEnv
          (some ((σ.withEnv (Δ := []) ()).allocDefaultG (.array (.prim .uint)) rfl).val, σ.env.1, ()),
        ((σ.withEnv (Δ := []) ()).allocDefaultG (.array (.prim .uint)) rfl).ext⟩ := rfl

end IntrinsicControls

/-- Surface check only, no concrete run. -/
example : True := by
  have := @SourceHalt.argument_first; have := @SourceHalt.argument_convert
  have := @SourceHalt.argument_rest; have := @SourceHalt.expression_arguments
  have := @SourceHalt.expression_missing; have := @SourceHalt.expression_mismatch
  have := @SourceHalt.expression_zeroing; have := @IntrinsicHalt.call_arguments
  have := @IntrinsicHalt.call_enter; have := @IntrinsicHalt.arguments_revert
  have := @IntrinsicHalt.evalT_snoc_earlier; have := @IntrinsicHalt.evalT_snoc_last
  have := @IntrinsicHalt.enter_storage; have := @IntrinsicHalt.exit_storage
  have := @related_arguments; have := @related_missing; have := @related_mismatch
  have := @related_zeroing; have := @SourceHalt.call_arguments
  have := @SourceHalt.converted_first; have := @SourceHalt.converted_convert
  have := @SourceHalt.converted_rest; have := @IntrinsicHalt.run_arguments
  have := @run_entered; have := @IntrinsicHalt.enter_mem; have := @IntrinsicHalt.exit_mem
  have := @IntrinsicHalt.evalT_snocStorage_earlier; have := @IntrinsicHalt.evalT_snocStorage_last
  have := @IntrinsicHalt.evalT_snocMemory_earlier; have := @IntrinsicHalt.evalT_snocMemory_last
  trivial

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallFrameHalting
