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

/-- A panicking second argument after a successful first: the panic payload,
in the state the first left. -/
example (st : AssumptionV2.State E Γ) :
    SourceCall.argument (τ := .bool) (pure (.val (.bool true)))
        (fun _ => pure (.bool true))
        (AM.halt (.revert (panicData .divZero)) : AM E Γ (Vals E.layout [.bool])) st =
      (.error (.source (.revert (panicData .divZero))), st) := rfl

/-- A missing callee after the arguments: the stuck payload on the caller's
locals, with the arguments' global state. -/
example (st : AssumptionV2.State E Γ) (vs : Vals E.layout []) :
    SourceCall.call (rs := [.bool]) (pure vs)
        (fun _ => AM.halt (.stuck "function without a body")) st =
      (.error (.source (.stuck "function without a body")), st) := rfl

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
  have := @related_zeroing
  trivial

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallFrameHalting
