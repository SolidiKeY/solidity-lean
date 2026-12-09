import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

/-! Kernel-checked controls for the internal-call frame equations: a single
return, an early return, several return slots and a halting callee, on the
Source result functions and on actual intrinsic `Stmt.call` runs. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallFrameExecution

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

namespace SourceControls

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx}

/-- A single return: the slot's value, the callee's global state, the caller's locals. -/
example (outer : Locals E.layout Γ) (st : AssumptionV2.State E []) :
    SourceCall.exit outer (SourceCall.deliver [.bool] (.ok (.cons (.bool true) .nil), st)) =
      (.ok (.val (.bool true)), (outer, st.2)) := rfl

/-- An early return keeps the frame as it stands, block locals included. -/
example (st : AssumptionV2.State E []) (frame : Locals E.layout [.bool])
    (block : Locals E.layout [.bool, .bool]) :
    SourceCall.bodyExit (Δ := [.bool, .bool]) (.ok (.ret frame), st) = (.ok frame, st) ∧
      SourceCall.bodyExit (Γ := [.bool, .bool]) (Δ := [.bool]) (.ok (.brk block), st) =
        (.error (.source (.stuck "break outside a loop")), st) := ⟨rfl, rfl⟩

/-- Normal completion drops the block local first; both ways deliver the slot. -/
example (st : AssumptionV2.State E []) :
    SourceCall.deliver [.bool] (SourceCall.bodyExit (Γ := [.bool])
        (.ok (.normal (.cons (.bool false) (.cons (.bool true) .nil))), st)) =
      (.ok (.val (.bool true)), st) ∧
    SourceCall.deliver [.bool] (SourceCall.bodyExit (Γ := [.bool]) (Δ := [.bool, .bool])
        (.ok (.ret (.cons (.bool true) .nil)), st)) = (.ok (.val (.bool true)), st) := ⟨rfl, rfl⟩

/-- Several return slots: the frame holds them in reverse; the tuple is in order. -/
example (st : AssumptionV2.State E []) :
    SourceCall.deliver [.bool, .bool]
        (.ok (.cons (.bool false) (.cons (.bool true) .nil)), st) =
      (.ok (.tuple (.cons (.val (.bool true)) (.cons (.val (.bool false)) .nil))), st) := rfl

/-- A reverting (or panicking: `panicData`) callee: its data, its state, the caller's locals. -/
example (outer : Locals E.layout Γ) (st : AssumptionV2.State E []) (data : Roadmap.Bytes) :
    SourceCall.exit outer (SourceCall.deliver (Δ := [.bool]) [.bool]
        (.error (.source (.revert data)), st)) =
      (.error (.source (.revert data)), (outer, st.2)) := rfl

end SourceControls

namespace IntrinsicControls

variable {C : Contract}

/-- A single return of the bound parameter: `r = x;` lands in the caller's local. -/
example (σ : State C [.val .bool]) (f : Name) (r x : Var) :
    Stmt.run σ (.call f (Args.nil.snoc .bool x (.simple (.bool true))) (.val .bool r (some .here))
      (.cons (.assignLocal .here (.simple (.local Idx.here.there))) .nil)) =
      .ok ⟨σ.setLocal .here true, List.prefix_refl _⟩ := rfl

/-- An early return: the slot is set, the return flag guards the rest of the
body, and the flag ends with the frame. -/
example (σ : State C [.val .bool]) (f : Name) (r flag : Var) :
    Stmt.run σ (.call f .nil (.val .bool r (some .here))
      (.cons (.assignLocal .here (.simple (.bool true)))
        (.cons (.declLocal .bool flag (some (.simple (.bool true))))
          (.cons (.ite (.simple (.local .here)) .nil
            (.cons (.assignLocal Idx.here.there (.simple (.bool false))) .nil)) .nil)))) =
      .ok ⟨σ.setLocal .here true, List.prefix_refl _⟩ := rfl

/-- Several return slots, exported in order on the caller's locals. -/
example (σ : State C []) (f : Name) (r₁ r₂ : Var) :
    Stmt.run σ (.call f .nil (.rets ((RetBinders.nil.snoc .bool r₁).snoc .bool r₂))
      (.cons (.assignLocal Idx.here.there (.simple (.bool true))) .nil)) =
      .ok ⟨σ.withEnv (Δ := [.val .bool, .val .bool]) (false, true, ()), List.prefix_refl _⟩ := rfl

/-- A reverting callee and a panicking one: the call halts the same way. -/
example {Γ : Ctx} (σ : State C Γ) (f : Name) :
    Stmt.run σ (.call f .nil .none (.cons .revert .nil)) = .error .revert ∧
      Stmt.run σ (.call f .nil .none (.cons (.assert (.simple (.bool false))) .nil)) =
        .error .panic := ⟨rfl, rfl⟩

/-- A recursive call at its bottom frame is exhausted, not divergent. -/
example {Γ : Ctx} (σ : State C Γ) (f : Name)
    (step : Nat → (Unit → Prog C ([] ++ []) ([] ++ [])) → Prog C ([] ++ []) ([] ++ [])) :
    Stmt.run σ (.callRec f 0 .nil .none fun _ => recUnroll Prog.recBase step 0) =
      .error .exhausted := IntrinsicCall.unrolled_bottom σ f .nil .none step

end IntrinsicControls

/-- Surface check only, no concrete run: the exported equations that no
control above instantiates still elaborate under their names. -/
example : True := by
  have := @SourceCall.converted_nil; have := @SourceCall.converted_cons
  have := @SourceCall.internal_missing; have := @SourceCall.internal_mismatch
  have := @SourceCall.modifiers_nil; have := @SourceCall.family_run
  have := @SourceCall.family_body_nil; have := @SourceCall.family_timeout
  have := @IntrinsicCall.unrolled_frame; have := @IntrinsicCall.call_halt
  have := @IntrinsicCall.exit_flag; have := @IntrinsicCall.exit_none
  have := @IntrinsicCall.exit_val; have := @IntrinsicCall.exit_rets; have := @related
  trivial

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.CallFrameExecution
