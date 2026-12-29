import Solidity.Tools.Goal
import Solidity.Goals.LoweringDiagram
import Solidity.Goals.LoweringSession
import Solidity.Goals.IntrinsicSession
import Solidity.Goals.IntrinsicStorage

/-!
# The frame-aware lowering diagram contract, v2

`Diagram.Simulates` (`Goals/LoweringDiagram.lean`) asks its run clauses at every
Source frame. A static frame reverts in Source at a storage write the model
completes, and an unchecked frame wraps where the model panics, so v1 is not
provable at such bodies (`Sim/Match.lean`, "Limitations").

* `FrameRel G F σ` is fixed here, not a diagram field, so a diagram cannot
  choose an empty frame relation.
* Without `Diagram.FrameTotal` a global relation that pins a transaction field
  would leave the run clauses of `SimulatesV2` vacuous at other frames.
* `D.Simulates` gives `D.SimulatesV2` (`Sim/Match/DiagramV2.lean`), and the v1
  goal, with `D.FrameTotal` for its diagram, gives the v2 goal. Do not use the converse:
  `SimulatesV2` says nothing at a static or unchecked frame.

## Limitations

* `FrameTotal` and the frame premise speak of one body's frame. That the frames
  of a session's calls satisfy `FrameRel` is `SessionLift`'s to establish
  (`Sim/Session/Forward.lean`, `MatchedFrames`); it is not stated here.
* The limitations of `Goals/LoweringSim.lean` (existential source, relations
  bound only by reflection and matching, production names) carry over.
-/

namespace Solidity.Goals

namespace Shrink.Lowering

open Solidity.Lowering.V07 (ContextMap IntValueRel integerPrim)

variable [FreshNames]

/-- **The frame relation**: the Source frame is the model's transaction (own
address, sender, value, timestamp), not static, checked. -/
def FrameRel {E : Source.Env} {C : Contract} {Γ : Ctx} (G : Source.Glob E) (F : Source.Fr)
    (σ : State C Γ) : Prop :=
  (F.this.val : Int) = σ.tx.selfAddress.1 ∧ (F.sender.val : Int) = σ.tx.msgSender.1 ∧
  σ.tx.msgValue.1 = (F.value.val : Int) ∧ σ.tx.timestamp.1 = (G.timestamp.val : Int) ∧
  F.static = false ∧ F.checked = true

/-- **v2 obligations**: `Diagram.Simulates`, run clauses only at `FrameRel` frames. -/
def Diagram.SimulatesV2 (D : Diagram) : Prop :=
  (∀ {Dl : Source.Layout} {C : Contract} {H : HTy} (v : Source.Val Dl .bool) (b : Bool),
    D.valRel (C := C) (H := H) .bool (.val .bool) v b → v = .bool b) ∧
  (∀ {Dl : Source.Layout} {C : Contract} {H : HTy} (t : Source.IntTy) (v : Source.Val Dl (.int t))
    (x : (integerPrim t).Denote), D.valRel (C := C) (H := H) (.int t) (.val (integerPrim t)) v x →
      IntValueRel t v x) ∧
  (∀ n n', n ≤ n' → D.fuel n ≤ D.fuel n') ∧
  ∀ (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ),
    Production b u → Accepted u → D.Assoc b u m →
    LowerFresh b u ∧
    (∀ src : Source.EMState b.E b.ctx, ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env ∧ D.globRel src.2 tgt) ∧
    ∃ emb : Thin u.Γ u.output.program.1,
    ∀ (G : Source.Glob b.E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph b.E))
      (src : Source.EMState b.E b.ctx) (tgt : State u.C u.Γ),
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env → D.globRel src.2 tgt →
      FrameRel G F tgt →
      (∀ n, (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        D.Final m emb (sourceRun b G F n nps ph src) (u.output.program.2.runF (D.fuel n) tgt)) ∧
      (∀ n n', n ≤ n' → (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        sourceRun b G F n' nps ph src = sourceRun b G F n nps ph src) ∧
      (∀ n, u.output.program.2.runF n tgt ≠ .error .diverge →
        ∃ j, D.Final m emb (sourceRun b G F j nps ph src) (u.output.program.2.runF n tgt))

/-- **Initial matching is total at every transactional frame**: for an associated, accepted
production run, every Source state, world and non-static checked frame has a related model
state that `FrameRel` relates to the frame. -/
def Diagram.FrameTotal (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ),
    Production b u → Accepted u → D.Assoc b u m →
    ∀ (G : Source.Glob b.E) (F : Source.Fr), F.static = false → F.checked = true →
    ∀ src : Source.EMState b.E b.ctx, ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env ∧ D.globRel src.2 tgt ∧ FrameRel G F tgt

end Shrink.Lowering

open Solidity.Goal

/-- Production lowering on t0's fragment by one simulation diagram at transactional frames (v2 of
`loweringBySimulation`), under production fresh names, lifted to intrinsic session semantics. -/
@[goal Solidity.Correctness.Lowering.Sim.lowering_producer_v2 "ls3-lowering-compose" ←
    intrinsicSessionSemantics intrinsicStorageAccounting]
def loweringBySimulationV2 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.CallerBound ∧
    ∃ D : Shrink.Lowering.Diagram,
      D.SimulatesV2 ∧ D.FrameTotal ∧ D.Total ∧ Shrink.Lowering.SessionLift D

end Solidity.Goals
