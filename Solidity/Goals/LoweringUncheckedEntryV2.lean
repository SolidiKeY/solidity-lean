import Solidity.Goals.LoweringDiagramV3
import Solidity.Syntax.Elab.UncheckedEntryV2

/-!
# Unchecked caller entry: draft producer and consumer contract

**Draft, under signature review (UE12). Nothing here is a registered goal,
bound to a proof, pinned or frozen**, and no existing goal is changed.

The frozen `Shrink.Lowering.Production`/`ProductionV2` receipts run the v1
`elabStmtsP`, at any scope. At a scope with `unchecked := true` and an ordinary
`+ - * **` node that producer emits checked arithmetic
(`Examples/Lowering/Sim/UncheckedEntryV2.lean`). The compiler itself never
runs that combination (`unchecked { … }` respells its body first,
`uncheckStmts`): the gap is in what the frozen contracts quantify over, and
the frozen frame relation admits checked Source frames only. This module
states the additive migration beside them:

* `ElaborationReceipt`: the elaboration run through
  `Solidity.UncheckedEntryV2.elabStmtsP`; placement is `SProg.chain`'s.
* `Production`, `ProductionV2`: the frozen relations of those names with that
  receipt (v1 threading; and v3's caller placement, `ThreadedV2`).
* `FrameRel`: the v2 frame relation, the Source frame's mode being the mode
  the emitted program was elaborated in.
* `Diagram.Simulates`, `Diagram.FrameTotal` over `Production`, and
  `Diagram.Total` over `ProductionV2`: as `SimulatesV2`, `FrameTotal` and
  `TotalV2` are over the frozen ones.
* `loweringBySimulation`: the conjunction, shaped as `loweringBySimulationV3`.

`Diagram.SimulatesOver` and `Diagram.FrameTotalOver` spell the frozen bodies
once, over a production relation and a frame mode; at the frozen
`Shrink.Lowering.Production` and the checked mode they are `SimulatesV2` and
`FrameTotal` definitionally (checked in the examples file).

## Open for the review

* Whether the frame mode is read from `output.elabScope.unchecked` (here), or
  carried by a typed source-origin/width carrier.
* Callee and recursive sites reset the scope to checked (`calleeScope`), so
  this contract differs from v3 at standalone loop sites only.
* `SessionLift` is v1's and still binds bodies through the frozen
  `Production`: at unchecked sites the simulation conjunct does not feed it yet.
* Where the entry refuses an input v1 admits, `Production` is false and every
  obligation here holds vacuously; no admission obligation is stated yet.
* The entry respells binary nodes only. A body with a compound update
  (`x += e`, `x++`) still emits checked arithmetic, so at an unchecked frame
  `Diagram.Simulates` can hold only if `Assoc` excludes such bodies.
* An explicit `checked { … }` under the unchecked caller stays checked.
-/

namespace Solidity.Goals.Shrink.Lowering

open Solidity.Lowering.V07 (ContextMap IntValueRel integerPrim)
open Solidity.Correctness.Lowering.Checker (Output)

/-- `FrameRel` at a frame mode: `FrameRelAt true` is `FrameRel`. -/
def FrameRelAt (checked : Bool) {E : Source.Env} {C : Contract} {Γ : Ctx} (G : Source.Glob E)
    (F : Source.Fr) (σ : State C Γ) : Prop :=
  (F.this.val : Int) = σ.tx.selfAddress.1 ∧ (F.sender.val : Int) = σ.tx.msgSender.1 ∧
  σ.tx.msgValue.1 = (F.value.val : Int) ∧ σ.tx.timestamp.1 = (G.timestamp.val : Int) ∧
  F.static = false ∧ F.checked = checked

/-- `Diagram.SimulatesV2`, over a production relation `P` and the frame mode
`mode u` of each emitted program. -/
def Diagram.SimulatesOver (D : Diagram) (P : Body → Emitted → Prop) (mode : Emitted → Bool) :
    Prop :=
  (∀ {Dl : Source.Layout} {C : Contract} {H : HTy} (v : Source.Val Dl .bool) (b : Bool),
    D.valRel (C := C) (H := H) .bool (.val .bool) v b → v = .bool b) ∧
  (∀ {Dl : Source.Layout} {C : Contract} {H : HTy} (t : Source.IntTy) (v : Source.Val Dl (.int t))
    (x : (integerPrim t).Denote), D.valRel (C := C) (H := H) (.int t) (.val (integerPrim t)) v x →
      IntValueRel t v x) ∧
  (∀ n n', n ≤ n' → D.fuel n ≤ D.fuel n') ∧
  ∀ (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ),
    P b u → Accepted u → D.Assoc b u m →
    LowerFresh b u ∧
    (∀ src : Source.EMState b.E b.ctx, ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env ∧ D.globRel src.2 tgt) ∧
    ∃ emb : Thin u.Γ u.output.program.1,
    ∀ (G : Source.Glob b.E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph b.E))
      (src : Source.EMState b.E b.ctx) (tgt : State u.C u.Γ),
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env → D.globRel src.2 tgt →
      FrameRelAt (mode u) G F tgt →
      (∀ n, (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        D.Final m emb (sourceRun b G F n nps ph src) (u.output.program.2.runF (D.fuel n) tgt)) ∧
      (∀ n n', n ≤ n' → (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        sourceRun b G F n' nps ph src = sourceRun b G F n nps ph src) ∧
      (∀ n, u.output.program.2.runF n tgt ≠ .error .diverge →
        ∃ j, D.Final m emb (sourceRun b G F j nps ph src) (u.output.program.2.runF n tgt))

/-- `Diagram.FrameTotal`, over `P` and `mode`: initial matching is total at
every non-static frame of the emitted program's mode. -/
def Diagram.FrameTotalOver (D : Diagram) (P : Body → Emitted → Prop) (mode : Emitted → Bool) :
    Prop :=
  ∀ (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ),
    P b u → Accepted u → D.Assoc b u m →
    ∀ (G : Source.Glob b.E) (F : Source.Fr), F.static = false → F.checked = mode u →
    ∀ src : Source.EMState b.E b.ctx, ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env ∧ D.globRel src.2 tgt ∧
        FrameRelAt (mode u) G F tgt

namespace UncheckedEntryV2

/-- `Checker.ElaborationReceipt` with the elaboration run through the v2
entry; the placement by `SProg.chain` is unchanged. -/
def ElaborationReceipt [FreshNames] {C : Contract} {Γ : Ctx} (output : Output C Γ) : Prop :=
  (((Solidity.UncheckedEntryV2.elabStmtsP C output.raw).run output.elabScope).run
    output.beforeElab.locals).run output.beforeElab.memo =
      .ok ((output.elaborated, output.afterElab.locals), output.afterElab.memo) ∧
  SProg.chain output.names Γ output.elaborated = .ok output.program

/-- **Production through the v2 entry**: the frozen `Production` with the v2
elaboration receipt. -/
def Production [FreshNames] (b : Body) (u : Emitted) : Prop :=
  Lowered b u ∧ ElaborationReceipt u.output ∧ Threaded b u

/-- With caller placement fixed: the frozen `ProductionV2` with that receipt. -/
def ProductionV2 [FreshNames] (b : Body) (u : Emitted) : Prop :=
  Lowered b u ∧ ElaborationReceipt u.output ∧ ThreadedV2 b u

/-- The Source frame mode of an emitted program: checked unless its
elaboration scope is the unchecked caller's. -/
def frameChecked (u : Emitted) : Bool := !u.output.elabScope.unchecked

/-- **Frame matching**: the model's transaction, not static, in the mode the
program was elaborated in. -/
def FrameRel (u : Emitted) {E : Source.Env} (G : Source.Glob E) (F : Source.Fr)
    (σ : State u.C u.Γ) : Prop :=
  FrameRelAt (frameChecked u) G F σ

/-- **Simulation**: `SimulatesV2`'s obligations at v2-entry productions, the
run clauses at frames of the program's own mode. -/
def Diagram.Simulates [FreshNames] (D : Diagram) : Prop :=
  D.SimulatesOver Production frameChecked

/-- **Total frame matching** at every non-static frame of the program's mode. -/
def Diagram.FrameTotal [FreshNames] (D : Diagram) : Prop :=
  D.FrameTotalOver Production frameChecked

/-- **Coverage** of every accepted caller-placed v2-entry production. An input
the entry refuses has no production and is not covered. -/
def Diagram.Total [FreshNames] (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted), ProductionV2 b u → Accepted u →
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, D.Assoc b' u m

/-- **Final composition** (draft; not a `@[goal]`): `loweringBySimulationV3`
with production, simulation, frame matching and coverage through the v2 entry.
`SessionLift` is the frozen one and is not yet connected to this production. -/
def loweringBySimulation : Prop :=
  letI : FreshNames := productionNames
  CallerBound ∧
    ∃ D : Lowering.Diagram, Diagram.Simulates D ∧ Diagram.FrameTotal D ∧ Diagram.Total D ∧
      SessionLift D

end UncheckedEntryV2

end Solidity.Goals.Shrink.Lowering
