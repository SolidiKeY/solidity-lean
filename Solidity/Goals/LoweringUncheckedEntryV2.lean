import Solidity.Goals.LoweringDiagramV3
import Solidity.Syntax.Elab.UncheckedEntryV2

/-!
# Unchecked caller entry: draft producer and consumer contract

**Draft, under signature review (UE12). Nothing here is a registered goal,
bound to a proof, pinned or frozen**, and no existing goal is changed.

The frozen `Shrink.Lowering.Production`/`ProductionV2` receipts run the v1
`elabStmtsP` at any scope; at an `unchecked := true` scope that producer emits
checked arithmetic for an ordinary `+ - * **` node
(Examples/Lowering/Sim/UncheckedEntryV2.lean (deleted; no longer checked)). The compiler never runs that
combination (`unchecked { … }` respells its body first, `uncheckStmts`): the gap
is in what the frozen contracts quantify over, and the frozen frame relation
admits checked Source frames only. The additive migration beside them:

* `ElaborationReceipt`: elaboration through `Solidity.UncheckedEntryV2.elabStmtsP`,
  placement `SProg.chain`'s; `Production`, `ProductionV2`: the frozen relations
  with it (v1 threading; v3's caller placement, `ThreadedV2`).
* `FrameRel`: the v2 frame relation, in the emitted program's elaboration mode.
* `Diagram.Simulates`, `Diagram.FrameTotal` over `Production`, `Diagram.Total`
  over `ProductionV2`: as `SimulatesV2`, `FrameTotal`, `TotalV2` over the frozen ones.
* `loweringBySimulation`: the conjunction, shaped as `loweringBySimulationV3`.

`Diagram.SimulatesOver`/`FrameTotalOver` spell the frozen bodies once, over a
production relation and a frame mode; at the frozen `Shrink.Lowering.Production`
and the checked mode they are `SimulatesV2` and `FrameTotal` definitionally
(checked in the examples file).

## Open for the review

* Frame mode from `output.elabScope.unchecked` (here) or from a typed
  source-origin/width carrier?
* Callee and recursive sites reset to checked (`calleeScope`), so this
  contract differs from v3 at standalone loop sites only.
* `SessionLift` is v1's, binding bodies through the frozen `Production`: at
  unchecked sites the simulation conjunct does not feed it yet.
* Where the entry refuses an input v1 admits, `Production` is false and every
  obligation holds vacuously; no admission obligation is stated yet.
* The entry respells binary nodes only: a compound update (`x += e`, `x++`)
  still emits checked arithmetic, so at an unchecked frame `Diagram.Simulates`
  holds only if `Assoc` excludes such bodies.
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

/-- `Diagram.SimulatesV2` over a production relation `P` and each program's frame mode `mode u`. -/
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

/-- `Checker.ElaborationReceipt` elaborating through the v2 entry; `SProg.chain` placement kept. -/
def ElaborationReceipt [FreshNames] {C : Contract} {Γ : Ctx} (output : Output C Γ) : Prop :=
  (((Solidity.UncheckedEntryV2.elabStmtsP C output.raw).run output.elabScope).run
    output.beforeElab.locals).run output.beforeElab.memo =
      .ok ((output.elaborated, output.afterElab.locals), output.afterElab.memo) ∧
  SProg.chain output.names Γ output.elaborated = .ok output.program

/-- **Production through the v2 entry**: the frozen `Production` with the v2 receipt. -/
def Production [FreshNames] (b : Body) (u : Emitted) : Prop :=
  Lowered b u ∧ ElaborationReceipt u.output ∧ Threaded b u

/-- With caller placement fixed: the frozen `ProductionV2` with that receipt. -/
def ProductionV2 [FreshNames] (b : Body) (u : Emitted) : Prop :=
  Lowered b u ∧ ElaborationReceipt u.output ∧ ThreadedV2 b u

/-- Source frame mode: checked unless the elaboration scope is the unchecked caller's. -/
def frameChecked (u : Emitted) : Bool := !u.output.elabScope.unchecked

/-- **Frame matching**: the model's transaction, not static, in the program's elaboration mode. -/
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

/-- **Final composition** (draft; not a `@[goal]`): `loweringBySimulationV3` through the v2
entry, with the frozen `SessionLift`, not yet connected to this production. -/
def loweringBySimulation : Prop :=
  letI : FreshNames := productionNames
  CallerBound ∧
    ∃ D : Lowering.Diagram, Diagram.Simulates D ∧ Diagram.FrameTotal D ∧ Diagram.Total D ∧
      SessionLift D

end UncheckedEntryV2

end Solidity.Goals.Shrink.Lowering
