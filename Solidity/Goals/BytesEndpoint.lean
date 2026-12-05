import Solidity.Tools.Goal
import Solidity.Goals.Total
import Solidity.Backend.Failure.Observe
import Solidity.Backend.Passes.Bytes.FullMachine.Producer
import Solidity.Backend.Passes.Bytes.FullMachine.Observation

/-!
# Bytes endpoint: unfrozen statement draft (`bxa-bytes-endpoint-goal`)

The goal `bytesEndpointCorrect` stays `Unstated` until the user approves a
statement. `Statement K` below is the DRAFT under review, not a goal and not
frozen. It is parameterized by a connection record `K : Connections` holding
the four connections M1-M4 that master lacks, with the signatures proposed in
`Solidity.Examples.Backend.BytesEndpointConsumer` (section `Missing`). The
record is a parameter: no instance is assumed, no axiom is added, and nothing
here proves `Statement K` for any `K`.

Domain (not narrowed by `K`): every `ProgOk []` program, every bound
`L ≤ Lmax`, frame and operand height, the compiler's own result `r`, and every
world of the intrinsic endpoint's premise `r.Input`. `K.Entry` only names
which byte state realizes that world; `K.entry_of_input` requires one for
every `Input`.

Claim: from such an entry the independent byte semantics observes `obs` on
the produced bytes if and only if `obs` matches the typed source result:

* success: a finite successful exit whose output M3 accepts for the source
  outcome and whose final state M4 reads back as exactly the source state;
* failure: a finite `REVERT` whose payload is exactly the source tag's bytes
  (`Failure.HaltObserves`: empty, `Panic(1)`, or the custom data);
* rollback: on failure the caller keeps the entry state, which reads back as
  the unchanged source state. The byte model has no transaction commit, so
  this is a statement about the entry state, not about the reached one;
* divergence: source `diverge` matches only actual byte divergence
  (`Diverges`), never an exhausted finite step budget;
* source `exhausted`, a byte fault and a refused byte run match nothing.

Both directions are the two halves of the `↔`. Since every byte run has
exactly one observation (`observesBytes_exactly_one`), the claim also says
that the source result is never `exhausted` on this domain.
-/

namespace Solidity.Goals

open Solidity.Goal

namespace BytesEndpoint

open Solidity.Backend
open Solidity.Backend.Passes.Bytes.FullMachine
open Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- The connections M1-M4 as named parameters, with the crosswalk's proposed
signatures. Owners: M1/M2 `bxa-fm-producer-entry-linkage`, M3/M4
`bxa-fm-exit-observation`. Unfrozen. -/
structure Connections where
  /-- M1: the concrete static producer. -/
  produce : Producer
  /-- M1: the selection of the compiler result's code at an operand height. -/
  select : ∀ {C : Contract} {Γ Δ : Ctx} {b : Nat} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ}, Evm.Compiler.Compilation b F P → Nat → Program
  produce_code : ∀ {C : Contract} {Γ Δ : Ctx} (b L frame height : Nat)
    (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ) (r : Evm.Compiler.Compilation b F P),
    (produce b L frame height F P r).code = select r height
  produce_assembly : ∀ {C : Contract} {Γ Δ : Ctx} (b L frame height : Nat)
    (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ) (r : Evm.Compiler.Compilation b F P),
    assemble 0 LabelExec.emptyLink
        ((select r height).map (Item.instr (L := Nat) (Lib := Empty))) =
      some (produce b L frame height F P r)
  /-- M2: the byte state `s` realizes the intrinsic world `(base, σ, m)`. -/
  Entry : ∀ {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ} {P : Solidity.Prog C Γ Δ}
    {b : Nat}, Evm.Compiler.Compilation b F P → (L frame height : Nat) →
    (Nat → Fin Evm.W) → Solidity.State C Γ → Evm.Machine → V2.State → Prop
  entry_of_input : ∀ {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b : Nat} (r : Evm.Compiler.Compilation b F P)
    (L frame height : Nat) (base : Nat → Fin Evm.W) (σ : Solidity.State C Γ)
    (m : Evm.Machine), r.Input L frame base σ m →
    ∃ s, Entry r L frame height base σ m s
  entry_control : ∀ {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b : Nat} (r : Evm.Compiler.Compilation b F P)
    (L frame height : Nat) (base : Nat → Fin Evm.W) (σ : Solidity.State C Γ)
    (m : Evm.Machine) (s : V2.State), Entry r L frame height base σ m s →
    s.pc = 0 ∧ s.data.stack.length = height
  /-- M3: a typed source result agrees with a full byte observation. -/
  ExitAgrees : ∀ {C : Contract} {Γ Δ : Ctx} (σ : Solidity.State C Γ)
    (_L _frame _height : Nat), TRes (Solidity.Out C σ.H Δ) → ByteObservation → Prop
  exitAgrees_diverge : ∀ {C : Contract} {Γ Δ : Ctx} (σ : Solidity.State C Γ)
    (L frame height : Nat) (obs : ByteObservation),
    ExitAgrees (Δ := Δ) σ L frame height (.error .diverge) obs ↔ obs = .diverges
  exitAgrees_not_refused : ∀ {C : Contract} {Γ Δ : Ctx} (σ : Solidity.State C Γ)
    (L frame height : Nat) (o : TRes (Solidity.Out C σ.H Δ)),
    ¬ ExitAgrees σ L frame height o .refused
  /-- M4: read a source state back from a byte state. -/
  recover : ∀ {C : Contract} {Γ Δ : Ctx}, Solidity.State C Γ → V2.State →
    Option (Solidity.State C Δ)
  recover_entry : ∀ {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b : Nat} (r : Evm.Compiler.Compilation b F P)
    (L frame height : Nat) (base : Nat → Fin Evm.W) (σ : Solidity.State C Γ)
    (m : Evm.Machine) (s : V2.State), Entry r L frame height base σ m s →
    recover (Δ := Γ) σ s = some σ

/-- The part of the match that no connection can choose: exact failure tags
and payloads, readback of the final state, rollback to the entry state, and
divergence only for divergence. Every other pair is rejected. -/
def Exact (K : Connections) {C : Contract} {Γ Δ : Ctx} (σ : Solidity.State C Γ)
    (entry : V2.State) : TRes (Solidity.Out C σ.H Δ) → ByteObservation → Prop
  | .ok out, .finite final (.completed (.success _)) =>
      K.recover σ final = some out.st
  | .error halt, .finite _ (.completed (.revert payload)) =>
      Failure.HaltObserves halt (.revert payload) ∧ K.recover (Δ := Γ) σ entry = some σ
  | .error .diverge, .diverges => True
  | _, _ => False

/-- A source result matches a byte observation: M3 accepts the pair (this
fixes the success output) and the pair is `Exact`. -/
def Matches (K : Connections) {C : Contract} {Γ Δ : Ctx} (σ : Solidity.State C Γ)
    (entry : V2.State) (L frame height : Nat) (o : TRes (Solidity.Out C σ.H Δ))
    (obs : ByteObservation) : Prop :=
  K.ExitAgrees σ L frame height o obs ∧ Exact K σ entry o obs

/-- DRAFT statement of the bytes endpoint over the connections `K`; see the
module docstring. Not a goal until reviewed. -/
def Statement (K : Connections) : Prop :=
  ∀ (C : Contract) (Γ Δ : Ctx) (P : Solidity.Prog C Γ Δ),
    AbiWorld.PublicCompilerTotal.ProgOk [] P →
    ∀ (b L frame height : Nat), L ≤ Evm.Lmax →
    ∀ r : Evm.Compiler.Compilation b (Evm.Frag.init Γ) P,
      Evm.Compiler.compile b (Evm.Frag.init Γ) P = some r →
    ∀ (base : Nat → Fin Evm.W) (σ : Solidity.State C Γ) (m : Evm.Machine) (s : V2.State),
      r.Input L frame base σ m → K.Entry r L frame height base σ m s →
    ∀ obs : ByteObservation,
      ObservesBytes (producedBytes K.produce b L frame height (Evm.Frag.init Γ) P r) s obs ↔
        Matches K σ s L frame height (P.run σ) obs

end BytesEndpoint

/-- The bytes endpoint. `Unstated` until the user approves the draft
`BytesEndpoint.Statement`; depends on the accepted domain of `compilerTotal`. -/
@[goal Solidity.Backend.bytes_endpoint_correct "bxa-bytes-endpoint-goal" ← compilerTotal]
def bytesEndpointCorrect : Prop := Unstated

end Solidity.Goals
