import Solidity.Goals.Total
import Solidity.Evm.Compiler
import Solidity.Backend.Passes.Bytes.FullMachine.Producer
import Solidity.Backend.Passes.Bytes.FullMachine.Observation
import Solidity.Backend.Passes.Bytes.FullMachine.ObservationTotal
import Solidity.Backend.Passes.Bytes.FullMachine.Artifact
import Solidity.Backend.Passes.Bytes.FullMachine.SourceIntrinsic
import Solidity.Backend.Passes.Bytes.FullMachine.LocalInputStoreRead
import Solidity.Backend.Passes.Bytes.FullMachine.NumericSequence
import Solidity.Backend.Passes.Bytes.FullMachine.FirstLocal

/-!
# Bytes endpoint: consumer crosswalk of the producer packet

The endpoint consumer's declaration-by-declaration response, as checked Lean
(plan step `bxa-endpoint-consumer-crosswalk`, part of
`bxa-bytes-endpoint-goal-rest`, H4993/H5004). Every declaration that the
bytes-endpoint statement needs from master is pinned below by a `#check` of
its current type or by an `example` that instantiates it at the consumer's
use. Connections master lacks are written only as proposed signatures in the
docstrings of section `Missing`; nothing here defines, freezes or binds an
interface, and the endpoint statement itself is not stated.

The preserved producer packet (SHA256
`23c893f1ee6cfcc0a2031ac0b00c5fbc67b249990f5cd878eb1efd195632dc7b`) is not in
the repository or its history; this crosswalk is against current master.
-/
namespace Solidity.Examples.Backend.BytesEndpointConsumer

open Solidity.Backend
open Solidity.Backend.Passes.Bytes.FullMachine
open Solidity.Backend.Passes.Bytes.FullMachine.V2

/-! ## Domain: the accepted fragment and the compiler result

The endpoint quantifies over the `compilerTotal` domain and consumes the
compiler result `r` and its `Compilation.Input` contract. -/

#check @Solidity.Goals.compilerTotal
#check @Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk
#check @Solidity.Evm.Compiler.compile
#check @Solidity.Evm.Compiler.Compilation
#check @Solidity.Evm.Compiler.Compilation.code
#check @Solidity.Evm.Compiler.Compilation.Input
#check @Solidity.Evm.Compiler.Compilation.requiredFrame
#check @Solidity.Backend.Passes.WholeProgram.staticRefused
#check @Solidity.Evm.Frag.init
#check @Solidity.Evm.Lmax

/-! ## Producer side (H3034/H3035): the static artifact and its bytes -/

#check @Producer
#check @producedBytes
#check @producedBytes_eq
#check @literalArtifact
#check @literalArtifact_assembly
#check @literalArtifact_code
#check @literalArtifact_linkRefs
#check @literalArtifact_observes_iff

/-! ## Observation side: independent byte semantics -/

#check @V2.State
#check @V2.State.withControl
#check @Exit
#check @checkedAdvance
#check @Diverges
#check @ByteObservation
#check @ObservesBytes
#check @observesBytes_unique
#check @checkedAdvance_refusal_stable
#check @accepted_observes_iff
#check @observesBytes_exists
#check @observesBytes_exactly_one

/-! ## Source side (H2944): lossless source/intrinsic pairing -/

#check @Solidity.Prog.run
#check @SourceIntrinsic
#check @observe
#check @observe_eq_iff
#check @observed_fault_iff_diverges

/-! ## Entry components derived from `Compilation.Input` -/

#check @NumericMemory.input_images
#check @EntryRelocation.memory
#check @EnvironmentIsolation.entry
#check @LocalInputStoreRead.recover
#check @NumericSequence.memory
#check @NumericSequence.placed
#check @NumericSequence.observes_iff
#check @FirstLocal.code
#check @FirstLocal.intrinsic
#check @FirstLocal.placed
#check @FirstLocal.observes_iff
#check @FirstLocal.source_and_bytes

/-! ## Instantiations at the consumer's use -/

/-- Under the totality goal, every accepted program has a compiler result that
is not statically refused, and the bytes any producer emits for it have exactly
one independent observation from every initial byte state. This composes only
existing declarations; it says nothing about agreement with the source. -/
example (total : Solidity.Goals.compilerTotal) (emit : Producer)
    {C : Contract} {Γ Δ : Ctx} (P : Solidity.Prog C Γ Δ)
    (ok : Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk [] P)
    (b L frame height : Nat) (bound : L ≤ Solidity.Evm.Lmax) (initial : V2.State) :
    ∃ r : Evm.Compiler.Compilation b (Evm.Frag.init Γ) P,
      Evm.Compiler.compile b (Evm.Frag.init Γ) P = some r ∧
      Solidity.Backend.Passes.WholeProgram.staticRefused r L frame = false ∧
      ∃ observation, ObservesBytes
          (producedBytes emit b L frame height (Evm.Frag.init Γ) P r) initial observation ∧
        ∀ other, ObservesBytes
          (producedBytes emit b L frame height (Evm.Frag.init Γ) P r) initial other →
          other = observation := by
  obtain ⟨r, compiled, unrefused⟩ := total C Γ Δ P ok b L frame bound
  exact ⟨r, compiled, unrefused, observesBytes_exactly_one _ initial⟩

/-- The `Producer` type alone does not tie bytes to the compiler result: an
artifact that ignores `r` inhabits it. Hence the concrete producer and its
code equation are missing connections (M1 below). -/
example : Producer := fun _ _ _ _ _ _ _ => literalArtifact []

/-- The consumer reads the source and intrinsic results of the compiler's own
code, under the original `Input` premise, losslessly. -/
example {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ} {P : Solidity.Prog C Γ Δ}
    {b L frame : Nat} (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {σ : Solidity.State C Γ} {m : Evm.Machine} (input : r.Input L frame base σ m) :
    (observe P σ r.code m).source = P.run σ ∧
      (observe P σ r.code m).intrinsic = Evm.run r.code m ∧
      ((observe P σ r.code m).intrinsic = .fault ↔
        (observe P σ r.code m).source = .error .diverge) :=
  ⟨rfl, rfl, observed_fault_iff_diverges r input⟩

/-- `Input` already yields the numeric local images that every entry component
starts from; the consumer supplies no byte image of its own. -/
example {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ} {P : Solidity.Prog C Γ Δ}
    {b L frame : Nat} (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {σ : Solidity.State C Γ} {m : Evm.Machine} (input : r.Input L frame base σ m)
    {p : PrimTy} (i : Idx Γ (.val p)) :
    ∃ words : Nat → Fin Evm.W,
      Environment.readMemory (EntryRelocation.memory σ (NumericMemory.bytes words))
        (160 + 32 * Evm.lvl 0 i) 32 =
          Semantics.wordBytes (Scalar.encodeValue p (σ.env.get i)).toNat := by
  obtain ⟨words, images⟩ := NumericMemory.input_images r input
  exact ⟨words, (images i).2⟩

/-- A byte observation of a placed component transfers across its actual
checked prefix: the shape the endpoint uses to chain component runs. -/
example (before after : List UInt8) (s : V2.State) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (encode FirstLocal.code ++ after))
        (s.withControl ⟨before.length, tail⟩) observation ↔
      ObservesBytes (before ++ (encode FirstLocal.code ++ after))
        (WordWrite.result s (before.length + 67) 160 0 tail) observation :=
  FirstLocal.observes_iff before after s tail capacity observation

/-! ## Missing

Connections the endpoint consumer needs and master lacks. Each is a proposed
signature for the live producer counterpart (`bxa-full-machine-model-rest`,
parts `bxa-fm-producer-entry-linkage` and `bxa-fm-exit-observation`); none is
defined here. Names are placeholders.

Owners (Q-FM1, H635): M1 and M2 go to `bxa-fm-producer-entry-linkage`
(planned module `FullMachine.ProducerEntry`), M3 and M4 to `bxa-fm-exit-observation`
(planned module
`FullMachine.ExitObservation`), and the parent composes them. These
signatures are a starting proposal only: no decision approves or fixes them
(H117/H314). Each producer lane publishes an unfrozen draft and asks for
review before freezing. -/
/-! **M1 (producer-entry-linkage): a concrete producer.** Master has only the
type `Producer`. Proposed:

```
def produce : Producer
theorem produce_code {C Γ Δ} (b L frame height : Nat) (F : Evm.Frag Γ)
    (P : Solidity.Prog C Γ Δ) (r : Evm.Compiler.Compilation b F P) :
    (produce b L frame height F P r).code = select r height
```

where `select` is the existing selection of `r.code`
(`Selection.compileScalar` for the scalar stage, extended to memory/objects),
and `produce_assembly` is the matching `assemble … = some …` equation as for
`literalArtifact_assembly`. -/

/-! **M2 (producer-entry-linkage): byte entry from `Compilation.Input`.**
Master derives entry images per component (`NumericMemory.input_images`,
`EntryRelocation.memory`, `EnvironmentIsolation.entry`) but has no whole-state
entry relation. Proposed:

```
def Entry {C Γ Δ} {F : Evm.Frag Γ} {P : Solidity.Prog C Γ Δ} {b : Nat}
    (r : Evm.Compiler.Compilation b F P) (L frame height : Nat)
    (base : Nat → Fin Evm.W) (σ : Solidity.State C Γ) (m : Evm.Machine)
    (s : V2.State) : Prop
theorem entry_of_input … (input : r.Input L frame base σ m) :
    ∃ s, Entry r L frame height base σ m s
theorem entry_control … (entry : Entry r L frame height base σ m s) :
    s.pc = 0 ∧ s.data.stack.length = height
```

so that `height` and `frame` passed to the producer are the ones the entry
state realizes. `Input` bounds `frame` by `b +` the frame need for the memory
variants but not for `.core`; the entry must state which `frame` it uses. -/

/-! **M3 (exit-observation): source result to byte observation.** Master has
`ByteObservation` and the lossless `SourceIntrinsic`, but no relation between
a source result and a byte observation. Proposed:

```
def ExitAgrees {C Γ Δ} (σ : Solidity.State C Γ) (L frame height : Nat)
    (o : TRes (Solidity.Out C σ.H Δ)) : ByteObservation → Prop
theorem exitAgrees_diverge … : ExitAgrees σ L frame height (.error .diverge) obs ↔
    obs = .diverges
theorem exitAgrees_not_refused … : ¬ ExitAgrees σ L frame height o .refused
```

with `.finite final exit` matched against the full source outcome (state,
halt tag, revert payload) without reconstructing them from intrinsic faults
(H2944). -/

/-! **M4 (exit-observation): exit state readback.** M3's finite case needs the
inverse of M2's images on the final byte state, generalizing
`LocalFrame.recoverLocal` from one local to the whole frame and storage:

```
def recover {C Γ Δ} (σ : Solidity.State C Γ) (final : V2.State) :
    Option (Solidity.State C Δ)
theorem recover_entry … (entry : Entry r L frame height base σ m s) :
    recover σ s = some σ  -- at Δ = Γ
```
-/

end Solidity.Examples.Backend.BytesEndpointConsumer
