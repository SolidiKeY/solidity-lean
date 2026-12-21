import Solidity.Backend.Payments.CompilerExact
import Solidity.Backend.InternalFlow.RuntimeFrameP1V2Lift

/-!
# Languages of the backend pass certificates

The `Roadmap.Lang`s that the backend's real transformations map between, so
that each has its own `Roadmap.Pass` and `Roadmap.Cert` (plan step
ab10-pass-certs-backend):

* `intrinsic C Γ Δ`: the typed programs the checked entry `Compiler.compile`
  is given (`Source`: base `b`, fragment `F`, program `P`), observed by
  `Prog.run` through the existing version-2 frame observation
  `P1LangV2.sourcePrefix` (success with no data; a bare revert with none; a
  panic with `Panic(0x01)`'s data; `revertWith d` with `d`; exhaustion and
  divergence unfinished).
* `machine C Γ`: emitted core code (`Image Instr`), observed by `Evm.run`
  through `P1Lang.targetPrefix`.
* `machineV2 C Γ`: version-2 code (`Image InstrV2`), observed by `runV2`
  through `P1LangV2.targetPrefix` (journaled calls of other accounts are
  events; data is observed).

An environment is one world `World C Γ M`: the bounds `L frame`, the base
map, the typed state and a machine of type `M`. Every environment is allowed
and the only resource is `Unit`: no language invents a bound or a domain.

The compiler's world premise (`Compilation.Input` of the accepted result) is
not an `Allowed` restriction, because it depends on the program. On the source
it is the forward bound `Source.Admits`, read only when the checked entry
accepts, so the source language mentions the compiler. On the target it is
the per-run premise `Image.admits`, carried by the code image itself.

The language therefore lets a pass choose the premise that excuses its own
backward direction. `compilePass` sets it to the entry's own `Input`, the same
premise as `CompilerEndpoint`, and `liftPass` keeps it. A target premise
outside the pass's control (as `Contracts` intends for `Guard`) is not yet
provided. Interfaces are plain records (`Source`, `Image`, `World`); there is
no typeclass.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm Solidity.Evm.Compiler
open Solidity.Roadmap (Event Outcome Prefix Lang)
open Solidity.Backend.InternalFlow.RuntimeFrame

/-- One world of a run: the bounds, the base map, the typed state and a
machine of type `M`. -/
structure World (C : Contract) (Γ : Ctx) (M : Type) where
  L : Nat
  frame : Nat
  base : Nat → Fin W
  state : State C Γ
  machine : M

/-- A version-2 world read as a core world: its machine's frozen base. -/
def World.toBase {C : Contract} {Γ : Ctx} (e : World C Γ MachineV2) : World C Γ Machine :=
  { e with machine := e.machine.base }

/-- A core world as a version-2 world: empty buffer, journal and callees. -/
def World.ofBase {C : Contract} {Γ : Ctx} (e : World C Γ Machine) : World C Γ MachineV2 :=
  { e with machine := MachineV2.ofBase e.machine }

@[simp] theorem World.toBase_ofBase {C : Contract} {Γ : Ctx} (e : World C Γ Machine) :
    e.ofBase.toBase = e := rfl

/-- The input of the checked entry: base, fragment and typed program. -/
structure Source (C : Contract) (Γ Δ : Ctx) where
  b : Nat
  frag : Frag Γ
  prog : Solidity.Prog C Γ Δ

/-- The worlds the checked entry's accepted result admits: its own
`Compilation.Input`, for whichever result it returns. -/
def Source.Admits {C : Contract} {Γ Δ : Ctx} (p : Source C Γ Δ) (e : World C Γ Machine) :
    Prop :=
  ∀ r, Compiler.compile p.b p.frag p.prog = some r →
    r.Input e.L e.frame e.base e.state e.machine

/-- A code image over instructions `I` with the worlds it is emitted for. -/
structure Image (I : Type) (C : Contract) (Γ : Ctx) where
  code : List I
  admits : World C Γ Machine → Prop

/-- The typed source language of the checked entry. -/
def intrinsic (C : Contract) (Γ Δ : Ctx) : Lang Event Outcome where
  Prog := Source C Γ Δ
  Env := World C Γ Machine
  Res := Unit
  resLE := ⟨fun _ _ => True⟩
  Allowed := fun _ => True
  Admissible := fun _ => True
  sem := fun p e _ => P1LangV2.sourcePrefix (p.prog.run e.state)
  consistent := fun _ _ _ _ _ => Prefix.Le.refl _
  Forward := fun p e _ => p.Admits e

/-- Emitted core code, run by the frozen machine. -/
def machine (C : Contract) (Γ : Ctx) : Lang Event Outcome where
  Prog := Image Instr C Γ
  Env := World C Γ Machine
  Res := Unit
  resLE := ⟨fun _ _ => True⟩
  Allowed := fun _ => True
  Admissible := fun _ => True
  sem := fun p e _ => P1Lang.targetPrefix (Evm.run p.code e.machine)
  consistent := fun _ _ _ _ _ => Prefix.Le.refl _
  Guard := fun p e _ => p.admits e

/-- Version-2 code, run by the version-2 machine with its call journal. -/
noncomputable def machineV2 (C : Contract) (Γ : Ctx) : Lang Event Outcome where
  Prog := Image InstrV2 C Γ
  Env := World C Γ MachineV2
  Res := Unit
  resLE := ⟨fun _ _ => True⟩
  Allowed := fun _ => True
  Admissible := fun _ => True
  sem := fun p e _ =>
    P1LangV2.targetPrefix e.machine.base.self e.machine.calls.length (runV2 p.code e.machine)
  consistent := fun _ _ _ _ _ => Prefix.Le.refl _
  Guard := fun p e _ => p.admits e.toBase

end Solidity.Backend.Passes.Cert
