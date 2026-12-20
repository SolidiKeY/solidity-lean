import Solidity.Backend.Passes.Cert.Chain

/-!
# Adapter from the backend chain to `Roadmap.Compilation`

`Roadmap.Compilation I Asm` needs `pass : Pass I.lang Asm` with
`I : IntrinsicSpec`, a total `dom` on `I.ofWorld` and `cert : Cert pass`.
`intrinsic C Γ Δ` cannot be any `IntrinsicSpec.lang`: that language is
session-level (`session`/`ofSession` biject `Env` with `SessionEnv`, and
`Forward`/`Guard` are pinned to `NoFail`, the hash bound and `HashPremise`).

The adapter takes the missing session-to-frame step as an explicit record,
`FrameStep I C Γ Δ`: a certified pass from `I.lang` to `intrinsic C Γ Δ`,
defined on every `I.ofWorld w`, whose outputs the checked entry compiles.
From it, `FrameStep.compilation` is a `Roadmap.Compilation I (machineV2 C Γ)`
whose `pass` is `Pass.comp step backendPass` and whose `cert` is
`Cert.comp step.cert backendCert`. No `FrameStep` is constructed here. Its
`cert.need_ok` must establish the compiler's `Compilation.Input` (the
target's `Forward`, `Source.Admits`) at every allowed session environment,
so it is the real remaining obligation, not a weakening.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm
open Solidity.Roadmap (Event Outcome Lang Pass Cert IntrinsicSpec)

/-- The session-to-frame step the chain still needs: a certified pass into
the checked entry's language, total on `I`'s worlds, onto compiled programs. -/
structure FrameStep (I : IntrinsicSpec) (C : Contract) (Γ Δ : Ctx) where
  pass : Pass I.lang (intrinsic C Γ Δ)
  cert : Cert pass
  dom : ∀ w, pass.Dom (I.ofWorld w)
  closed : ∀ p h, (pass.run p h).Compiles

variable {I : IntrinsicSpec} {C : Contract} {Γ Δ : Ctx}

/-- The step, then the backend chain. -/
def FrameStep.chain (s : FrameStep I C Γ Δ) : Pass I.lang (machineV2 C Γ) :=
  Pass.comp s.pass backendPass s.closed

/-- **The adapter**: a `Roadmap.Compilation` whose certificate is
`Cert.comp` of the step's and `backendCert`. -/
noncomputable def FrameStep.compilation (s : FrameStep I C Γ Δ) :
    Solidity.Roadmap.Compilation I (machineV2 C Γ) where
  compile w := (FrameStep.chain s).run (I.ofWorld w) (s.dom w)
  pass := FrameStep.chain s
  dom := s.dom
  agrees _ := rfl
  cert := Cert.comp s.cert backendCert s.closed

/-- The compiled world is the checked entry's code for the step's program,
lifted, for the worlds the entry admits. -/
theorem FrameStep.compile_eq (s : FrameStep I C Γ Δ) (w : I.World) :
    (FrameStep.compilation s).compile w =
      ⟨lift ((s.pass.run (I.ofWorld w) (s.dom w)).result (s.closed _ _)).code,
        (s.pass.run (I.ofWorld w) (s.dom w)).Admits⟩ :=
  rfl

end Solidity.Backend.Passes.Cert
