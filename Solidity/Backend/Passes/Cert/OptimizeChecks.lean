import Solidity.Backend.Passes.Cert.Optimize
import Solidity.Backend.Passes.Cert.SessionGap
import Solidity.Roadmap.G49Final.CertPipeline

/-! Checks of the optimizer chain, the session gap and the public pipeline at
the backend's own certificates. -/
namespace Solidity.Backend.Passes.Cert.OptimizeChecks

open Solidity.Evm InternalFlow.RuntimeFrame

/-- The optimizing entry's certificates apply to every program the checked entry
accepts, if it and its optimized form have no `assert`. -/
theorem optimized_applies {C : Contract} {Γ Δ : Ctx} (n b : Nat) (F : Frag Γ)
    (P : Solidity.Prog C Γ Δ) (h : Source.Compiles ⟨b, F, P⟩) (free : (P.optimize n).asserts = false) :
    ∃ r, compileOptimized n b F P = some r ∧
      ∀ e : World C Γ MachineV2, r.result.Input e.L e.frame e.base e.state e.machine.base →
        (P1LangV2.targetPrefix e.machine.base.self e.machine.calls.length
          (runV2 (lift r.result.code) e.machine)).Le (P1LangV2.sourcePrefix (P.run e.state)) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h.1
  have accepted : ∃ r, compileOptimized n b F P = some r ∧ r.program.asserts = false := by
    unfold compileOptimized
    split
    · exact ⟨_, rfl, free⟩
    · exact ⟨_, congrArg (Option.map _) hq, h.2⟩
  exact accepted.imp fun _ ⟨hr, clean⟩ => ⟨hr, compileOptimized_refines n b F P hr clean⟩

open Solidity.Optimizer Solidity.Optimizer.ConstFold in
/-- The empty program meets those premises after one round. -/
example {C : Contract} {Γ : Ctx} (b : Nat) (F : Frag Γ) :=
  optimized_applies (C := C) 1 b F .nil (nil_compiles b F) (by
    rw [show (.nil : Solidity.Prog C Γ Γ).optimize 1 = .nil by
      simp only [Prog.optimize, List.replicate, Pass.pipeline, Pass.comp, round, stages, Prog.inl,
        Prog.cprop, Prog.simplify, Prog.cfold, Prog.vopt, Prog.dce, Prog.dse, Prog.cse, Prog.rle,
        Prog.dstore, Prog.licm, Prog.uve]]; rfl)

/-- The concrete sessions have no frame step. -/
example {F : Solidity.Roadmap.Fixed} {C Γ Δ} :
    FrameStep (Solidity.Semantics.IntrinsicSession.spec F) C Γ Δ → False := spec_no_frameStep F

/-- The adapter's `Compilation` is the one its listed certificates build. -/
example {I C Γ Δ} (s : FrameStep I C Γ Δ) : s.compilation =
    Solidity.Roadmap.G49Final.CertList.compilation (π := s.chain) (.cons s.cert backendCerts s.closed) s.dom := rfl

open Solidity.Roadmap.G49Final in
/-- `certPipeline_fold` at the backend's own list, behind a frame step. -/
example {I S C Γ Δ V} (s : FrameStep I C Γ Δ) (lowering : Solidity.Roadmap.Lowering S I)
    (execution : Solidity.Roadmap.Execution (machineV2 C Γ) V) (source art artifact) (e r) :=
  certPipeline_fold lowering (.cons s.cert backendCerts s.closed) s.dom execution source art
    artifact e r

end Solidity.Backend.Passes.Cert.OptimizeChecks
