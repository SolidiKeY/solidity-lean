import Solidity.Backend.Passes.Cert.Chain
import Solidity.Optimizer.StmtFold

/-!
# Typed rewrites as certified passes, one per rewrite

A `Rewrite` is a typed program transformation with its existing equality of
runs (`SameRun`). `typed rs` is the source language of a compiler that still
has the rewrites `rs` to apply: `intrinsic`, except that the forward bound
`Admits` is that of the program the checked entry is finally given. This is
the world premise `CompilerOptimizedEndpoint` uses; `typed []` is `intrinsic`.
So the languages differ only in `Forward`, and a rewrite's language and domain
name the later rewrites and the checked entry; its proof uses only its runs.

`rewritePass r rs : Pass (typed (r :: rs)) (typed rs)` applies one rewrite and
`rewriteCert` certifies it. `rewriteChain rs` lists one certificate per
rewrite, then the backend chain's.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm Solidity.Evm.Compiler
open Solidity.Optimizer (Preserves)
open Solidity.Optimizer.ConstFold (SameRun)
open Solidity.Roadmap (Event Outcome Prefix Lang Pass Cert)
open Solidity.Roadmap.G49Final (CertList)
open Solidity.Backend.InternalFlow.RuntimeFrame

/-- A typed program transformation that keeps the run. -/
structure Rewrite (C : Contract) (Γ Δ : Ctx) where
  run : Optimizer.Lowering.Pass C Γ Δ
  preserves : Preserves SameRun run

variable {C : Contract} {Γ Δ : Ctx}

/-- The rewrite of a compiler input: base and fragment are kept. -/
def Rewrite.source (r : Rewrite C Γ Δ) (p : Source C Γ Δ) : Source C Γ Δ :=
  { p with prog := r.run p.prog }

/-- The compiler input after the rewrites, first to last. -/
def rewritten : List (Rewrite C Γ Δ) → Source C Γ Δ → Source C Γ Δ
  | [], p => p
  | r :: rs, p => rewritten rs (r.source p)

/-- Typed programs with the rewrites `rs` still to apply. -/
def typed (rs : List (Rewrite C Γ Δ)) : Lang Event Outcome :=
  { intrinsic C Γ Δ with Forward := fun p e _ => (rewritten rs p).Admits e }

/-- One rewrite, defined where the checked entry compiles the final program. -/
def rewritePass (r : Rewrite C Γ Δ) (rs : List (Rewrite C Γ Δ)) :
    Pass (typed (r :: rs)) (typed rs) where
  Dom p := (rewritten (r :: rs) p).Compiles
  run p _ := r.source p
  envAbs := id

/-- **The certificate of one rewrite**, from its equality of runs. -/
def rewriteCert (r : Rewrite C Γ Δ) (rs : List (Rewrite C Γ Δ)) : Cert (rewritePass r rs) :=
  have observe (P : Solidity.Prog C Γ Δ) (σ : State C Γ) :
      P1LangV2.sourcePrefix (P.run σ) = P1LangV2.sourcePrefix ((r.run P).run σ) := by
    have same : P.runC = (r.run P).runC := r.preserves P
    simp only [Solidity.Prog.run, Solidity.Prog.runR_eq, same]
  { envSound _ _ := trivial
    envOnto e _ := ⟨e, trivial, rfl⟩
    need _ _ _ _ := ()
    need_ok p _ e _ _ _ admits _ := by
      refine ⟨trivial, admits, trivial, ?_⟩
      change (P1LangV2.sourcePrefix (p.prog.run e.state)).Le
        (P1LangV2.sourcePrefix ((r.run p.prog).run e.state))
      rw [observe]
      exact Prefix.Le.refl _
    back p _ e _ _ _ _ := by
      refine ⟨(), trivial, trivial, ?_⟩
      change (P1LangV2.sourcePrefix ((r.run p.prog).run e.state)).Le
        (P1LangV2.sourcePrefix (p.prog.run e.state))
      rw [← observe]
      exact Prefix.Le.refl _ }

/-- A compiler for programs with the rewrites `rs` still to apply: the composed
pass, its list of certificates, and its domain. -/
structure RewriteChain (rs : List (Rewrite C Γ Δ)) where
  pass : Pass (typed rs) (machineV2 C Γ)
  certs : CertList pass
  dom : ∀ p, (rewritten rs p).Compiles → pass.Dom p

/-- One certified pass per rewrite, then the backend chain. -/
noncomputable def rewriteChain : (rs : List (Rewrite C Γ Δ)) → RewriteChain rs
  | [] => ⟨backendPass, backendCerts, fun _ h => h⟩
  | r :: rs =>
    let rest := rewriteChain rs
    ⟨(rewritePass r rs).comp rest.pass fun p h => rest.dom (r.source p) h,
      .cons (rewriteCert r rs) rest.certs fun p h => rest.dom (r.source p) h, fun _ h => h⟩

/-- The chain emits the checked entry's code for the rewritten program, lifted,
for the worlds the entry admits. -/
theorem rewriteChain_run : ∀ (rs : List (Rewrite C Γ Δ)) (p : Source C Γ Δ)
    (h : (rewriteChain rs).pass.Dom p) (compiles : (rewritten rs p).Compiles),
    (rewriteChain rs).pass.run p h =
      ⟨lift ((rewritten rs p).result compiles).code, (rewritten rs p).Admits⟩
  | [], _, _, _ => rfl
  | r :: rs, p, h, compiles =>
    rewriteChain_run rs (r.source p) ((rewriteChain rs).dom _ h) compiles

theorem rewriteChain_envAbs : ∀ (rs : List (Rewrite C Γ Δ)) (e : World C Γ MachineV2),
    (rewriteChain rs).pass.envAbs e = e.toBase
  | [], _ => rfl
  | _ :: rs, e => rewriteChain_envAbs rs e

end Solidity.Backend.Passes.Cert
