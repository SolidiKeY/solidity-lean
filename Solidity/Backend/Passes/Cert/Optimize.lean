import Solidity.Backend.Passes.Cert.Rewrite
import Solidity.Backend.CompilerOptimized

/-!
# The optimizing entry as a chain of certified passes

`optimizerStages` are the optimizer's own stages (`ConstFold.stages`), each a
`Rewrite`, so each has its own pass and certificate; `rewriteChain` of
`optimizerRounds n` is `n` rounds of them, then the checked entry and the lift.

`compileOptimized` falls back to the unoptimized program when the checked entry
refuses the optimized one. `compileOptimized_certified` covers both cases: the
selected code is the output of the chain of `selected` rewrites, and
`compileOptimized_refines` is the backward half of that chain's certificate. As in
`Compile.lean`, the selected program must have no `assert`.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm Solidity.Evm.Compiler
open Solidity.Optimizer Solidity.Optimizer.ConstFold
open Solidity.Backend.InternalFlow.RuntimeFrame

variable {C : Contract} {Γ Δ : Ctx}

/-- The optimizer's stages, each with its equality of runs. -/
def optimizerStages (Γ Δ : Ctx) : List (Rewrite C Γ Δ) :=
  [⟨_, inl_preserves Γ Δ⟩, ⟨_, cprop_preserves Γ Δ⟩, ⟨_, vopt_preserves simpFoldPass Γ Δ⟩,
    ⟨_, cfold_preserves Γ Δ⟩, ⟨_, dce_preserves Γ Δ⟩, ⟨_, dse_preserves Γ Δ⟩,
    ⟨_, cse_preserves Γ Δ⟩, ⟨_, rle_preserves Γ Δ⟩, ⟨_, dstore_preserves Γ Δ⟩,
    ⟨_, licm_preserves Γ Δ⟩, ⟨_, uve_preserves Γ Δ⟩]

/-- `n` rounds of the stages. -/
def optimizerRounds (n : Nat) (Γ Δ : Ctx) : List (Rewrite C Γ Δ) :=
  (List.replicate n (optimizerStages Γ Δ)).flatten

/-- The rounds rewrite the program to `Prog.optimize n`. -/
theorem rewritten_rounds (n : Nat) (p : Source C Γ Δ) :
    rewritten (optimizerRounds n Γ Δ) p = { p with prog := p.prog.optimize n } := by
  have chain (rs : List (Rewrite C Γ Δ)) : ∀ p : Source C Γ Δ,
      rewritten rs p = { p with prog := Pass.pipeline (rs.map Rewrite.run) p.prog } := by
    induction rs with
    | nil => exact fun _ => rfl
    | cons r rs ih => exact fun p => ih (r.source p)
  have rounds : Pass.pipeline ((optimizerRounds (C := C) n Γ Δ).map Rewrite.run) =
      Prog.optimize n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [optimizerRounds] at ih
      have order : (optimizerStages (C := C) Γ Δ).map Rewrite.run = stages Γ Δ := rfl
      simp only [optimizerRounds, List.replicate_succ, List.flatten_cons, List.map_append,
        Pass.pipeline_append, ih, order]
      rfl
  rw [chain, rounds]

/-- A chain's output at an input whose rewritten program is `P` compiled to
`r`: `r`'s code, lifted, for the worlds `r` admits. -/
theorem rewriteChain_emits (rs : List (Rewrite C Γ Δ)) (p : Source C Γ Δ) {b : Nat} {F : Frag Γ}
    {P : Solidity.Prog C Γ Δ} (eq : rewritten rs p = ⟨b, F, P⟩) {r : Compilation b F P}
    (compiled : Compiler.compile b F P = some r) (noAssert : P.asserts = false) :
    ∃ h, ((rewriteChain rs).pass.run p h).code = lift r.code ∧
      ∀ e, ((rewriteChain rs).pass.run p h).admits e ↔
        r.Input e.L e.frame e.base e.state e.machine := by
  have compiles : (rewritten rs p).Compiles := by
    rw [eq]
    exact ⟨by rw [compiled]; rfl, noAssert⟩
  refine ⟨(rewriteChain rs).dom p compiles, ?_⟩
  rw [(rewriteChain_run rs).1 p _ compiles]
  revert compiles
  rw [eq]
  intro compiles
  have result := (Source.compile_result ⟨b, F, P⟩ compiles).symm.trans compiled
  exact ⟨by rw [Option.some.inj result], fun e =>
    ⟨fun admits => admits r compiled, fun input r' h' => by
      rw [compiled] at h'
      cases h'
      exact input⟩⟩

/-- The rewrites `compileOptimized` ends up applying: all rounds if the checked
entry accepts the optimized program, and none otherwise. -/
def selected (n b : Nat) (F : Frag Γ) (P : Solidity.Prog C Γ Δ) : List (Rewrite C Γ Δ) :=
  if (Compiler.compile b F (P.optimize n)).isSome then optimizerRounds n Γ Δ else []

/-- **The optimizing entry through certificates**: whatever `compileOptimized`
selects, if the selected program has no `assert`, its code is the output of a
certified chain on the original program, for the worlds the result admits. -/
theorem compileOptimized_certified (n b : Nat) (F : Frag Γ) (P : Solidity.Prog C Γ Δ)
    {r : OptimizedCompilation b F P} (compiled : compileOptimized n b F P = some r)
    (noAssert : r.program.asserts = false) :
    ∃ h, ((rewriteChain (selected n b F P)).pass.run ⟨b, F, P⟩ h).code = lift r.result.code ∧
      ∀ e, ((rewriteChain (selected n b F P)).pass.run ⟨b, F, P⟩ h).admits e ↔
        r.result.Input e.L e.frame e.base e.state e.machine := by
  unfold compileOptimized at compiled
  split at compiled
  · next out hc =>
    cases compiled
    have rounds : selected n b F P = optimizerRounds n Γ Δ := by
      simp only [selected, hc, Option.isSome_some, if_true]
    rw [rounds]
    exact rewriteChain_emits _ ⟨b, F, P⟩ (rewritten_rounds n _) hc noAssert
  · next hn =>
    obtain ⟨out, hc, rfl⟩ := Option.map_eq_some_iff.mp compiled
    have none : selected n b F P = [] := by
      simp only [selected, hn, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [none]
    exact rewriteChain_emits [] _ rfl hc noAssert

/-- The backward half of the chain's certificate: on a world the selected result
admits, what the selected code shows is below what the original program shows. -/
theorem compileOptimized_refines (n b : Nat) (F : Frag Γ) (P : Solidity.Prog C Γ Δ)
    {r : OptimizedCompilation b F P} (compiled : compileOptimized n b F P = some r)
    (noAssert : r.program.asserts = false) (e : World C Γ MachineV2)
    (input : r.result.Input e.L e.frame e.base e.state e.machine.base) :
    (P1LangV2.targetPrefix e.machine.base.self e.machine.calls.length
      (runV2 (lift r.result.code) e.machine)).Le (P1LangV2.sourcePrefix (P.run e.state)) := by
  obtain ⟨h, code, admits⟩ := compileOptimized_certified n b F P compiled noAssert
  obtain ⟨_, _, _, below⟩ := (rewriteChain _).certs.cert.back _ h e () trivial trivial
    ((admits e.toBase).mpr input)
  rw [(rewriteChain_run _).2] at below
  rw [← code]
  exact below

end Solidity.Backend.Passes.Cert
