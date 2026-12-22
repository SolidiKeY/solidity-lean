import Solidity.Backend.Passes.Cert.Rewrite
import Solidity.Backend.CompilerOptimized

/-!
# The optimizing entry as a chain of certified passes

`optimizerStages` are the optimizer's own stages (`ConstFold.stages`), each a
`Rewrite`, so each has its own pass and certificate. `optimizeChain n` is `n`
rounds of them, then the checked entry and the lift.

`compileOptimized` falls back to the unoptimized program when the checked entry
refuses the optimized one. `compileOptimized_certified` covers both cases: the
selected code is the output of `optimizeChain n`, or of the chain without
rewrites. As in `Compile.lean`, the selected program must have no `assert`.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm Solidity.Evm.Compiler
open Solidity.Optimizer Solidity.Optimizer.ConstFold

variable {C : Contract} {Γ Δ : Ctx}

/-- The optimizer's stages, each with its equality of runs. -/
def optimizerStages (Γ Δ : Ctx) : List (Rewrite C Γ Δ) :=
  [⟨_, inl_preserves Γ Δ⟩, ⟨_, cprop_preserves Γ Δ⟩, ⟨_, vopt_preserves simpFoldPass Γ Δ⟩,
    ⟨_, cfold_preserves Γ Δ⟩, ⟨_, dce_preserves Γ Δ⟩, ⟨_, dse_preserves Γ Δ⟩,
    ⟨_, cse_preserves Γ Δ⟩, ⟨_, rle_preserves Γ Δ⟩, ⟨_, dstore_preserves Γ Δ⟩,
    ⟨_, licm_preserves Γ Δ⟩, ⟨_, uve_preserves Γ Δ⟩]

/-- They are the optimizer's stages, in its order. -/
theorem optimizerStages_run :
    (optimizerStages (C := C) Γ Δ).map Rewrite.run = stages Γ Δ := rfl

/-- `n` rounds of the stages. -/
def optimizerRounds (n : Nat) (Γ Δ : Ctx) : List (Rewrite C Γ Δ) :=
  (List.replicate n (optimizerStages Γ Δ)).flatten

theorem rewritten_eq : ∀ (rs : List (Rewrite C Γ Δ)) (p : Source C Γ Δ),
    rewritten rs p = { p with prog := Pass.pipeline (rs.map Rewrite.run) p.prog }
  | [], _ => rfl
  | r :: rs, p => rewritten_eq rs (r.source p)

theorem optimizerRounds_run : ∀ n : Nat,
    Pass.pipeline ((optimizerRounds (C := C) n Γ Δ).map Rewrite.run) =
      Prog.optimize n
  | 0 => rfl
  | n + 1 => by
    have ih := optimizerRounds_run n
    simp only [optimizerRounds] at ih
    simp only [optimizerRounds, List.replicate_succ, List.flatten_cons, List.map_append,
      Pass.pipeline_append, ih, optimizerStages_run]
    rfl

/-- The rounds rewrite the program to `Prog.optimize n`. -/
theorem rewritten_rounds (n : Nat) (p : Source C Γ Δ) :
    rewritten (optimizerRounds n Γ Δ) p = { p with prog := p.prog.optimize n } := by
  rw [rewritten_eq, optimizerRounds_run]

/-- The optimizing compiler: one certificate per stage of each round, then the
checked entry's and the lift's. -/
noncomputable def optimizeChain (n : Nat) : RewriteChain (optimizerRounds (C := C) n Γ Δ) :=
  rewriteChain _

theorem optimizeChain_length (n : Nat) :
    (optimizeChain (C := C) (Γ := Γ) (Δ := Δ) n).certs.length = 11 * n + 2 := by
  have rounds : (optimizerRounds (C := C) n Γ Δ).length = 11 * n := by
    simp only [optimizerRounds, List.length_flatten, List.map_replicate, List.sum_replicate_nat,
      optimizerStages, List.length_cons, List.length_nil, Nat.mul_comm]
  rw [optimizeChain, rewriteChain_length, rounds]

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
  rw [rewriteChain_run rs p _ compiles]
  revert compiles
  rw [eq]
  intro compiles
  have result := (Source.compile_result ⟨b, F, P⟩ compiles).symm.trans compiled
  exact ⟨by rw [Option.some.inj result], fun e =>
    ⟨fun admits => admits r compiled, fun input r' h' => by
      rw [compiled] at h'
      cases h'
      exact input⟩⟩

/-- **The optimizing entry through certificates**: whatever `compileOptimized`
selects, if the selected program has no `assert`, its code is the output of a
certified chain on the original program (every stage of `n` rounds, or none on
the fallback), emitted for the worlds the selected result admits. -/
theorem compileOptimized_certified (n b : Nat) (F : Frag Γ) (P : Solidity.Prog C Γ Δ)
    {r : OptimizedCompilation b F P} (compiled : compileOptimized n b F P = some r)
    (noAssert : r.program.asserts = false) :
    ∃ rs : List (Rewrite C Γ Δ), (rs = optimizerRounds n Γ Δ ∨ rs = []) ∧
      ∃ h, ((rewriteChain rs).pass.run ⟨b, F, P⟩ h).code = lift r.result.code ∧
        ∀ e, ((rewriteChain rs).pass.run ⟨b, F, P⟩ h).admits e ↔
          r.result.Input e.L e.frame e.base e.state e.machine := by
  unfold compileOptimized at compiled
  split at compiled
  · next out hc =>
    cases compiled
    exact ⟨_, .inl rfl, rewriteChain_emits _ _ (rewritten_rounds n _) hc noAssert⟩
  · obtain ⟨out, hc, rfl⟩ := Option.map_eq_some_iff.mp compiled
    exact ⟨[], .inr rfl, rewriteChain_emits [] _ rfl hc noAssert⟩

end Solidity.Backend.Passes.Cert
