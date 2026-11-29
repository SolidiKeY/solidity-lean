import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Hand-closed loop leaves of the algorithm benchmarks

`sol_prove` walks an annotated loop and leaves its initialization, step and
exit sequents as leaves.  Where `sol_close` runs past the declaration's
heartbeats on such a leaf, the benchmark closes it by hand, one declaration
per leaf: a `…Leaves` definition runs the walk once and hands back each open
leaf as a `Prop` (a `PSigma` of the leaf statements and the proof of the
specification from them), and each leaf lemma opens it with `algo_leaf`
(the first passes of `sol_close_quantified`, read off
`Calculus/CloseScoped/Steps.lean`) and finishes it in plain Lean.  Nothing
here changes a closer or raises a limit.
-/
namespace Solidity.Examples.Benchmark.Algorithms

/-- A leaf `⊨ᶠ ψ` of a `…Leaves` definition as a Lean goal over the typed
state: evaluated, its reads named, every binder introduced. -/
macro "algo_leaf" : tactic => `(tactic| (
  show Fml.Valid _
  sol_close_unwrap_th
  intro σ
  sol_close_eval
  all_goals try sol_close_facts
  all_goals try sol_close_reads
  all_goals try sol_close_landed
  all_goals try (intros; sol_close_reads_all)
  all_goals try (subst_vars; sol_close_reads_all)
  all_goals try intros))

/-- Every integer in range is the value of a `uint`. -/
theorem uint_witness (k : Int) (h0 : 0 ≤ k)
    (h1 : k < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    ∃ a : PrimTy.uint.Denote, k = a.val ∧ a.val = k :=
  ⟨⟨k, by simp only [PrimTy.inRange, decide_eq_true_eq]; exact ⟨h0, h1⟩⟩, rfl, rfl⟩

/-- A `uint` is not negative. -/
theorem uint_nonneg (x : PrimTy.uint.Denote) : 0 ≤ x.val := by
  have := x.2; simp only [PrimTy.inRange, decide_eq_true_eq] at this; exact this.1

/-- Every integer in range is the value of an `int`, with what holds of it. -/
theorem int_witness {P : Int → Prop} (k : Int)
    (h0 : -57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ k)
    (h1 : k < 57896044618658097711785492504343953926634992332820282019728792003956564819968)
    (hp : P k) : ∃ a : PrimTy.int.Denote, k = a.val ∧ P a.val :=
  ⟨⟨k, by simp only [PrimTy.inRange, decide_eq_true_eq]; exact ⟨h0, h1⟩⟩, rfl, hp⟩

end Solidity.Examples.Benchmark.Algorithms
