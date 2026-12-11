import Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimal
import Solidity.Tools.Counterexample

/-!
# Refutation: SWC-101 `IntegerOverflowMinimal.run`

The `¬ ⊢ spec` theorem of `Examples/Benchmark/Swc/IntegerOverflowMinimal.lean` and the lemmas
it shares with `Refutations/WrappedEther.lean`, in that module's namespace under the names the
census reads.  They live here because the benchmark module is an input of the editor corpus,
frozen byte for byte (`vscode/test/perf/corpus-manifest.json`).  The counterexample store is
that module's private one, restated.
-/
namespace Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimal

/-! ## Refuting through a failing clause term

`Fml.eval3` reads an equation with a side that does not return as unknown;
`holds` reads it false when the other side returns.  The two lemmas below
certify such a counterexample: the update and the run are evaluated by the
kernel, the failing equation by `Tm.denote_eval`.  `Refutations/WrappedEther.lean`
uses them too. -/

section
open Solidity.Tools
variable {C : Contract}

/-- Whether `a`, `c` and `d` return in `σ` and the checked `op` fails on
`c` and `d` (an overflow): the equation `a = c op d` then fails. -/
def binopFails {Γ : Ctx} {op : BinOp} {q : PrimTy} (h : op.accepts q = true)
    (a : Tm C Γ (.val (op.ret q))) (c d : Tm C Γ (.val q)) (σ : State C Γ) : Bool :=
  match a.eval σ, c.eval σ, d.eval σ with
  | some _, some y, some z => (binopT op h y (some z)).isNone
  | _, _, _ => false

/-- An equation `a = c op d` is false where `a`, `c`, `d` return and `op`
fails on them: its right side denotes nothing, its left side a value. -/
theorem not_holds_eq_binop {Γ : Ctx} {σ : State C Γ} {op : BinOp} {q : PrimTy}
    {h : op.accepts q = true} {a : Tm C Γ (.val (op.ret q))} {c d : Tm C Γ (.val q)}
    (hc : binopFails h a c d σ = true) :
    ¬ holds σ (.eq a (.app2 (.binop op h) c d)) := by
  unfold binopFails at hc
  rw [holds_eq]
  cases ha : a.eval σ <;> cases hcv : c.eval σ <;> cases hd : d.eval σ <;>
    simp only [ha, hcv, hd, Bool.false_eq_true] at hc
  rename_i x y z
  rw [Tm.denote_eval σ a x ha]
  show ¬ some x = (c.denote σ).bind fun y => binopT op h y (d.denote σ)
  rw [Tm.denote_eval σ c y hcv, Tm.denote_eval σ d z hd, Option.bind_some,
    Option.isNone_iff_eq_none.mp hc]
  nofun

/-- `{U} [P] φ` is false where the update returns and the run of `P` ends
in a state that `test` accepts, and `test` accepts only states refuting `φ`. -/
theorem not_holds_upd_modal {Γ Δ Γ₁ Γ₀ : Ctx} {σ : State C Γ} {m m' : Modality}
    {U : Upd C Γ Δ} {P : Prog C Δ Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (test : State C Γ₀ → Bool) (ht : ∀ τ, test τ = true → ¬ holds τ φ)
    (hc : (match U.applyV σ with
      | some q => match σ.lift? q with
        | some σ' => match Prog.runFramesF loopFuel σ' P κ with
          | .ok τ => test τ
          | .error _ => false
        | none => false
      | none => false) = true) :
    ¬ holds σ (.upd m U (.modal m' P κ φ)) := by
  show ¬ U.afterT m σ (holds · _)
  rw [Upd.afterT_applyV]
  cases hU : U.applyV σ with
  | none => simp only [hU, Bool.false_eq_true] at hc
  | some q =>
    simp only [hU] at hc
    cases hl : σ.lift? q with
    | none => simp only [hl, Bool.false_eq_true] at hc
    | some σ' =>
      simp only [hl] at hc
      have happ := Prog.runFramesF_approx loopFuel σ' P κ
      cases hr : Prog.runFramesF loopFuel σ' P κ with
      | error => simp only [hr, Bool.false_eq_true] at hc
      | ok τ =>
        simp only [hr] at hc
        rw [hr] at happ
        obtain ⟨hg, hl'⟩ := State.lift?_spec hl
        intro hall
        have hm := hall σ' hg hl'
        simp only [holds, ← happ.eq nofun, Modality.afterRunTR] at hm
        exact ht τ hc hm.1

end

attribute [local instance] instInContract
open scoped Scoped

/-- The source's initial store, `count = 1`. -/
private def initialStore : Storage IntegerOverflowMinimal :=
  .cons (.prim (uintOfNat 1)) .nil

/-- `run(uint256 input)`, `unchecked { count -= input; }`, against
`ensures count == \old(count) - input`: refuted.  From `count = 1`,
`run(2)` wraps `count` to `2^256 - 1`, while the clause's `1 - 2` does
not return, so the equation is false. -/
theorem run_refuted : ¬ (⊢ spec!{ run }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel [(.user "input", .uint (uintOfNat 2))]
    (State.ofStorage initialStore) (Fml.not_holds_imp_of_not_holds ?_ ?_))
  case refine_2 =>
    refine not_holds_upd_modal (binopFails (op := .sub) (q := .uint) _ _ _ _)
      (fun _ h => not_holds_eq_binop h) ?_
    decide +kernel
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

end Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimal
