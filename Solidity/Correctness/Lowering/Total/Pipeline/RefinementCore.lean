import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Source.HorizonFuel

/-! Additive refinement core (H3336). The explicit environment abstraction is
an undischarged obligation, stronger than source-total initial matching. This
module does not prove `Solidity.Goals.lowerLoopsCorrect` or change its boundary.
The policies observe outcome kinds only, not states, events or external EVM runs. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.RefinementCore

open Solidity.Roadmap Solidity.Roadmap.G49Final
open Simulation Observe

/-- A sound, surjective abstraction covering every target state. Neither
`InitialMatching` nor the primitive onto lemmas alone constructs this data. -/
structure EnvironmentV2
    (rel : (E : Source.Env) → (C : Contract) → StateRelation E C)
    (s : SourceProgram) {C : Contract} {Γ : Ctx}
    (m : Lowering.V07.ContextMap s.before Γ) where
  source : State C Γ → SourceExecution s
  admitted : ∀ t, Admitted (source t)
  locals : ∀ t, m.Related ((rel s.env C).val t.H) (source t).initial.1 t.env
  globals : ∀ t, (rel s.env C).glob (source t).glob (source t).frame
    (source t).initial.2 t.glob
  onto : ∀ e, Admitted e → ∃ t, source t = e

private theorem result_stable {s : SourceProgram} (e : SourceExecution s)
    (a : Admitted e) {n k : Nat} (le : n ≤ k)
    (done : (e.result n).1 ≠ .error .timeout) : e.result k = e.result n := by
  rcases e with ⟨G, F, nps, ph, initial, plan, known⟩
  rcases a with ⟨rfl, rfl, _, _⟩
  exact (Source.Below.mono
    (fun n => (Source.belowAt G n).execItems F nps ph s.items initial.1) le).eq_of_done
      (.nil, initial.2) done

private theorem final_outcome {s : SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}
    {rel : StateRelation s.env C} {m : Lowering.V07.ContextMap s.before Γ}
    {m' : Lowering.V07.ContextMap s.after Δ} {emb : Thin Γ Δ}
    {G : Source.Glob s.env} {F : Source.Fr} {src : SourceResult s}
    {tgt : TRes (Out C H Δ)} (h : Final rel m m' emb G F src tgt) :
    sourceOutcome src.1 = targetOutcome tgt := by
  rcases src with ⟨r, st⟩
  cases r with
  | ok o =>
    cases o <;> cases tgt <;> simp_all only [Final, sourceOutcome, targetOutcome]
  | error halt =>
    cases halt with
    | timeout =>
      cases tgt with
      | ok o => exact False.elim h
      | error halt => cases halt <;> simp_all only [Final, sourceOutcome, targetOutcome]
    | stuck msg => cases tgt <;> exact False.elim h
    | revert d =>
      cases tgt with
      | ok o => exact False.elim h
      | error halt =>
        change halt = THalt.ofData d ∨ (halt = .panic ∧ ∃ c, d = Source.panicData c) at h
        rcases h with rfl | ⟨rfl, _⟩
        · cases d <;> rfl
        · rfl

private theorem first_agrees (f : Nat → Option Outcome) (o : Option Outcome)
    (h : ∀ k, f k = none ∨ f k = o) : ∀ n, first f n = none ∨ first f n = o := by
  intro n
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rcases ih with hn | hn
    · simpa only [first, hn] using h (n + 1)
    · cases ho : o with
      | none => simpa only [first, hn, ho] using h (n + 1)
      | some v => exact .inr (by simp only [first, hn, ho])

private theorem first_none_last {f : Nat → Option Outcome} {n : Nat}
    (h : first f n = none) : f n = none := by
  cases n with
  | zero => exact h
  | succ n =>
    simp only [first] at h
    split at h
    · contradiction
    · exact h

/-- On a related admitted pair, every source prefix fits the target and some
source prefix equals the target. Early completions use semantic stability. -/
private theorem observations {s : SourceProgram} {C : Contract} {Γ : Ctx}
    {p : Blk C Γ} {rel : (E : Source.Env) → (C : Contract) → StateRelation E C}
    {m : Lowering.V07.ContextMap s.before Γ}
    {m' : Lowering.V07.ContextMap s.after p.1} {emb : Thin Γ p.1}
    (sim : SimulatesAt rel s p m m' emb) (e : SourceExecution s) (t : State C Γ)
    (a : Admitted e) (ls : m.Related ((rel s.env C).val t.H) e.initial.1 t.env)
    (gl : (rel s.env C).glob e.glob e.frame e.initial.2 t.glob) :
    (∀ n, (silent (first (fun k => sourceOutcome (e.result k).1) n)).Le
      (silent (targetOutcome (p.2.run t)))) ∧
    ∃ N, first (fun k => sourceOutcome (e.result k).1) N = targetOutcome (p.2.run t) := by
  obtain ⟨N, hn⟩ := sim e t a ls gl
  have eventual (k : Nat) := final_outcome (hn k)
  have agree (k : Nat) : sourceOutcome (e.result k).1 = none ∨
      sourceOutcome (e.result k).1 = targetOutcome (p.2.run t) := by
    cases ho : sourceOutcome (e.result k).1 with
    | none => exact .inl rfl
    | some o =>
      have done : (e.result k).1 ≠ .error .timeout := by
        intro eq
        simp only [eq, sourceOutcome] at ho
        contradiction
      have stable := result_stable e a (Nat.le_add_right k N) done
      exact .inr (ho.symm.trans (by simpa only [stable] using eventual k))
  have firstAgree := first_agrees _ _ agree
  constructor
  · intro n
    refine ⟨List.prefix_refl _, ?_⟩
    rcases firstAgree n with h | h
    · exact .inl h
    · exact .inr (congrArg silent h.symm)
  · refine ⟨N, ?_⟩
    rcases firstAgree N with h | h
    · have last := first_none_last h
      have atN := eventual 0
      simp only [Nat.zero_add] at atN
      exact h.trans (last.symm.trans atN)
    · exact h

/-- H3336 v2: simulation implies both refinement directions given an explicit
covering abstraction. This is conditional until `EnvironmentV2` is discharged. -/
noncomputable def passCorrectV2
    {rel : (E : Source.Env) → (C : Contract) → StateRelation E C}
    {s : SourceProgram} {C : Contract} {Γ : Ctx} {p : Blk C Γ}
    {m : Lowering.V07.ContextMap s.before Γ}
    {m' : Lowering.V07.ContextMap s.after p.1} {emb : Thin Γ p.1}
    (sim : SimulatesAt rel s p m m' emb) (env : EnvironmentV2 rel s (C := C) m) :
    PassCorrect (Observe.source s).behaviour (Observe.target p).behaviour where
  envAbs := env.source
  envSound t _ := env.admitted t
  envOnto e a := by
    obtain ⟨t, h⟩ := env.onto e a
    exact ⟨t, trivial, h⟩
  need _ _ := (0 : Nat)
  need_ok t n _ _ :=
    ⟨⟨trivial, trivial, trivial⟩,
      (observations sim (env.source t) t (env.admitted t) (env.locals t) (env.globals t)).1 n⟩
  back t _ _ _ _ := by
    obtain ⟨N, h⟩ :=
      (observations sim (env.source t) t (env.admitted t) (env.locals t) (env.globals t)).2
    exact ⟨N, trivial, trivial, List.prefix_refl _, .inr (congrArg silent h)⟩

/-- The pipeline adapter uses the positional map selected by `Bound`. It does
not assume a lowering correctness theorem or choose a concrete decoder. -/
theorem pipelineV2 {rel : (E : Source.Env) → (C : Contract) → StateRelation E C}
    {decode : Request → Option SourceProgram} (bound : Bound rel decode)
    {r : Request} {o after parts} {p : Blk r.contract r.context.ctx} {s : SourceProgram}
    (decoded : decode r = some s) (run : r.pipeline o after parts p)
    (coverage : ∀ m : Lowering.V07.ContextMap s.before r.context.ctx,
      Positional m → Nonempty (EnvironmentV2 rel s (C := r.contract) m)) :
    Nonempty (PassCorrect (Observe.source s).behaviour (Observe.target p).behaviour) := by
  obtain ⟨m, m', emb, pos, sim⟩ := bound r o after parts p s decoded run
  obtain ⟨env⟩ := coverage m pos
  exact ⟨passCorrectV2 sim env⟩

end Solidity.Correctness.Lowering.Total.Pipeline.RefinementCore
