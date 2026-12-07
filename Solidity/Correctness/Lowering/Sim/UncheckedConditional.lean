import Solidity.Lowering.V07.ConditionalAssignments
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2

/-! Conditional assignment leaf for `Solidity.Goals.loweringBySimulationV3`.
The parent must connect actual producers and callbacks and discharge coverage,
composition and session obligations. This module does not establish RunsV3. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedConditional

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07
open ConditionalAssignments

/-- `(ci = ca) ? (i = a) : (j = b)` as an actual expression statement. -/
def statement {E : Source.Env} {R : List Source.STy} {M : Bool}
    {k : Source.SCtx} {Γ : Source.RCtx} {τ : Source.STy}
    (ci ca : Source.Idx Γ .bool) (i a j b : Source.Idx Γ τ) :
    Source.RStmt E R M k Γ Γ :=
  .expr (.cond (.assign (.local ci) (.local ca))
    (.assign (.local i) (.local a)) (.assign (.local j) (.local b)))

/-- Both captures remain live at the emitted program's exit. -/
def embedding {Γ : Ctx} {p : PrimTy} : Thin Γ (.val p :: .val .bool :: Γ) :=
  .drop (.drop .refl)

/-- Statement execution preserves the complete global state. -/
theorem source_statement {E : Source.Env} {R : List Source.STy} {M : Bool}
    {k : Source.SCtx} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (s : Source.EMState E Γ) (ci ca : Source.Idx Γ .bool) (choice : Bool)
    (i a j b : Source.Idx Γ τ) (read : s.1.get ca = .bool choice) :
    (Source.execS G F (n+4) nps ph (statement (R := R) (M := M) (k := k)
      ci ca i a j b) s.1).run (.nil, s.2) =
      (.ok (.normal (sourceAfter s ci choice i a j b).1), (.nil, s.2)) := by
  have run := source_run G F n s ci ca choice i a j b read
  simp only [ExceptT.run] at run
  rw [statement, Source.execS, Source.Hoare.run_bind]
  simp only [Source.EM.sub, ExceptT.run, ExceptT.mk, run]
  rfl

/-- All smaller horizons time out before the condition assignment writes. -/
theorem source_small {E : Source.Env} {R : List Source.STy} {M : Bool}
    {k : Source.SCtx} {Γ : Source.RCtx} {τ : Source.STy}
    (G : Source.Glob E) (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (s : Source.EMState E Γ) (ci ca : Source.Idx Γ .bool)
    (i a j b : Source.Idx Γ τ) (small : n < 4) :
    (Source.execS G F n nps ph (statement (R := R) (M := M) (k := k)
      ci ca i a j b) s.1).run (.nil, s.2) = (.error .timeout, (.nil, s.2)) := by
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => omega

/-- There are no loops in this emitted program, even at target fuel zero. -/
theorem target_program {C : Contract} {Γ : Ctx} {p : PrimTy}
    (s : State C Γ) (n : Nat) (ci ca : Idx Γ (.val .bool)) (choice : Bool)
    (i a j b : Idx Γ (.val p)) (read : TEnv.get ca s.env = choice) :
    (code ci ca i a j b).runF n s =
      .ok (⟨((targetAfter s ci choice i a j b).push (t := .val .bool) choice).push
        (TEnv.get (if choice then a else b) (TEnv.set ci choice s.env)), List.prefix_refl _⟩) := by
  change (code ci ca i a j b).run s = _
  exact prefix_run s ci ca choice i a j b read

/-- Full expression value, statement simulation, completed-source stability and
backward correspondence. Context maps need no positional or disjointness premise;
result types are exactly those admitted by the existing diagram value relation.
Both branches read from the state reached after the condition write. -/
theorem simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {k : Source.SCtx} {srcΓ : Source.RCtx} {τ : Source.STy}
    {C : Contract} {Γ : Ctx} {p : PrimTy}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun σ u => diagramV3.valRel σ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (ci ca : Source.Idx srcΓ .bool) (i a j b : Source.Idx srcΓ τ)
    (tci tca : Idx Γ (.val .bool)) (ti ta tj tb : Idx Γ (.val p))
    (mapCI : m.slot ci = ⟨.val .bool, tci⟩) (mapCA : m.slot ca = ⟨.val .bool, tca⟩)
    (mapI : m.slot i = ⟨.val p, ti⟩) (mapA : m.slot a = ⟨.val p, ta⟩)
    (mapJ : m.slot j = ⟨.val p, tj⟩) (mapB : m.slot b = ⟨.val p, tb⟩) :
    let choice : Bool := TEnv.get tca tgt.env
    let sv := (src.1.set ci (.bool choice)).get (if choice then a else b)
    let tv := TEnv.get (if choice then ta else tb) (TEnv.set tci choice tgt.env)
    let post := ((targetAfter tgt tci choice ti ta tj tb).push
      (t := .val .bool) choice).push tv
    let run := fun n => (Source.execS G F n nps ph
      (statement (R := R) (M := M) (k := k) ci ca i a j b) src.1).run (.nil, src.2)
    (∀ n, (Source.evalE G F (n+3) (.cond (.assign (.local ci) (.local ca))
      (.assign (.local i) (.local a)) (.assign (.local j) (.local b)))).run src =
        (.ok (.val sv), sourceAfter src ci choice i a j b)) ∧
    diagramV3.valRel τ (.val p) sv tv ∧
    (∀ n, (code tci tca ti ta tj tb).runF n tgt = .ok ⟨post, List.prefix_refl _⟩) ∧
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m embedding (run n)
        ((code tci tca ti ta tj tb).runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, (code tci tca ti ta tj tb).runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m embedding (run j) ((code tci tca ti ta tj tb).runF n tgt)) ∧
    FrameRel G F post := by
  dsimp only
  let choice : Bool := TEnv.get tca tgt.env
  have read : src.1.get ca = .bool choice :=
    valRel_bool (C := C) (H := tgt.H) _ _ (m.value_at _ _ _ related ca tca mapCA)
  have transported := transport G F 0 src tgt m (fun σ u => diagramV3.valRel σ u)
    related (fun v c h => valRel_bool (C := C) (H := tgt.H) v c h) ci ca i a j b tci tca ti ta tj tb
    mapCI mapCA mapI mapA mapJ mapB
  dsimp only at transported
  let run := fun n => (Source.execS G F n nps ph
    (statement (R := R) (M := M) (k := k) ci ca i a j b) src.1).run (.nil, src.2)
  have complete (n : Nat) (hn : 4 ≤ n) : run n =
      (.ok (.normal (sourceAfter src ci choice i a j b).1), (.nil, src.2)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [Nat.add_comm] using source_statement (R := R) (M := M) (k := k)
      G F d nps ph src ci ca choice i a j b read
  have bound (n : Nat) (done : (run n).1 ≠ .error .timeout) : 4 ≤ n := by
    by_cases h : 4 ≤ n
    · exact h
    · have small := source_small (R := R) (M := M) (k := k) G F n nps ph src
        ci ca i a j b (by omega)
      exact (done (congrArg Prod.fst small)).elim
  have final (n f : Nat) (hn : 4 ≤ n) : diagramV3.Final m embedding (run n)
      ((code tci tca ti ta tj tb).runF f tgt) := by
    rw [complete n hn, target_program tgt f tci tca choice ti ta tj tb rfl]
    refine ⟨?_, glob⟩
    have lifted : (m.wk (embedding (p := p))).Related
        (fun σ u => diagramV3.valRel σ u) (sourceAfter src ci choice i a j b).1
        ((targetAfter tgt tci choice ti ta tj tb).lift embedding
          (TEnv.get (if choice then ta else tb) (TEnv.set tci choice tgt.env),
            choice, (targetAfter tgt tci choice ti ta tj tb).env)).env :=
      ContextMap.related_wk m (targetAfter tgt tci choice ti ta tj tb)
      (fun σ u => diagramV3.valRel σ u) (sourceAfter src ci choice i a j b).1
      transported.2.2.2 (embedding (p := p))
      (TEnv.get (if choice then ta else tb) (TEnv.set tci choice tgt.env),
        choice, (targetAfter tgt tci choice ti ta tj tb).env)
    intro σ x
    simpa only [embedding, State.lift, State.push, TEnv.put, TEnv.wk, LTy.TDenote.wk]
      using lifted x
  refine ⟨fun n => source_run G F n src ci ca choice i a j b read,
    transported.2.2.1, fun n => target_program tgt n tci tca choice ti ta tj tb rfl,
    fun n done => final n _ (bound n done), ?_, fun n _ => ⟨4, final 4 n (by omega)⟩, frame⟩
  intro n n' le done
  change run n' = run n
  rw [complete n (bound n done), complete n' (Nat.le_trans (bound n done) le)]

end Solidity.Correctness.Lowering.Sim.UncheckedConditional
