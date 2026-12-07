import Solidity.Lowering.V07.ShortCircuit
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Source.HorizonFuel

/-! Assignment short circuit toward `Solidity.Goals.loweringBySimulationV3`.
This semantic leaf does not select a producer or establish `RunsV3`. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07

/-- The actual expression statement, valid also in an unchecked scope. -/
def statement {E : Source.Env} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    {Γ : Source.RCtx} (conj : Bool) (i a j b : Source.Idx Γ .bool) :
    Source.RStmt E R M k Γ Γ :=
  .expr (.binary (if conj then .and else .or)
    (.assign (.local i) (.local a)) (.assign (.local j) (.local b)))

/-- No loop consumes target fuel, including zero. The result binder remains. -/
theorem target_fuel {C : Contract} {Γ : Ctx} (conj : Bool)
    (i a j b : Idx Γ (.val .bool)) (n : Nat) (tgt : State C Γ) :
    (shortAssignPrefix conj i a j b).runF n tgt =
      (shortAssignPrefix conj i a j b).run tgt := by
  cases conj <;> rfl

/-- Lift the operational transport through the actual expression statement.
All indices may alias as allowed by `ContextMap`; the right read is reached,
not initial. The emitted fresh result binder is explicitly retained. -/
theorem transport {E : Source.Env} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (fuel nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (V : (τ : Source.STy) → (u : LTy) → Source.Val E.layout τ → u.TDenote C tgt.H → Prop)
    (related : m.Related V src.1 tgt.env)
    (reflect : ∀ v c, V .bool (.val .bool) v c → v = .bool c)
    (conj : Bool) (i a j b : Source.Idx srcΓ .bool) (ti ta tj tb : Idx Γ (.val .bool))
    (mapI : m.slot i = ⟨.val .bool,ti⟩) (mapA : m.slot a = ⟨.val .bool,ta⟩)
    (mapJ : m.slot j = ⟨.val .bool,tj⟩) (mapB : m.slot b = ⟨.val .bool,tb⟩) :
    let x := TEnv.get ta tgt.env
    let y := TEnv.get tb (TEnv.set ti x tgt.env)
    let ls := if needsRight conj x then (src.1.set i (.bool x)).set j (.bool y)
      else src.1.set i (.bool x)
    let caller := tgt.withEnv (if needsRight conj x then TEnv.set tj y (TEnv.set ti x tgt.env)
      else TEnv.set ti x tgt.env)
    let post := caller.push (t := .val .bool) (if needsRight conj x then y else x)
    (Source.execS G F (fuel+4) nps ph (statement (R := R) (M := M) (k := k) conj i a j b)
      src.1).run (.nil,src.2) = (.ok (.normal ls),(.nil,src.2)) ∧
    (∀ n, (shortAssignPrefix conj ti ta tj tb).runF n tgt =
      .ok (⟨post,List.prefix_refl _⟩ : Out C tgt.H _)) ∧
    (m.wk (.drop .refl)).Related V ls post.env ∧ post.glob = tgt.glob := by
  dsimp only
  have h := short_assignment_transport G F fuel src tgt m V related reflect
    conj i a j b ti ta tj tb mapI mapA mapJ mapB
  have expr := h.1
  simp only [ExceptT.run] at expr
  have sub : (Source.EM.sub src.1 (Source.evalE G F (fuel+3)
      (.binary (if conj then .and else .or) (.assign (.local i) (.local a))
        (.assign (.local j) (.local b))))).run (.nil,src.2) =
      (.ok (.val (.bool (if needsRight conj (TEnv.get ta tgt.env) then
          TEnv.get tb (TEnv.set ti (TEnv.get ta tgt.env) tgt.env) else TEnv.get ta tgt.env)),
        if needsRight conj (TEnv.get ta tgt.env) then
          (src.1.set i (.bool (TEnv.get ta tgt.env))).set j
            (.bool (TEnv.get tb (TEnv.set ti (TEnv.get ta tgt.env) tgt.env)))
        else src.1.set i (.bool (TEnv.get ta tgt.env))),(.nil,src.2)) := by
    simp only [Source.EM.sub, ExceptT.run, ExceptT.mk, expr]
    split <;> rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [statement, Source.execS, Source.Hoare.run_bind, sub]
    rfl
  · intro n
    rw [target_fuel, short_assign_prefix_run tgt conj ti ta tj tb _ rfl]
    by_cases take : needsRight conj (TEnv.get ta tgt.env) = true
    · simp only [State.push, State.withEnv, State.setLocal, if_pos take]
    · simp only [State.push, State.withEnv, State.setLocal, if_neg take]
  · intro τ idx
    by_cases take : needsRight conj (TEnv.get ta tgt.env) = true
    · simpa only [ContextMap.wk, Idx.wk, State.push, State.withEnv, if_pos take] using h.2.2.1 idx
    · simpa only [ContextMap.wk, Idx.wk, State.push, State.withEnv, if_neg take] using h.2.2.1 idx
  · rfl

/-- Small Source horizons really time out, before either assignment writes.
This is not a correspondence between timeout and target divergence. -/
theorem source_small {E : Source.Env} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (src : Source.EMState E Γ)
    (conj : Bool) (i a j b : Source.Idx Γ .bool) (small : n < 4) :
    (Source.execS G F n nps ph (statement (R := R) (M := M) (k := k) conj i a j b)
      src.1).run (.nil,src.2) = (.error .timeout,(.nil,src.2)) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => cases conj <;> rfl
  | 3 => cases conj <;> rfl
  | n+4 => omega

/-- Forward matching at the frozen diagram fuel, stability after completion,
and backward matching for every completed emitted execution. No execution
result is assumed. The actual emitted program is the existing prefix, with
its fresh Boolean binder; producer/callback linkage remains with the parent. -/
theorem simulates {E : Source.Env} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt)
    (conj : Bool) (i a j b : Source.Idx srcΓ .bool) (ti ta tj tb : Idx Γ (.val .bool))
    (mapI : m.slot i = ⟨.val .bool,ti⟩) (mapA : m.slot a = ⟨.val .bool,ta⟩)
    (mapJ : m.slot j = ⟨.val .bool,tj⟩) (mapB : m.slot b = ⟨.val .bool,tb⟩) :
    let run := fun n => (Source.execS G F n nps ph
      (statement (R := R) (M := M) (k := k) conj i a j b) src.1).run (.nil,src.2)
    let program := shortAssignPrefix conj ti ta tj tb
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m (.drop .refl) (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m (.drop .refl) (run j) (program.runF n tgt)) := by
  let run := fun n => (Source.execS G F n nps ph
    (statement (R := R) (M := M) (k := k) conj i a j b) src.1).run (.nil,src.2)
  have h := transport (R := R) (M := M) (k := k) G F 0 nps ph src tgt m
    (fun τ u => diagramV3.valRel τ u) related (valRel_bool (C := C) (H := tgt.H)) conj i a j b ti ta tj tb
    mapI mapA mapJ mapB
  have final (n : Nat) : diagramV3.Final m (.drop .refl) (run 4)
      ((shortAssignPrefix conj ti ta tj tb).runF n tgt) := by
    rw [show run 4 = _ from h.1, h.2.1 n]
    refine ⟨h.2.2.1,?_⟩
    exact glob
  have done : (run 4).1 ≠ .error .timeout := by rw [show run 4 = _ from h.1]; intro h; cases h
  have stable (n n' : Nat) (le : n ≤ n') (completed : (run n).1 ≠ .error .timeout) :
      run n' = run n :=
    (Source.Below.mono (f := fun n => Source.execS G F n nps ph
      (statement (R := R) (M := M) (k := k) conj i a j b) src.1)
      (fun n => (Source.belowAt G n).execS F nps ph _ src.1) le).eq_of_done _ completed
  refine ⟨?_,stable,fun n _ => ⟨4,final n⟩⟩
  intro n completed
  have same : run n = run 4 := by
    rcases Nat.le_total n 4 with le | le
    · exact (stable n 4 le completed).symm
    · exact stable 4 n le done
  change diagramV3.Final m _ (run n) _
  rw [same]
  exact final _

/- The completion and timeout exports retain the CI axiom audit's inventory. -/
/--
info: 'Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit.simulates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simulates

/--
info: 'Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit.source_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms source_small

end Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit
