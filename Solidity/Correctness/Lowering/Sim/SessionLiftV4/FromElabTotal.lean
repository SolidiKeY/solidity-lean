import Solidity.Goals.LoweringSessionV2
import Solidity.Lowering.P9.InferenceCuts

/-!
# The v3 and v4 session lifts hold vacuously

`SessionLiftV3 D` and `SessionLiftV4 D` hold for every diagram `D`, because no
program that `Source.elaborate` accepts meets their premise `Compilation.Names`.
The proof says nothing about lowering, and it uses neither `elabKernelTotalV2`
nor `Origin.deploys` or `Origin.enters`.

* `Names` (`Goals/LoweringSession.lean`) asks a raw function for every `SrcFun`:
  every `Source.Decl` value of the main contract to which `P.prog.body` gives a
  body.
* `Source.progOf` gives a body to every `Decl` value that elaborates, whether or
  not the environment declares it (`Source/Elaborate.lean`). So an empty function
  of any name is a `SrcFun` (`undeclared_srcFun`).
* A compilation has finitely many functions, so `Names` fails (`not_names`).

`sessionLiftV4DiagramV4_vacuous` therefore is **no evidence that lowering refines
the Source session**, and must not be registered as the goal's proof. A lift with
content needs `SrcFun` limited to declared functions (`d ∈ E.decls`), which is a
change of the goal. `Tools/RefuteFirst/Session.lean` compares the two sessions as
if `Names` held; what it finds concerns such a statement, not the one here.
-/

namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4

open Solidity.Goals.Shrink.Lowering

/-- A function `f` of the contract `main` with an empty body, declared nowhere. -/
def undeclared (main f : String) : Source.Decl :=
  ⟨.function, f, some main, false,
    .function (.ident f) .nil none none .nil false none .nil (.some (.block .nil))⟩

/-- The undeclared function has a body in the program of every environment. -/
theorem undeclared_srcFun (E : Source.Env) (pipeline : Roadmap.Pipeline) (fixed : Roadmap.Fixed)
    (main f : String) :
    ∃ rb, SrcFun (⟨Source.progOf E, pipeline, fixed, main⟩ : Source.SrcProg E)
      (undeclared main f) rb := by
  have some : (Source.elabBody E (undeclared main f)).isSome = true := by
    refine Solidity.Lowering.P9.InferenceCuts.body_some E _
      ⟨[], [], [], [], .nil, Source.readsValue none none, false⟩ ?_ ?_ ?_
    · simp [Source.Decl.frame?, undeclared, Source.Frame.mk?, Source.Syn.tys, Source.Syn.paramNames]
    · rw [Source.ItemsD.infer, Source.ItemsD.inferN]; rfl
    · simp [undeclared, Source.Decl.modInvs, Source.Syn.invList]
  obtain ⟨rb, h⟩ := Option.isSome_iff_exists.mp some
  exact ⟨rb.1, by simp [Source.progOf, h], rfl, rfl⟩

/-- **No compilation has the names of an elaborated program.** -/
theorem not_names {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String) (c : Compilation) :
    ¬ c.Names (srcProgOf el fixed main) := by
  intro names
  unfold Source.elaborate at h
  split at h
  · cases h
    obtain ⟨n, long⟩ : ∃ n, ∀ p ∈ c.C.funs, p.1.length < n := by
      induction c.C.funs with
      | nil => exact ⟨0, nofun⟩
      | cons p l ih =>
        obtain ⟨n, long⟩ := ih
        refine ⟨n + p.1.length + 1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · have := long q hq
          omega
    obtain ⟨rb, src⟩ := undeclared_srcFun r.env r.pipeline fixed main ⟨List.replicate n 'a'⟩
    obtain ⟨fd, mem⟩ := names.1 _ rb src
    exact absurd (long _ mem) (by simp [undeclared, String.length])
  · cases h

/-- No elaborated program is in the fragment of the v1 and v2 lifts. -/
theorem not_inFragment [FreshNames] {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String) :
    ¬ InFragment (srcProgOf el fixed main) :=
  fun ⟨c, names, _⟩ => not_names h fixed main c names

/-- The v3 lift holds for every diagram, by its false premise. -/
theorem sessionLiftV3_vacuous [FreshNames] (D : Diagram) : SessionLiftV3 D :=
  fun _ _ _ fixed main c elaborated _ names _ =>
    (not_names elaborated fixed main c names).elim

/-- The statement of the open goal `sessionLiftV4DiagramV4`, by its false premise.
No hypothesis about the elaborator is needed; see the module header before using it. -/
theorem sessionLiftV4DiagramV4_vacuous : Solidity.Goals.sessionLiftV4DiagramV4 :=
  letI : FreshNames := productionNames
  sessionLiftV4_of diagramV4 (sessionLiftV3_vacuous diagramV4)

/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.not_inFragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_inFragment

/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.sessionLiftV4DiagramV4_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sessionLiftV4DiagramV4_vacuous

end Solidity.Correctness.Lowering.Sim.SessionLiftV4
