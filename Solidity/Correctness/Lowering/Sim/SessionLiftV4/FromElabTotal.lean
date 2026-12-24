import Solidity.Goals.LoweringSessionV2
import Solidity.Lowering.P9.InferenceCuts

/-!
# `Compilation.Names` and elaborated programs

* `Names` (`Goals/LoweringSession.lean`) asks a raw function for every `SrcFun`:
  every `Source.Decl` value of kind `function` and scope the main contract to
  which `P.prog.body` gives a body.
* `Source.progOf` gives a body to every `Decl` value that elaborates, whether or
  not the environment declares it (`Source/Elaborate.lean`). So an empty function
  of any name is a `SrcFun` (`empty_srcFun`).
* A compilation has finitely many functions, so `Names` fails for every program
  that `Source.elaborate` returns (`not_names`), and no such program is
  `InFragment` (`not_inFragment`).
-/

namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4

open Solidity.Goals.Shrink.Lowering

/-- A function `f` of the contract `main` with an empty body, whether or not it is declared. -/
def emptyFun (main f : String) : Source.Decl :=
  ⟨.function, f, some main, false,
    .function (.ident f) .nil none none .nil false none .nil (.some (.block .nil))⟩

/-- The empty function has a body in the program of every environment. -/
theorem empty_body (E : Source.Env) (main f : String) :
    ∃ rb, (Source.progOf E).body (emptyFun main f) = some rb := by
  have some : (Source.elabBody E (emptyFun main f)).isSome = true := by
    refine Solidity.Lowering.P9.InferenceCuts.body_some E _
      ⟨[], [], [], [], .nil, Source.readsValue none none, false⟩ ?_ ?_ ?_
    · simp [Source.Decl.frame?, emptyFun, Source.Frame.mk?, Source.Syn.tys, Source.Syn.paramNames]
    · rw [Source.ItemsD.infer, Source.ItemsD.inferN]; rfl
    · simp [emptyFun, Source.Decl.modInvs, Source.Syn.invList]
  obtain ⟨rb, h⟩ := Option.isSome_iff_exists.mp some
  exact ⟨rb.1, by simp [Source.progOf, h]⟩

/-- In an elaborated program, the empty function of any name is a `SrcFun`. -/
theorem empty_srcFun {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main f : String) :
    ∃ rb, SrcFun (srcProgOf el fixed main) (emptyFun main f) rb := by
  obtain ⟨rfl, prog⟩ := Solidity.Lowering.P9.elaborate_program h
  obtain ⟨rb, body⟩ := empty_body el.res.env main f
  exact ⟨rb, (congrArg (fun p => p.body (emptyFun main f)) (eq_of_heq prog)).trans body, rfl, rfl⟩

/-- Some name is in none of finitely many. -/
theorem exists_unused (l : List String) : ∃ f, f ∉ l := by
  have ⟨n, long⟩ : ∃ n, ∀ x ∈ l, x.length < n := by
    induction l with
    | nil => exact ⟨0, nofun⟩
    | cons y l ih =>
      obtain ⟨n, long⟩ := ih
      refine ⟨n + y.length + 1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := long x hx
        omega
  refine ⟨⟨List.replicate n 'a'⟩, fun mem => ?_⟩
  have := long _ mem
  simp only [String.length, List.length_replicate, Nat.lt_irrefl] at this

/-- **No compilation has the names of an elaborated program.** -/
theorem not_names {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String) (c : Compilation) :
    ¬ c.Names (srcProgOf el fixed main) := by
  intro names
  obtain ⟨f, unused⟩ := exists_unused (c.C.funs.map Prod.fst)
  obtain ⟨rb, src⟩ := empty_srcFun h fixed main f
  obtain ⟨fd, mem⟩ := names.1 _ rb src
  exact unused (List.mem_map_of_mem (f := Prod.fst) mem)

/-- No elaborated program is `InFragment`. -/
theorem not_inFragment [FreshNames] {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String) :
    ¬ InFragment (srcProgOf el fixed main) :=
  fun ⟨c, names, _⟩ => not_names h fixed main c names

/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.not_inFragment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms not_inFragment

end Solidity.Correctness.Lowering.Sim.SessionLiftV4
