import Solidity.Goals.LoweringSessionV2
import Solidity.Lowering.P9.InferenceCuts

/-!
# The wide binding of the v3 session lift at `diagramV4`

Can `Solidity.Goals.sessionLiftV3DiagramV4` hold? It does, and only because its
premises never hold together; the binding itself is refuted.

**The binding fails.** `diagramV4` associates no run whose output context or
fresh names differ from the request's (`mismatch_unassociated`). An empty body
is produced in every context under every names (`run_production`), for
`contract C { function f() internal {} }`. So `BodiesBound diagramV4` fails for
it (`not_bodiesBound`), and `BodiesBoundV3` does not ask about such a run
(`run_excluded`).

**The goal is not refuted.** The contract meets `Origin` and `Accepted`
(`origin`, `accepted`), but no compilation of any elaborated program meets
`Compilation.Names` (`not_names`): `SrcFun` ranges over every `Source.Decl`, not
only the program's, `Source.progOf` elaborates an empty function of any name,
declared or not, and a contract has finitely many function names. Hence `SessionLiftV3 D` and `SessionLiftV4 D` hold
for every `D` with no content (`sessionLiftV3_vacuous`, `sessionLiftV4_vacuous`),
at `diagramV4` too (`sessionLiftV3DiagramV4_vacuous`,
`sessionLiftV4DiagramV4_vacuous`). These theorems do not have the names the goals
register: whether a vacuous statement closes a goal is not decided here.

**With `Names` read over the program's own declarations** (`declared`):

* the v3 lift at `diagramV4` is false, even if its conclusion is only the binding
  of declared functions (`not_declaredLiftV3`);
* `BodiesBoundV3 D` still fails, for every `D` (`not_bodiesBoundV3`): `SrcFun`
  also supplies an undeclared `f(bool)`, whose local has no slot in the run's
  empty context. So a repair has to restrict `SrcFun`, not only `Names`; whether
  that suffices is not examined here.
-/

namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-! ## (1) No association across a mismatch -/

/-- Every association of `diagramV4` places the run in the request's context
under the request's names. -/
theorem assoc_placed {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : diagramV4.Assoc b u m) :
    u.Γ = (request b u).context.ctx ∧ u.output.names = (request b u).context.names := by
  rcases DiagramV4.assoc_iff.mp h with (old | new) | checked | ⟨⟨w⟩⟩
  · exact ⟨old.1, old.2.1⟩
  · exact ⟨new.1, new.2.1⟩
  · exact ⟨checked.2.1, checked.2.2.1⟩
  · have placed := w.placement
    simpa only [request, Total.Request.context, w.selected, Option.map_some,
      Option.getD_some] using placed

/-- A run whose output context or names differ from the request's has no association. -/
theorem mismatch_unassociated {b : Body} {u : Emitted}
    (h : u.Γ ≠ (request b u).context.ctx ∨ u.output.names ≠ (request b u).context.names)
    (m : ContextMap b.ctx u.Γ) : ¬ diagramV4.Assoc b u m := fun assoc =>
  h.elim (· (assoc_placed assoc).1) (· (assoc_placed assoc).2)

/-! ## The contract `contract C { function f() internal {} }` -/

/-- The raw function: no parameters, an empty body. -/
def rawF : FunDecl := { params := [], body := [] }

/-- The raw compilation. `f` is internal, so no calldata selects an entry. -/
def comp : Compilation where
  C := { vars := [], funs := [("f", rawF)] }
  ctorArgs _ := some []
  entries _ := none

/-- An internal Source function with an empty body. -/
def partOf (name : String) (ps : Source.Syn (.list .param)) : Source.Syn (.part false) :=
  .function (.ident name) ps (some .internal) none .nil false none .nil (.some (.block .nil))

def unit : Source.Syn .unit :=
  .unit (.cons (.contract false "C" .none .nil (.cons (partOf "f" .nil) .nil)) .nil)

/-- The declaration of `partOf name ps` in the contract `scope`. -/
def declOf (scope name : String) (ps : Source.Syn (.list .param)) : Source.Decl :=
  ⟨.function, name, some scope, false, partOf name ps⟩

/-- An environment that types the parameters elaborates the declaration, whether
it declares it or not. -/
theorem elabBody_some (E : Source.Env) (scope name : String)
    {ps : Source.Syn (.list .param)} {τs : List Source.STy}
    (hp : ps.tys E (some scope) .memory = some τs) :
    ∃ rb, (Source.elabBody E (declOf scope name ps)).map Subtype.val = some rb ∧
      rb.locals.length = (Source.Frame.locals
        ⟨ps.paramNames, τs, [], [], .nil, true, false⟩).length := by
  have hf : (declOf scope name ps).frame? E =
      some ⟨ps.paramNames, τs, [], [], .nil, true, false⟩ := by
    simp only [declOf, partOf, Source.Decl.frame?, Source.Frame.mk?, hp]
    rfl
  have some := Lowering.P9.InferenceCuts.body_some E (declOf scope name ps) _ hf rfl
    (by rw [show (declOf scope name ps).modInvs = .nil from rfl, Source.Syn.invList])
  obtain ⟨⟨rb, derived⟩, hb⟩ := Option.isSome_iff_exists.mp some
  refine ⟨rb, by rw [hb]; rfl, ?_⟩
  obtain ⟨frame, _, hf', ⟨_, _, _, _, hl, _, _⟩, _⟩ := derived
  cases Option.some.inj (hf.symm.trans hf')
  rw [hl, Source.tysOf, List.length_map]

/-- An elaboration of `r` keeps `r`, and its bodies are those `elabBody` gives. -/
theorem elaborated {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) :
    el.res = r ∧ el.prog.body = fun d => (Source.elabBody el.res.env d).map Subtype.val := by
  obtain ⟨rfl, prog⟩ := Lowering.P9.elaborate_program h
  exact ⟨rfl, by rw [eq_of_heq prog]; rfl⟩

/-- The declaration of the contract itself. -/
def contractDecl : Source.Decl :=
  ⟨.contract, "C", none, true, .contract false "C" .none .nil (.cons (partOf "f" .nil) .nil)⟩

theorem unit_decls (pipeline : Roadmap.Pipeline) :
    (Source.resolveUnit { pipeline } unit).env.decls =
      [contractDecl, declOf "C" "f" .nil] := by
  simp only [Source.resolveUnit, Source.Syn.env, Source.Syn.decls, unit,
    Source.Syn.collect, partOf]
  rfl

/-- `Source.elaborate` accepts the unit, under every pipeline. -/
theorem elaborates (pipeline : Roadmap.Pipeline) :
    ∃ el, Source.elaborate (Source.resolveUnit { pipeline } unit) = some el := by
  have ok : Source.elaborates (Source.resolveUnit { pipeline } unit).env = true := by
    obtain ⟨rb, hb, _⟩ :=
      elabBody_some (Source.resolveUnit { pipeline } unit).env "C" "f" (ps := .nil) rfl
    have body : (Source.elabBody (Source.resolveUnit { pipeline } unit).env
        (declOf "C" "f" .nil)).isSome = true := by
      rw [← Option.isSome_map, hb]; rfl
    have bases := Lowering.P9.InferenceCuts.base_some
      (Source.resolveUnit { pipeline } unit).env "C"
      (by rw [show (Source.resolveUnit { pipeline } unit).env.inheritOf "C" = .nil by
        simp only [Source.Env.inheritOf, unit_decls]; rfl, Source.Syn.inheritList])
      (by simp only [Source.Env.ctorDecl, unit_decls]; rfl)
    have contracts : (Source.resolveUnit { pipeline } unit).env.contracts = ["C"] := by
      simp only [Source.Env.contracts, unit_decls]; rfl
    simp only [Source.elaborates, contracts, unit_decls, List.all_cons, List.all_nil, body, bases,
      show contractDecl.hasBody = false from rfl, show contractDecl.init? = none from rfl,
      show (declOf "C" "f" .nil).init? = none from rfl, Option.isNone_none, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.and_true]
  exact ⟨_, by unfold Source.elaborate; rw [if_pos ok]⟩

/-! ## (2) The run in any context -/

/-- The run of `f`'s empty body whose output is placed in `Γ` under `names`. -/
def run (Γ : Ctx) (names : List Var) : Emitted where
  C := comp.C
  Γ := Γ
  output :=
    { raw := [], afterLower := ⟨([], 0), {}⟩,
      elabScope := calleeScope { funs := comp.C.funs } comp.C.funs false 0 0,
      beforeElab := ⟨([], 0), {}⟩, afterElab := ⟨([], 0), {}⟩,
      elaborated := [], names, program := ⟨Γ, .nil⟩ }

/-- The ordinary site inlining `f`, in an empty context. -/
def site : Site := .callee rawF [] false false [] comp.C.funs 0

/-- A resolved body read against the raw body of `f` at `site`. -/
abbrev bodyAt {E : Source.Env} (rb : Source.RBody E) : Body :=
  Body.ofResolved rb [] (some []) { funs := comp.C.funs } ⟨([], 0), {}⟩ site

theorem site_calls : site.Calls comp.C "f" := List.mem_singleton.mpr rfl

/-- **The production run**: the empty body is lowered and elaborated in every
output context, under every names. -/
theorem run_production {E : Source.Env} (rb : Source.RBody E) (Γ : Ctx) (names : List Var) :
    letI : FreshNames := productionNames
    Production (bodyAt rb) (run Γ names) := by
  letI : FreshNames := productionNames
  have lowered : calleeBody comp.C rawF [] false false [] = pure [] := by
    have loops : lowerLoops (some []) [] = pure [] := by
      unfold lowerLoops
      rw [lowerList]
      rfl
    have liftNil : ElabM.lift (pure ([] : List RawStmt)) = pure [] := rfl
    have fresh (avoid live : List String) :
        ElabM.lift (freshenBlocks avoid live []) = pure [] := by
      rw [freshenBlocks_nil]
      rfl
    simp only [calleeBody, rawF, renameStmts_nil, List.map_nil, pure_bind, loops,
      lowerReturns_nil, liftNil, wrapMods_nil, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, fresh]
    rfl
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · change (((calleeBody comp.C rawF [] false false []).run _).run _).run _ = _
    rw [lowered]
    rfl
  · change (((elabStmtsP comp.C []).run _).run _).run _ = _
    rw [elabStmtsP_nil]
    rfl

theorem run_accepted (Γ : Ctx) (names : List Var) : Accepted (run Γ names) := .nil

/-- The request's context and names are empty. -/
theorem run_context {E : Source.Env} (rb : Source.RBody E) (Γ : Ctx) (names : List Var) :
    (request (bodyAt rb) (run Γ names)).context = [] := rfl

/-- The run in a nonempty context, or under a nonempty list of names, has no association. -/
theorem run_unassociated {E : Source.Env} (rb : Source.RBody E) {Γ : Ctx} {names : List Var}
    (h : Γ ≠ [] ∨ names ≠ []) (m : ContextMap (bodyAt rb).ctx (run Γ names).Γ) :
    ¬ diagramV4.Assoc (bodyAt rb) (run Γ names) m :=
  mismatch_unassociated h m

/-! ## (3) The binding fails -/

open Classical in
/-- The program with only the bodies of the declarations of `E`. -/
noncomputable def declared {E : Source.Env} (P : Source.SrcProg E) : Source.SrcProg E :=
  { P with prog := { P.prog with body := fun d => if d ∈ E.decls then P.prog.body d else none } }

theorem srcFun_declared {E : Source.Env} {P : Source.SrcProg E} {d : Source.Decl}
    {rb : Source.RBody E} : SrcFun (declared P) d rb ↔ d ∈ E.decls ∧ SrcFun P d rb := by
  by_cases mem : d ∈ E.decls <;> simp [SrcFun, declared, mem]

/-- An empty internal function of the main contract whose parameters type is a
Source function of every elaborated program, declared or not. -/
theorem srcFun_of {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main name : String)
    {ps : Source.Syn (.list .param)} {τs : List Source.STy}
    (hp : ps.tys el.res.env (some main) .memory = some τs) :
    ∃ rb, SrcFun (srcProgOf el fixed main) (declOf main name ps) rb ∧
      rb.locals.length = (Source.Frame.locals
        ⟨ps.paramNames, τs, [], [], .nil, true, false⟩).length := by
  obtain ⟨rb, hb, hl⟩ := elabBody_some el.res.env main name hp
  exact ⟨rb, ⟨(congrFun (elaborated h).2 _).trans hb, rfl, rfl⟩, hl⟩

section Bound

variable {pipeline : Roadmap.Pipeline} {el : Source.Elaborated}

/-- `BodiesBound diagramV4` fails already over the declared functions. -/
theorem not_declaredBound (h : Source.elaborate (Source.resolveUnit { pipeline } unit) = some el)
    (fixed : Roadmap.Fixed) :
    letI : FreshNames := productionNames
    ¬ BodiesBound diagramV4 (declared (srcProgOf el fixed "C")) comp := by
  letI : FreshNames := productionNames
  intro bound
  obtain ⟨rb, src, _⟩ := srcFun_of h fixed "C" "f" (ps := .nil) rfl
  have mem : declOf "C" "f" .nil ∈ el.res.env.decls := by
    rw [(elaborated h).1, unit_decls]
    exact .tail _ (.head _)
  obtain ⟨m, assoc⟩ := bound _ rb (srcFun_declared.mpr ⟨mem, src⟩) _ _ _ _ _ (run [.val .bool] []) rfl site_calls
    (run_production rb _ _) (run_accepted _ _)
  exact run_unassociated rb (.inl (List.cons_ne_nil _ _)) m assoc

/-- **`BodiesBound diagramV4` fails** for the contract and its elaborated program. -/
theorem not_bodiesBound (h : Source.elaborate (Source.resolveUnit { pipeline } unit) = some el)
    (fixed : Roadmap.Fixed) :
    letI : FreshNames := productionNames
    ¬ BodiesBound diagramV4 (srcProgOf el fixed "C") comp :=
  fun bound => not_declaredBound h fixed fun d rb src =>
    bound d rb (srcFun_declared.mp src).2

end Bound

/-! ## (5) `BodiesBoundV3` does not ask about the run -/

/-- The two placement premises of `BodiesBoundV3`, at this body and run, fail when
the context or the names are nonempty. -/
theorem run_excluded {E : Source.Env} (rb : Source.RBody E) {Γ : Ctx} {names : List Var}
    (h : Γ ≠ [] ∨ names ≠ []) :
    ¬ ((run Γ names).Γ = (request (bodyAt rb) (run Γ names)).context.ctx ∧
      (run Γ names).output.names = (request (bodyAt rb) (run Γ names)).context.names) :=
  fun placed => h.elim (· placed.1) (· placed.2)

/-! ## (4) `Origin` holds, `Compilation.Names` never does -/

theorem accepted :
    letI : FreshNames := productionNames
    comp.Accepted := by
  refine ⟨fun bytes P h => ?_, fun bytes en h => nomatch h⟩
  cases h
  exact .nil

/-- The contract meets every premise of `Origin`. -/
theorem origin {pipeline : Roadmap.Pipeline} {el : Source.Elaborated}
    (h : Source.elaborate (Source.resolveUnit { pipeline } unit) = some el)
    (fixed : Roadmap.Fixed) :
    letI : FreshNames := productionNames
    Origin (srcProgOf el fixed "C") unit comp := by
  letI : FreshNames := productionNames
  have exposed : el.res.env.exposed "C" = [] := by
    apply List.isEmpty_iff.mp
    rw [(elaborated h).1]
    change ((Source.resolveUnit { pipeline := .legacy } unit).env.exposed "C").isEmpty = true
    decide +kernel
  refine ⟨⟨rfl, rfl, rfl, rfl, by decide⟩, ?_, fun _ => rfl, ?_, fun _ => rfl, fun _ h => nomatch h⟩
  · refine ⟨_, _, _, .nil, [], [], [partOf "f" .nil], rfl, .cons .nil,
      .contract (fun _ h => nomatch h), rfl, .nil, .cons .nil, .inl ⟨rfl, rfl⟩, ?_⟩
    intro p hp
    cases List.mem_singleton.mp hp
    exact .mk (List.mem_singleton.mpr rfl) ⟨rfl, rfl, rfl, rfl, .nil⟩
  · intro env F input hF
    simp only [comp, entryOf, Source.Glob.pickFn, hF, srcProgOf, exposed, List.find?_nil]

/-- A finite list of names misses one. -/
theorem exists_unused (names : List String) : ∃ x, x ∉ names := by
  have le : ∀ (l : List String), ∀ x ∈ l, x.length ≤ (l.map String.length).sum := by
    intro l
    induction l with
    | nil => exact fun _ h => nomatch h
    | cons y l ih =>
      intro x h
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih x h
        omega
  refine ⟨String.mk (List.replicate ((names.map String.length).sum + 1) 'a'), fun mem => ?_⟩
  have := le names _ mem
  simp only [String.length, List.length_replicate] at this
  omega

/-- **What blocks the refutation**: no compilation has a raw function for every
Source function of an elaborated program, whatever its unit and main contract. -/
theorem not_names {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String)
    (c : Compilation) : ¬ c.Names (srcProgOf el fixed main) := by
  intro names
  obtain ⟨x, unused⟩ := exists_unused (c.C.funs.map (·.1))
  obtain ⟨rb, src, _⟩ := srcFun_of h fixed main x (ps := .nil) rfl
  obtain ⟨fd, mem⟩ := names.1 _ rb src
  exact unused (List.mem_map_of_mem (f := (·.1)) mem)

/-- The v3 lift holds for every diagram, vacuously: its premise `Names` is never met. -/
theorem sessionLiftV3_vacuous [FreshNames] (D : Diagram) : SessionLiftV3 D :=
  fun _ _ _ fixed main c h _ names _ => (not_names h fixed main c names).elim

/-- The v4 lift holds for every diagram, vacuously. -/
theorem sessionLiftV4_vacuous [FreshNames] (D : Diagram) : SessionLiftV4 D :=
  sessionLiftV4_of D (sessionLiftV3_vacuous D)

/-- The goal's statement, vacuously. It is not refutable. -/
theorem sessionLiftV3DiagramV4_vacuous : Goals.sessionLiftV3DiagramV4 :=
  letI : FreshNames := productionNames
  sessionLiftV3_vacuous diagramV4

/-- The v4 goal's statement, vacuously. -/
theorem sessionLiftV4DiagramV4_vacuous : Goals.sessionLiftV4DiagramV4 :=
  letI : FreshNames := productionNames
  sessionLiftV4_vacuous diagramV4

/-! ## Names over the program's own declarations -/

/-- The contract meets `Names` over the program's declarations. -/
theorem declaredNames {pipeline : Roadmap.Pipeline} {el : Source.Elaborated}
    (h : Source.elaborate (Source.resolveUnit { pipeline } unit) = some el)
    (fixed : Roadmap.Fixed) : comp.Names (declared (srcProgOf el fixed "C")) := by
  have decls := unit_decls pipeline
  rw [← (elaborated h).1] at decls
  constructor
  · intro d rb src
    obtain ⟨mem, src⟩ := srcFun_declared.mp src
    rw [decls] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · cases src.2.1
    · cases List.mem_singleton.mp mem
      exact ⟨rawF, List.mem_singleton.mpr rfl⟩
  · intro f fd mem
    cases List.mem_singleton.mp mem
    obtain ⟨rb, src, _⟩ := srcFun_of h fixed "C" "f" (ps := .nil) rfl
    exact ⟨_, rb, srcFun_declared.mpr ⟨by rw [decls]; exact .tail _ (.head _), src⟩, rfl⟩

/-- Session parameters: any would do. -/
def fixed : Roadmap.Fixed := ⟨Roadmap.Evm.withKeccak, fun balance _ a => balance a, 1, 1⟩

/-- **The refutation over declared functions**: `SessionLiftV3 diagramV4` with its
premise `Names` read over the program's declarations is false, even with only the
binding of those functions as conclusion (`LiftV3` is dropped). -/
theorem not_declaredLiftV3 :
    letI : FreshNames := productionNames
    ¬ ∀ (u : Source.Syn .unit) (pipeline : Roadmap.Pipeline) (el : Source.Elaborated)
      (fixed : Roadmap.Fixed) (main : String) (c : Compilation),
      Source.elaborate (Source.resolveUnit { pipeline } u) = some el →
      Origin (srcProgOf el fixed main) u c → c.Names (declared (srcProgOf el fixed main)) →
      c.Accepted → BodiesBound diagramV4 (declared (srcProgOf el fixed main)) c := by
  letI : FreshNames := productionNames
  intro lift
  obtain ⟨el, h⟩ := elaborates .legacy
  exact not_declaredBound h fixed
    (lift unit .legacy el fixed "C" comp h (origin h fixed) (declaredNames h fixed) accepted)

/-- `BodiesBoundV3` fails for the contract at **every** diagram: `SrcFun` supplies
the undeclared `function f(bool)`, and its local has no slot in the empty context
of the aligned run of `f`. -/
theorem not_bodiesBoundV3 (D : Diagram) {pipeline : Roadmap.Pipeline} {el : Source.Elaborated}
    (h : Source.elaborate (Source.resolveUnit { pipeline } unit) = some el)
    (fixed : Roadmap.Fixed) :
    letI : FreshNames := productionNames
    ¬ BodiesBoundV3 D (srcProgOf el fixed "C") comp := by
  letI : FreshNames := productionNames
  intro bound
  obtain ⟨rb, src, hl⟩ := srcFun_of h fixed "C" "f"
    (ps := .cons (.param (.elem .bool) none none) .nil) (τs := [.bool]) rfl
  obtain ⟨m, _⟩ := bound _ rb src _ _ _ _ _ (run [] []) rfl site_calls rfl rfl rfl
    (run_production rb _ _) (run_accepted _ _)
  have m : ContextMap rb.locals [] := m
  revert m hl
  cases rb.locals with
  | nil => exact fun hl => nomatch hl
  | cons τ Γ => exact fun _ m => nomatch (m.slot .here).2

/-! ## Axiom pins -/

/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding.not_bodiesBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_bodiesBound
/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding.run_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_excluded
/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms origin
/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding.sessionLiftV3DiagramV4_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sessionLiftV3DiagramV4_vacuous
/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding.sessionLiftV4DiagramV4_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sessionLiftV4DiagramV4_vacuous
/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding.not_declaredLiftV3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_declaredLiftV3
/-- info: 'Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding.not_bodiesBoundV3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_bodiesBoundV3

end Solidity.Correctness.Lowering.Sim.SessionLiftV4.WideBinding
