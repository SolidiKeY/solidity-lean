import Solidity.Goals.LoweringSessionV2
import Solidity.Lowering.P9.InferenceCuts
import Solidity.Syntax.Elab.ValuesV2
import Solidity.Tools.RefuteFirst.Session

/-! # The premises of `SessionLiftV4`: one cannot be met, the others can

**`Compilation.Names` holds for no elaborated program** (`names_refuted`). `Source.progOf` gives a
body to every declaration that types, in the unit or not (`body_undeclared`), and `SrcFun` does not
ask `d ∈ E.decls`, so `Names` asks a finite raw contract for a function of every name. Hence
`SessionLiftV3` and `SessionLiftV4` hold vacuously for every diagram, and so does the goal
`sessionLiftV4DiagramV4` as stated (`goal_vacuous`). This is a defect of the premise, not evidence
that lowering refines Source.

With `Names` read over the unit's declarations (`DeclaredNames`, local to this file), every premise
holds (`Meets`) for (1) `contract C {}`; (2) the same with `uint256 x;`; (3) also with `f`, empty or
`x = 1;`: internal, outright; public, from the raw elaboration of the entry `f();` (`RawEntry`, a
hypothesis; `#guard`s run `rawEntryCheck`). `elabKernelTotalV2` alone does not state enough for
`RawEntry`: every call of `f` runs the `partial` `calldataCheck`, for which it has no equation.

(4) Variants fail at one clause of `Origin` (`FailsOnlyAt`): `plain`, `spelled`, `entries`; and
`deploys`, `enters` from a refusal of the raw elaborator, a hypothesis. `ctorArgs` takes `deploys`
with it; alone it needs a constructor call with arguments (`ctorArgs_alone`). No variant has a
nonempty `inits` or a repeated function name, the other parts of `plain`.
(5) For (2), `BodiesBoundV3` holds, so the conclusion is `LiftV3` (`conclusion_iff`), not proved. -/

namespace Solidity.Examples.NonVacuity.SessionOrigin

open Solidity.Goals.Shrink.Lowering
open Solidity.Correctness.Lowering.Total Solidity.Lowering.P9.InferenceCuts
open Solidity.Source (Syn SrcProg)
open Solidity.Backend.AbiWorld.PublicCompilerTotal (ProgOk)

local instance : FreshNames := productionNames

/-! ## No elaborated program meets `Names` -/

/-- `function n() {}` in the scope `main`. No unit needs to declare it. -/
def undeclared (main n : String) : Source.Decl :=
  ⟨.function, n, some main, false,
    .function (.ident n) .nil none none .nil false none .nil (.some (.block .nil))⟩

/-- `Source.progOf` gives a body to every declaration that types, declared or not. -/
theorem body_undeclared (E : Source.Env) (main n : String) :
    ((Source.progOf E).body (undeclared main n)).isSome = true := by
  simp only [Source.progOf, Option.isSome_map]
  exact body_some E _ _ rfl rfl
    (by rw [show (undeclared main n).modInvs = .nil from rfl, Source.Syn.invList])
/-- The program of an elaboration is `progOf` at the resolution. -/
theorem srcProgOf_ind {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String)
    {motive : ∀ {E : Source.Env}, SrcProg E → Prop}
    (base : motive (⟨Source.progOf r.env, r.pipeline, fixed, main⟩ : SrcProg r.env)) :
    motive (srcProgOf el fixed main) := by
  obtain ⟨rfl, same⟩ := Lowering.P9.elaborate_program h
  unfold srcProgOf; rw [eq_of_heq same]; exact base

/-- **No compilation meets `Names` for an elaborated program.** -/
theorem names_refuted {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String) (c : Compilation) :
    ¬ c.Names (srcProgOf el fixed main) := by
  refine srcProgOf_ind h fixed main (motive := fun P => ¬ c.Names P) fun names => ?_
  obtain ⟨rb, body⟩ := Option.isSome_iff_exists.mp (body_undeclared r.env main
    (FreshNames.name "se" (ValuesV2.nextIndex (c.C.funs.map Prod.fst) 0)))
  obtain ⟨fd, mem⟩ := names.1 _ rb ⟨body, rfl, rfl⟩
  exact ValuesV2.spelling_not_mem _ 0 "se" (by decide) (List.mem_map_of_mem (f := Prod.fst) mem)
theorem sessionLiftV3_vacuous (D : Diagram) : SessionLiftV3 D :=
  fun _ _ _ fixed main c h _ names _ => (names_refuted h fixed main c names).elim
theorem sessionLiftV4_vacuous (D : Diagram) : SessionLiftV4 D :=
  sessionLiftV4_of D (sessionLiftV3_vacuous D)
/-- The goal holds, vacuously. This does not close it. -/
theorem goal_vacuous : Goals.sessionLiftV4DiagramV4 := sessionLiftV4_vacuous _
/-- `Names` over the declarations of the unit only. -/
def DeclaredNames {E : Source.Env} (c : Compilation) (P : SrcProg E) : Prop :=
  (∀ d rb, d ∈ E.decls → SrcFun P d rb → ∃ fd, (d.name, fd) ∈ c.C.funs) ∧
  ∀ f fd, (f, fd) ∈ c.C.funs → ∃ d rb, d ∈ E.decls ∧ SrcFun P d rb ∧ d.name = f

/-! ## Units and compilations -/
def list {c : Source.Cat} : List (Syn c) → Syn (.list c)
  | [] => .nil
  | x :: xs => .cons x (list xs)
theorem items_list {c : Source.Cat} : (l : List (Syn c)) → Items (list l) l
  | [] => .nil
  | _ :: l => .cons (items_list l)
/-- `contract C { … }`. -/
def unitOf (parts : List (Syn (.part false))) : Syn .unit :=
  .unit (.cons (.contract false "C" .none .nil (list parts)) .nil)
/-- `uint256 x;`. -/
def varX : Syn (.part false) := .stateVar (.elem Decode.uintElem) none none none false "x" .none
/-- `function f() vis { … }`. -/
def funF (vis : Source.Visibility) (body : Syn (.list (.item .body))) : Syn (.part false) :=
  .function (.ident "f") .nil (some vis) none .nil false none .nil (.some (.block body))
/-- `constructor() { … }`. -/
def ctorF (body : Syn (.list (.item .body))) : Syn (.part false) :=
  .constructor .nil .nil false none (.block body)
/-- The Source program of a unit that elaborates, with main contract `C`. -/
def prog (pipeline : Roadmap.Pipeline) (fixed : Roadmap.Fixed) (u : Syn .unit) : SrcProg u.env :=
  ⟨Source.progOf u.env, pipeline, fixed, "C"⟩
/-- An environment and a frame for the dispatch: only the frame's contract is read. -/
def env₀ : Roadmap.SessionEnv := Tools.RefuteFirst.Session.environment []
def frame₀ (main : String) : Source.Fr :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, false, main, true, 0, []⟩
/-- The compilation of `C` whose entries are the Source dispatch of `P`. -/
def compOf {E : Source.Env} (P : SrcProg E) (C : Contract) : Compilation :=
  ⟨C, fun _ => some [], entryOf P C env₀ (frame₀ P.main)⟩
/-- The entry stub `f();` elaborates, to a program of the accepted fragment. -/
def RawEntry (C : Contract) (f : String) : Prop :=
  ∃ Γ P, topBlock C [.call (.name f) []] = .ok ⟨Γ, P⟩ ∧ ProgOk [] P
/-- `RawEntry`, where the raw elaborator runs: `okProg` returns a proof of `ProgOk`. -/
def rawEntryCheck (C : Contract) (f : String) : Bool :=
  match topBlock C [.call (.name f) []] with
  | .ok ⟨_, P⟩ => (Tools.RefuteFirst.Session.okProg [] P).isSome
  | .error _ => false

theorem entry_compOf {E : Source.Env} {P : SrcProg E} {C : Contract}
    (raw : ∀ d ∈ E.exposed P.main, RawEntry C d.name)
    {input : Roadmap.Bytes} {s : Stub C} (h : (compOf P C).entries input = some s) :
    ∃ en, (compOf P C).entry input = some en ∧ ProgOk [] en.body := by
  have hs := h
  simp only [compOf, entryOf] at hs
  split at hs
  · rename_i d pick _
    cases hs
    obtain ⟨Γ, B, ran, ok⟩ := raw d (List.mem_of_find?_eq_some pick)
    refine ⟨⟨Γ, B, fun _ => .ok [], d.fnMut == some .payable⟩, ?_, ok⟩
    simp only [Compilation.entry, h, Option.bind_some]
    erw [ran]
    rfl
  · cases hs
theorem ctorProg_nil {c : Compilation} (args : ∀ bytes, c.ctorArgs bytes = some [])
    (ctor : c.C.ctor = none) (inits : c.C.inits = []) (bytes : Roadmap.Bytes) :
    c.ctorProg bytes = some .nil := by
  simp only [Compilation.ctorProg, args, Option.bind_some, ctor, inits]; rfl

/-! ## Elaboration -/

/-- A unit of one contract without constructor elaborates once its bodies type. -/
theorem elaborates_of (E : Source.Env)
    (bodies : (E.decls.all fun d => !d.hasBody || (d.frame? E).any fun f =>
      (Source.ItemsD.infer (f.ctx E d.scope) f.locals f.body).isSome &&
        d.modInvs matches .nil) = true)
    (inits : (E.decls.all fun d => d.init?.isNone) = true) (contracts : E.contracts = ["C"])
    (bases : E.inheritOf "C" = .nil) (ctor : E.ctorDecl "C" = none) :
    Source.elaborates E = true := by
  simp only [Source.elaborates, contracts, List.all_cons, List.all_nil, Bool.and_true,
    base_some E "C" (by rw [bases, Source.Syn.inheritList]) ctor,
    Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun d mem => ?_, fun d mem => by rw [List.all_eq_true.mp inits d mem]; rfl⟩
  have body := List.all_eq_true.mp bodies d mem
  cases h : d.hasBody with
  | false => rfl
  | true =>
    simp only [h, Bool.not_true, Bool.false_or, Option.any_eq_true, Bool.and_eq_true] at body
    obtain ⟨f, frame, typed, mods⟩ := body
    have none : d.modInvs = .nil := by split at mods <;> first | assumption | cases mods
    rw [body_some E d f frame typed (by rw [none, Source.Syn.invList])]
    rfl
theorem elaborate_isSome {u : Syn .unit} (h : Source.elaborates u.env = true)
    (pipeline : Roadmap.Pipeline) :
    (Source.elaborate (Source.resolveUnit { pipeline } u)).isSome = true := by
  unfold Source.elaborate
  rw [if_pos (show Source.elaborates (Source.resolveUnit _ _).env = true from h)]; rfl

/-! ## The clauses of `Origin` -/
inductive Clause | plain | spelled | ctorArgs | entries | deploys | enters
/-- The field of `Origin` of that name. -/
def Clause.Holds {E : Source.Env} (P : SrcProg E) (u : Syn .unit) (c : Compilation) :
    Clause → Prop
  | .plain => c.C.transientRoots = [] ∧ c.C.enums = [] ∧ c.C.widths = [] ∧ c.C.inits = [] ∧
      (c.C.funs.map Prod.fst).Nodup
  | .spelled => ∃ tops ts parts vars vs ctors fns, u = .unit tops ∧ Items tops ts ∧
      MainContract P.main parts ts ∧ Decode.stateVars c.C.vars = some vars ∧ Items vars vs ∧
      Items parts (vs ++ ctors ++ fns) ∧
      (ctors = [] ∧ c.C.ctor = none ∨ ∃ p, ctors = [p] ∧ CtorSpelled c.C p) ∧
      ∀ p ∈ fns, FunSpelled c.C p
  | .ctorArgs => ∀ bytes, c.ctorArgs bytes = some []
  | .entries => ∀ env (F : Source.Fr) input, F.contract = P.main →
      c.entries input = entryOf P c.C env F input
  | .deploys => ∀ bytes, (c.ctorProg bytes).isSome
  | .enters => ∀ bytes, (c.entries bytes).isSome → (c.entry bytes).isSome
theorem origin_iff {E : Source.Env} {P : SrcProg E} {u : Syn .unit} {c : Compilation} :
    Origin P u c ↔ ∀ k : Clause, k.Holds P u c :=
  ⟨fun o => fun
      | .plain => o.plain | .spelled => o.spelled | .ctorArgs => o.ctorArgs
      | .entries => o.entries | .deploys => o.deploys | .enters => o.enters,
    fun h => ⟨h .plain, h .spelled, h .ctorArgs, h .entries, h .deploys, h .enters⟩⟩
/-- For the program of the unit `u` with main contract `C`, and the compilation `c`, the clause `k`
fails and every other clause holds. That `u` elaborates is not part of it. -/
def FailsOnlyAt (u : Syn .unit) (c : SrcProg u.env → Compilation) (k : Clause) : Prop :=
  ∀ pipeline fixed, let P := prog pipeline fixed u
    ¬ k.Holds P u (c P) ∧ ∀ j, j ≠ k → j.Holds P u (c P)
theorem spelled_of {E : Source.Env} {P : SrcProg E} (main : P.main = "C") {c : Compilation}
    {vs ctors fns : List (Syn (.part false))} (vars : Decode.stateVars c.C.vars = some (list vs))
    (ctor : ctors = [] ∧ c.C.ctor = none ∨ ∃ p, ctors = [p] ∧ CtorSpelled c.C p)
    (funs : ∀ p ∈ fns, FunSpelled c.C p) :
    Clause.spelled.Holds P (unitOf (vs ++ ctors ++ fns)) c :=
  ⟨_, _, _, _, vs, ctors, fns, rfl, .cons .nil, main ▸ .contract fun _ h => (nomatch h), vars,
    items_list vs, items_list _, ctor, funs⟩

/-- A clause at `compOf`: `ctorArgs` and `entries` hold outright. -/
theorem holds_compOf {E : Source.Env} {P : SrcProg E} {u : Syn .unit} {C : Contract} (k : Clause)
    (plain : k = .plain → Clause.plain.Holds P u (compOf P C))
    (spelled : k = .spelled → Clause.spelled.Holds P u (compOf P C))
    (deploys : k = .deploys → Clause.deploys.Holds P u (compOf P C))
    (raw : k = .enters → ∀ d ∈ E.exposed P.main, RawEntry C d.name) :
    k.Holds P u (compOf P C) :=
  match k with
  | .plain => plain rfl
  | .spelled => spelled rfl
  | .ctorArgs => fun _ => rfl
  | .entries => fun env F input h => by
      simp only [compOf, entryOf, Source.Glob.pickFn, h, frame₀]; rfl
  | .deploys => deploys rfl
  | .enters => fun bytes h => by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨en, he, _⟩ := entry_compOf (raw rfl) hs
      rw [he]; rfl

/-! ## Programs that meet every premise, with `DeclaredNames` for `Names` -/

/-- The unit elaborates, and its program with main contract `C` meets the premises
of `SessionLiftV4` with the compilation of `C`, with `DeclaredNames` for `Names`. -/
def Meets (u : Syn .unit) (C : Contract) : Prop :=
  ∀ pipeline : Roadmap.Pipeline,
    (Source.elaborate (Source.resolveUnit { pipeline } u)).isSome = true ∧
    ∀ el, Source.elaborate (Source.resolveUnit { pipeline } u) = some el →
      ∀ fixed : Roadmap.Fixed, let P := srcProgOf el fixed "C"
        Origin P u (compOf P C) ∧ DeclaredNames (compOf P C) P ∧ (compOf P C).Accepted
theorem meets_of {parts vs fns : List (Syn (.part false))} {C : Contract}
    (split : parts = vs ++ [] ++ fns)
    (elaborates : Source.elaborates (unitOf parts).env = true)
    (plain : C.transientRoots = [] ∧ C.enums = [] ∧ C.widths = [] ∧ C.inits = [] ∧
      (C.funs.map Prod.fst).Nodup) (ctor : C.ctor = none)
    (vars : Decode.stateVars C.vars = some (list vs)) (funs : ∀ p ∈ fns, FunSpelled C p)
    (raw : ∀ d ∈ (unitOf parts).env.exposed "C", RawEntry C d.name)
    (declared : ((unitOf parts).env.decls.all fun d =>
      d.kind != .function || C.funs.any (·.1 == d.name)) = true)
    (compiled : (C.funs.all fun f => (unitOf parts).env.decls.any fun d => d.hasBody &&
      d.kind == .function && d.scope == some "C" && d.name == f.1) = true) :
    Meets (unitOf parts) C := by
  refine fun pipeline => ⟨elaborate_isSome elaborates pipeline,
    fun el h fixed => srcProgOf_ind h fixed "C" (motive := fun P => Origin P _ (compOf P C) ∧
      DeclaredNames (compOf P C) P ∧ (compOf P C).Accepted) ?_⟩
  have deploy := fun bytes => ctorProg_nil (c := compOf (prog pipeline fixed (unitOf parts)) C)
    (fun _ => rfl) ctor plain.2.2.2.1 bytes
  refine ⟨origin_iff.mpr fun k => holds_compOf k (fun _ => plain)
    (fun _ => split ▸ spelled_of rfl vars (.inl ⟨rfl, ctor⟩) funs)
    (fun _ bytes => (deploy bytes) ▸ rfl) (fun _ => raw),
    ⟨fun d rb mem src => ?_, fun f fd mem => ?_⟩, fun bytes B h => ?_, fun bytes en h => ?_⟩
  · have named := List.all_eq_true.mp declared d mem
    rw [src.2.1] at named
    obtain ⟨⟨_, fd⟩, mem, name⟩ := List.any_eq_true.mp named
    exact ⟨fd, beq_iff_eq.mp name ▸ mem⟩
  · obtain ⟨d, hd, spec⟩ := List.any_eq_true.mp (List.all_eq_true.mp compiled _ mem)
    simp only [Bool.and_eq_true, beq_iff_eq] at spec
    obtain ⟨⟨⟨body, kind⟩, scope⟩, name⟩ := spec
    obtain ⟨rb, hb, _⟩ :=
      Lowering.P9.accepted_body _ (elaborate_isSome elaborates pipeline) d hd body
    exact ⟨d, rb, hd, ⟨hb, kind, scope⟩, name⟩
  · cases (deploy bytes).symm.trans h; exact .nil
  · obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨en', he, ok⟩ := entry_compOf raw hs
    cases he.symm.trans h; exact ok
/-- `contract C {}`. -/
def empty : Contract := { vars := [] }
/-- `contract C { uint256 x; }`. -/
def state : Contract := { vars := [("x", .prim .uint)] }
def rawFun (body : List RawStmt) : FunDecl := { params := [], body }
/-- `contract C { uint256 x; function f() { body } }`. -/
def withF (body : List RawStmt) : Contract := { state with funs := [("f", rawFun body)] }
/-- `x = 1;` -/
def rawSet : List RawStmt := [.assign (.name "x") (.num 1)]
def set : Syn (.list (.item .body)) :=
  .cons (.stmtItem (.simpleStmt (.exprStmt (.assign .assign (.ident "x") (Decode.num 1))))) .nil
theorem set_spelled : Spells.ItemsT Decode.tables1 .body rawSet set :=
  .stmt (.simple (.assign (.name "x") (.num 1))) .nil
/-- **(1)** `contract C {}`. -/
theorem meets_empty : Meets (unitOf []) empty :=
  meets_of (vs := []) (fns := []) rfl (elaborates_of _ rfl rfl rfl rfl rfl)
    ⟨rfl, rfl, rfl, rfl, .nil⟩ rfl rfl (List.forall_mem_nil _) (List.forall_mem_nil _) rfl rfl

/-- **(2)** `contract C { uint256 x; }`. -/
theorem meets_state : Meets (unitOf [varX]) state :=
  meets_of (vs := [varX]) (fns := []) rfl (elaborates_of _ rfl rfl rfl rfl rfl)
    ⟨rfl, rfl, rfl, rfl, .nil⟩ rfl rfl (List.forall_mem_nil _)
    (List.forall_mem_nil _) rfl rfl

variable {vis : Source.Visibility} {raw : List RawStmt} {body : Syn (.list (.item .body))}

def declF (body : Syn (.list (.item .body))) : Source.Decl :=
  ⟨.function, "f", some "C", false, funF .pub body⟩
theorem exposed_pub : (unitOf [varX, funF .pub body]).env.exposed "C" = [declF body] := rfl
theorem withF_spelled (h : Spells.ItemsT Decode.tables1 .body raw body) :
    FunSpelled (withF raw) (funF vis body) :=
  .mk (List.mem_singleton.mpr rfl) ⟨rfl, rfl, rfl, rfl, h⟩
theorem meets_fun (elaborates : Source.elaborates (unitOf [varX, funF vis body]).env = true)
    (spelled : Spells.ItemsT Decode.tables1 .body raw body)
    (entry : ∀ d ∈ (unitOf [varX, funF vis body]).env.exposed "C",
      RawEntry (withF raw) d.name) : Meets (unitOf [varX, funF vis body]) (withF raw) :=
  meets_of (vs := [varX]) (fns := [funF vis body]) rfl elaborates
    ⟨rfl, rfl, rfl, rfl, List.pairwise_singleton _ _⟩ rfl rfl
    (List.forall_mem_singleton.mpr (withF_spelled spelled)) entry rfl rfl
/-- **(3)** `function f() internal {}`: no entry, so nothing raw is elaborated. -/
theorem meets_internal_nil : Meets (unitOf [varX, funF .internal .nil]) (withF []) :=
  meets_fun (elaborates_of _ rfl rfl rfl rfl rfl) .nil (List.forall_mem_nil _)
/-- **(3)** `function f() internal { x = 1; }`. -/
theorem meets_internal_set : Meets (unitOf [varX, funF .internal set]) (withF rawSet) :=
  meets_fun (elaborates_of _ rfl rfl rfl rfl rfl) set_spelled (List.forall_mem_nil _)
/-- **(3)** `function f() public {}`, from the raw elaboration of its entry. -/
theorem meets_public_nil (entry : RawEntry (withF []) "f") :
    Meets (unitOf [varX, funF .pub .nil]) (withF []) :=
  meets_fun (elaborates_of _ rfl rfl rfl rfl rfl) .nil
    (exposed_pub ▸ List.forall_mem_singleton.mpr entry)
/-- **(3)** `function f() public { x = 1; }`, from the raw elaboration of its entry. -/
theorem meets_public_set (entry : RawEntry (withF rawSet) "f") :
    Meets (unitOf [varX, funF .pub set]) (withF rawSet) :=
  meets_fun (elaborates_of _ rfl rfl rfl rfl rfl) set_spelled
    (exposed_pub ▸ List.forall_mem_singleton.mpr entry)
#guard rawEntryCheck (withF []) "f"
#guard rawEntryCheck (withF rawSet) "f"

/-! ## Variants that fail at one clause -/
/-- `plain`: a transient root, an enum, a narrow width. -/
theorem fails_plain :
    FailsOnlyAt (unitOf [varX]) (compOf · { state with transientRoots := ["x"] }) .plain ∧
    FailsOnlyAt (unitOf [varX]) (compOf · { state with enums := [("E", ["A"])] }) .plain ∧
    FailsOnlyAt (unitOf [varX]) (compOf · { state with widths := [("x", 8)] }) .plain := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine fun pipeline fixed => ⟨?_, fun k hk => holds_compOf k (fun h => (hk h).elim)
      (fun _ => spelled_of (vs := [varX]) (ctors := []) (fns := []) rfl rfl (.inl ⟨rfl, rfl⟩)
        (List.forall_mem_nil _)) (fun _ _ => rfl) (fun _ => List.forall_mem_nil _)⟩
  · exact fun h => nomatch h.1
  · exact fun h => nomatch h.2.1
  · exact fun h => nomatch h.2.2.1
/-- `spelled`: the raw contract lacks the unit's state variable. -/
theorem fails_spelled : FailsOnlyAt (unitOf [varX]) (compOf · empty) .spelled := by
  refine fun pipeline fixed => ⟨?_, fun k hk => holds_compOf k (fun _ => ⟨rfl, rfl, rfl, rfl, .nil⟩)
    (fun h => (hk h).elim) (fun _ _ => rfl) (fun _ => List.forall_mem_nil _)⟩
  rintro ⟨_, _, _, _, vs, ctors, fns, unit, tops, contract, vars, vsItems, items, ctor, funs⟩
  cases unit; cases tops with | cons tops =>
  cases tops; cases contract with | contract =>
  cases vars; cases vsItems
  rcases ctor with ⟨rfl, _⟩ | ⟨_, _, ⟨none, _⟩⟩
  · cases items with | cons rest => cases rest; cases funs _ List.mem_cons_self
  · cases none
/-- `ctorArgs`: no arguments for a deployment. Its program is then missing, so
`deploys` fails too, and only these two do. -/
theorem fails_ctorArgs (pipeline : Roadmap.Pipeline) (fixed : Roadmap.Fixed) (k : Clause) :
    let P := prog pipeline fixed (unitOf [])
    k.Holds P (unitOf []) { compOf P empty with ctorArgs := fun _ => none } ↔
      k ≠ .ctorArgs ∧ k ≠ .deploys := by
  refine ⟨fun h => ⟨fun e => (by subst e; cases h []), fun e => (by subst e; cases h [])⟩,
    fun ⟨args, deploys⟩ => ?_⟩
  · have holds := holds_compOf (P := prog pipeline fixed (unitOf [])) (u := unitOf [])
      (C := empty) k (fun _ => ⟨rfl, rfl, rfl, rfl, .nil⟩)
      (fun _ => spelled_of (vs := []) (ctors := []) (fns := []) rfl rfl (.inl ⟨rfl, rfl⟩)
        (List.forall_mem_nil _))
      (fun h => (deploys h).elim) (fun _ => List.forall_mem_nil _)
    cases k with
    | ctorArgs => exact (args rfl).elim
    | deploys => exact (deploys rfl).elim
    | plain | spelled | entries | enters => exact holds
/-- A deployment with a constructor or arguments runs the raw elaborator. -/
theorem ctorProg_ran {c : Compilation} {bytes : Roadmap.Bytes} {args : List RawExpr}
    (ha : c.ctorArgs bytes = some args) (full : (c.C.ctor.isNone && args.isEmpty) = false)
    (h : (c.ctorProg bytes).isSome) :
    ∃ B, topBlock c.C [.call (.name "constructor") args] = .ok ⟨[], B⟩ := by
  have full : (c.C.ctor.isNone && c.C.inits.isEmpty && args.isEmpty) = false := by
    rw [Bool.and_right_comm, full, Bool.false_and]
  simp only [Compilation.ctorProg, ha, Option.bind_some, full, Bool.false_eq_true, if_false] at h
  split at h <;> first | exact ⟨_, by assumption⟩ | cases h
/-- Where `deploys` holds, `ctorArgs` fails only if the raw elaborator accepts a
constructor call with arguments. -/
theorem ctorArgs_alone {E : Source.Env} {P : SrcProg E} {u : Syn .unit} {c : Compilation}
    (fails : ¬ Clause.ctorArgs.Holds P u c) (deploys : Clause.deploys.Holds P u c) :
    ∃ args B, args ≠ [] ∧ topBlock c.C [.call (.name "constructor") args] = .ok ⟨[], B⟩ := by
  obtain ⟨bytes, h⟩ := Classical.not_forall.mp fails
  cases ha : c.ctorArgs bytes with
  | none => have d := deploys bytes; rw [Compilation.ctorProg, ha] at d; cases d
  | some args =>
    cases args with
    | nil => exact (h ha).elim
    | cons a l =>
      obtain ⟨B, hB⟩ := ctorProg_ran ha (Bool.and_false _) (deploys bytes)
      exact ⟨_ :: _, B, nofun, hB⟩
theorem dispatch_body {E : Source.Env} (G : Source.Glob E) (main : String) {d : Source.Decl}
    (h : (G.prog.body d).isSome = true) : (G.prog.body (G.dispatchFn main d)).isSome = true := by
  unfold Source.Glob.dispatchFn
  split <;> try exact h
  dsimp only
  split <;> try exact h
  cases hs : List.findSome? _ _ with
  | none => exact h
  | some d' =>
    obtain ⟨_, _, found⟩ := List.exists_of_findSome?_eq_some hs
    exact List.find?_some (p := fun d' => (G.prog.body d').isSome) found
/-- The Source dispatch selects the public `f`, so `f` has an entry. -/
theorem dispatches_f (pipeline : Roadmap.Pipeline) (fixed : Roadmap.Fixed) (C : Contract)
    (h : Source.elaborates (unitOf [varX, funF .pub body]).env = true) :
    ∃ input s, (compOf (prog pipeline fixed (unitOf [varX, funF .pub body])) C).entries input =
      some s ∧ s.fn = "f" ∧ s.args = [] := by
  let E := (unitOf [varX, funF .pub body]).env
  let G := (prog pipeline fixed (unitOf [varX, funF .pub body])).glob env₀
  let input := G.selector (Source.sigOf E.layout "f" [])
  have len : input.length = 4 := by
    simp only [input, Source.Glob.selector, List.length_take, Source.wordBytes_length]; rfl
  have pick : G.pickFn (frame₀ "C") input = some (declF body) := by
    show (E.exposed "C").find? _ = _
    rw [show E.exposed "C" = _ from exposed_pub, List.find?_cons_of_pos]
    rw [show (declF body).fnSig E = some ([], []) from rfl]
    simp only [Bool.and_eq_true, beq_iff_eq]
    obtain ⟨b, hb, _⟩ := Lowering.P9.accepted_body _ (elaborate_isSome h pipeline)
      (declF body) (.tail _ (.tail _ (.head _))) rfl
    exact ⟨dispatch_body G "C" (Option.isSome_of_eq_some hb),
      (List.take_of_length_le (Nat.le_of_eq len)).symm⟩
  have ne : input.isEmpty = false := by
    cases hi : input with | nil => rw [hi] at len; cases len | cons => rfl
  refine ⟨input, ⟨"f", [], fun _ _ => .ok [], false⟩, ?_, rfl, rfl⟩
  show entryOf _ C env₀ (frame₀ "C") input = _
  unfold entryOf
  rw [show Source.Glob.pickFn _ _ _ = _ from pick, ne]
  rfl
/-- `entries`: the public function has no entry. -/
theorem fails_entries : FailsOnlyAt (unitOf [varX, funF .pub .nil])
    (fun P => { compOf P (withF []) with entries := fun _ => none }) .entries := by
  refine fun pipeline fixed => ⟨fun h => ?_, fun
    | .plain, _ => ⟨rfl, rfl, rfl, rfl, List.pairwise_singleton _ _⟩
    | .spelled, _ => spelled_of (vs := [varX]) (ctors := []) (fns := [funF .pub .nil]) rfl rfl
        (.inl ⟨rfl, rfl⟩) (List.forall_mem_singleton.mpr (withF_spelled .nil))
    | .ctorArgs, _ => fun _ => rfl
    | .entries, hk => (hk rfl).elim
    | .deploys, _ => fun _ => rfl
    | .enters, _ => nofun⟩
  obtain ⟨input, s, hs, _⟩ := dispatches_f pipeline fixed (withF [])
    (body := .nil) (elaborates_of _ rfl rfl rfl rfl rfl)
  cases (h env₀ (frame₀ "C") input rfl).trans hs
/-- `unchecked { return; } x = 1;`: Source accepts it, and raw elaboration refuses it. -/
def rawRefused : List RawStmt := .unchecked [.ret none] :: rawSet
def refused : Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.returnStmt .none)) .nil))) set
theorem refused_spelled : Spells.ItemsT Decode.tables1 .body rawRefused refused :=
  .unchecked (.stmt .retNone .nil) set_spelled
/-- `enters`: the entry `f();` does not elaborate. -/
theorem fails_enters
    (refuses : ∀ B, topBlock (withF rawRefused) [.call (.name "f") []] ≠ .ok B) :
    FailsOnlyAt (unitOf [varX, funF .pub refused]) (compOf · (withF rawRefused)) .enters := by
  refine fun pipeline fixed => ⟨fun h => ?_, fun k hk => holds_compOf k
    (fun _ => ⟨rfl, rfl, rfl, rfl, List.pairwise_singleton _ _⟩)
    (fun _ => spelled_of (vs := [varX]) (ctors := []) (fns := [funF .pub refused]) rfl rfl
      (.inl ⟨rfl, rfl⟩) (List.forall_mem_singleton.mpr (withF_spelled refused_spelled)))
    (fun _ _ => rfl) (fun h => (hk h).elim)⟩
  obtain ⟨input, s, hs, fn, args⟩ := dispatches_f pipeline fixed (withF rawRefused)
    (body := refused) (elaborates_of _ rfl rfl rfl rfl rfl)
  obtain ⟨en, he⟩ := Option.isSome_iff_exists.mp (h input (by rw [hs]; rfl))
  obtain ⟨s', hs', ran⟩ := Option.bind_eq_some_iff.mp he
  cases hs.symm.trans hs'
  rw [fn, args] at ran
  split at ran <;> first | exact refuses _ (by assumption) | cases ran
/-- `contract C { uint256 x; constructor() { … } }`, with the refused body. -/
def withCtor : Contract := { state with ctor := some (rawFun rawRefused) }
/-- `deploys`: the deployment `constructor();` does not elaborate. -/
theorem fails_deploys
    (refuses : ∀ B, topBlock withCtor [.call (.name "constructor") []] ≠ .ok B) :
    FailsOnlyAt (unitOf [varX, ctorF refused]) (compOf · withCtor) .deploys := by
  refine fun pipeline fixed => ⟨fun h => ?_, fun k hk => holds_compOf k
    (fun _ => ⟨rfl, rfl, rfl, rfl, .nil⟩)
    (fun _ => spelled_of (vs := [varX]) (ctors := [ctorF refused]) (fns := []) rfl rfl
      (.inr ⟨_, rfl, .mk (fd := rawFun rawRefused) rfl ⟨rfl, rfl, rfl, rfl, refused_spelled⟩⟩)
      (List.forall_mem_nil _)) (fun h => (hk h).elim) (fun _ => List.forall_mem_nil _)⟩
  exact (ctorProg_ran rfl rfl (h [])).elim fun B hB => refuses _ hB
#guard (topBlock (withF rawRefused) [.call (.name "f") []]).toOption.isNone
#guard Source.elaborates (unitOf [varX, ctorF refused]).env
#guard (topBlock withCtor [.call (.name "constructor") []]).toOption.isNone
#guard (topBlock empty [.call (.name "constructor") [.num 1]]).toOption.isNone

/-! ## The conclusion for `contract C { uint256 x; }` -/

/-- **(5)** The conclusion of `SessionLiftV4 D` for the program of (2) is its second half: the
first, `BodiesBoundV3`, holds for a contract without functions, which no site calls. -/
theorem conclusion_iff (D : Diagram) (P : SrcProg (unitOf [varX]).env) :
    BodiesBoundV3 D P (compOf P state) ∧ LiftV3 D P (compOf P state) ↔
      LiftV3 D P (compOf P state) := by
  refine ⟨And.right, .intro fun d rb _ raw slots scope before site u _ calls => ?_⟩
  cases site <;> cases calls

open Lean Elab Command in
run_elab do
  for target in [``goal_vacuous, ``sessionLiftV3_vacuous, ``meets_empty, ``meets_state,
      ``meets_internal_nil, ``meets_internal_set, ``meets_public_nil, ``meets_public_set,
      ``fails_plain, ``fails_spelled, ``fails_ctorArgs, ``ctorArgs_alone,
      ``fails_entries, ``fails_deploys, ``fails_enters, ``conclusion_iff] do
    let dependencies ← collectAxioms target
    unless dependencies.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.NonVacuity.SessionOrigin
