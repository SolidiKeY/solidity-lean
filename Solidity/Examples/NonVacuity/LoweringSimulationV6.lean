import Solidity.Goals.LoweringSessionV2
import Solidity.Correctness.Lowering.Sim.Coverage.BooleanStatements
import Solidity.Lowering.P9.InferenceCuts
import Solidity.Lowering.P9.ElaborationAdmission
import Solidity.Correctness.Lowering.Loops.Identity

/-!
# Non-vacuity of `loweringBySimulationV6`: the session lift is vacuous, the run premises are met

`Solidity.Goals.loweringBySimulationV6` is neither proved nor restated here.
* **`Names` cannot be met** (`not_names`). `Compilation.Names` ranges over every declaration
  with a body, not over the unit's, and the body table (`Source.elabBody`) reads neither a
  declaration's name nor its membership. An empty function under a name the compilation lacks
  (`stray`) refutes `Names` for every elaborated program. So `SessionLiftV4 D` holds of **every**
  `D` (`sessionLiftV4_vacuous`), and the goal says only what `v6_iff` states.
* **The other compilation and run premises are met together** (`premises`) by `contract C {
  bool x; function set() internal { x = true; } function fail() internal { revert(); } }`.
  `ProductionV2` is met under `elabKernelTotal`, an open goal: the raw elaborator is `partial`.
  Not covered: the functions are internal, so no calldata enters them and the premises on
  entries hold trivially; the session's own state premises (`LiftV3`); and `valRel`, as there
  are no locals. The diagram is `diagramV4`, which is **not** a witness of the goal: it fails
  `TotalV2` at other sites (`CoverageV4.Callee.not_totalV2_v4`).
* **Separation.** With the relations of `diagramV4` the simulation clause holds of `x = b;` for
  `set` exactly when `b = true` (`set_separates`), and of `revert` for `fail` (`fail_right`),
  which no diagram matches with a normal end (`fail_wrong`). For storage this rests on `globRel`:
  `blind`, which relates all states, accepts `x = false;` (`blind_accepts`); that `blind` meets
  the goal's other conjuncts is not claimed.
-/
namespace Solidity.Examples.NonVacuity.LoweringSimulationV6

open Solidity Solidity.Goals.Shrink.Lowering Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim Solidity.Lowering.P9
open Solidity.Lowering.V07 (ContextMap)
open Solidity.Correctness.Lowering.Loops.Identity
open Coverage.BooleanReceipt (nctx_run check_bool kernel_hoist_assign_bool)

/-! ## The program -/
abbrev Items := Source.Syn (.list (.item .body))
/-- `x = true;` -/
def setItems : Items :=
  .cons (.stmtItem (.simpleStmt (.exprStmt (.assign .assign (.ident "x") (.lit (.bool true)))))) .nil
/-- `revert();` -/
def failItems : Items :=
  .cons (.stmtItem (.simpleStmt (.exprStmt (.call (.ident "revert") (.positional .nil))))) .nil
/-- `function f() internal { items }` -/
def srcFun (f : String) (items : Items) : Source.Syn (.part false) :=
  .function (.ident f) .nil (some .internal) none .nil false none .nil (.some (.block items))
def srcVar : Source.Syn (.part false) := .stateVar (.elem .bool) none none none false "x" .none
def srcParts : Source.Syn (.list (.part false)) :=
  .cons srcVar (.cons (srcFun "set" setItems) (.cons (srcFun "fail" failItems) .nil))
def unit : Source.Syn .unit := .unit (.cons (.contract false "C" .none .nil srcParts) .nil)
def rawFun (f : String) (body : List RawStmt) : FunDecl :=
  { sourceDecl := some { name := f, callable := .local .internalFn }, params := [], body }
def setFun : FunDecl := rawFun "set" [.assign (.name "x") (.bool true)]
def failFun : FunDecl := rawFun "fail" [.revert]
def contract : Contract :=
  { vars := [("x", .prim .bool)], funs := [("set", setFun), ("fail", failFun)] }
/-- Internal functions are entries of no calldata, and the deployment takes no argument. -/
def compilation : Compilation := ⟨contract, fun _ => some [], fun _ => none⟩
def resolution (pipeline : Roadmap.Pipeline) : Source.Resolution :=
  Source.resolveUnit { pipeline } unit
/-- `f` as a declaration of the contract `main`. -/
def fnDecl (main f : String) (items : Items) : Source.Decl :=
  ⟨.function, f, some main, false, srcFun f items⟩
def setDecl : Source.Decl := fnDecl "C" "set" setItems
def failDecl : Source.Decl := fnDecl "C" "fail" failItems
def E : Source.Env := ⟨[⟨.contract, "C", none, true, .contract false "C" .none .nil srcParts⟩,
  ⟨.stateVar, "x", some "C", false, srcVar⟩, setDecl, failDecl]⟩
def frameOf (items : Items) : Source.Frame := ⟨[], [], [], [], items, true, false⟩

theorem resolution_env (p : Roadmap.Pipeline) : (resolution p).env = E := by
  simp only [resolution, Source.resolveUnit, Source.Syn.env, Source.Syn.decls, unit,
    Source.Syn.collect, srcParts, srcVar, srcFun]
  rfl
theorem no_mods (main f : String) (items : Items) : (fnDecl main f items).modInvs.invList = [] := by
  rw [show (fnDecl main f items).modInvs = .nil from rfl, Source.Syn.invList]
def inferred (items : Items) := Source.ItemsD.infer ((frameOf items).ctx E (some "C")) [] items
/-- The resolved Source body of `items`. -/
def bodyIn (items : Items) (h : (inferred items).isSome = true) : Source.RBody E :=
  .ofDerivation (frameOf items) ((inferred items).get h).2 []
def setBody : Source.RBody E := bodyIn setItems rfl
def failBody : Source.RBody E := bodyIn failItems rfl

/-- The body table of `E` holds the resolved body of a function. -/
theorem resolved (f : String) {items : Items} (h : (inferred items).isSome = true)
    (frame : (fnDecl "C" f items).frame? E = some (frameOf items)) :
    (Source.progOf E).body (fnDecl "C" f items) = some (bodyIn items h) := by
  obtain ⟨⟨_, _⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp
    (show (Source.elabMods E (fnDecl "C" f items) (frameOf items)
      (fnDecl "C" f items).modInvs.invList).map Subtype.val = some [] by
        rw [no_mods, Source.elabMods]; rfl)
  simp only [Source.progOf, Source.elabBody]; split
  · next e => cases frame.symm.trans e
  · next e =>
    cases Option.some.inj (frame.symm.trans e)
    rw [show Source.ItemsD.infer ((frameOf items).ctx E (fnDecl "C" f items).scope)
      (frameOf items).locals (frameOf items).body = _ from (Option.some_get h).symm]
    simp only [hv]; rfl
theorem set_resolved : (Source.progOf E).body setDecl = some setBody := resolved "set" rfl rfl
theorem fail_resolved : (Source.progOf E).body failDecl = some failBody := resolved "fail" rfl rfl

/-- The actual Source elaborator accepts the unit under every pipeline. -/
theorem elaborated (p : Roadmap.Pipeline) : ∃ el, Source.elaborate (resolution p) = some el := by
  have some_of {d rb} (h : (Source.progOf E).body d = some rb) :
      (Source.elabBody E d).isSome = true :=
    let ⟨_, hb, _⟩ := Option.map_eq_some_iff.mp h; hb ▸ rfl
  have bases : (Source.elabBaseArgs E "C").isSome = true := InferenceCuts.base_some _ _
    (by rw [show E.inheritOf "C" = .nil from rfl, Source.Syn.inheritList]) rfl
  have ok : Source.elaborates E = true := by
    change (((Source.elabBody E setDecl).isSome && ((Source.elabBody E failDecl).isSome && true)) &&
      true && ((Source.elabBaseArgs E "C").isSome && true)) = true
    rw [some_of set_resolved, some_of fail_resolved, bases]; rfl
  simp only [Source.elaborate, resolution_env, ok, ↓reduceIte]; exact ⟨_, rfl⟩

/-! ## `Names` cannot be met -/
/-- An elaborated program has the canonical body table of its environment, with all its facts. -/
theorem prog_body {r : Source.Resolution} {el : Source.Elaborated} {E : Source.Env}
    (h : Source.elaborate r = some el) (env : r.env = E) {d : Source.Decl} {rb : Source.RBody E}
    (hb : (Source.progOf E).body d = some rb)
    (motive : (E : Source.Env) → Source.RBody E → Prop) (fact : motive E rb) :
    ∃ rb, el.prog.body d = some rb ∧ motive el.res.env rb := by
  obtain ⟨hr, hp⟩ := elaborate_program h; subst hr env
  exact ⟨rb, by rw [eq_of_heq hp]; exact hb, fact⟩
/-- `function f() internal {}` as a declaration of `main`; it need not be in any unit. -/
def stray (main f : String) : Source.Decl := fnDecl main f .nil

/-- **No compilation has the `Names` of an elaborated program.** -/
theorem not_names {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) (fixed : Roadmap.Fixed) (main : String) (c : Compilation) :
    ¬ c.Names (srcProgOf el fixed main) := by
  intro names
  obtain ⟨f, long⟩ : ∃ f : String, f.length = (c.C.funs.map (·.1.length)).sum + 1 :=
    ⟨⟨List.replicate _ 'a'⟩, List.length_replicate⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (InferenceCuts.body_some r.env (stray main f) (frameOf .nil) rfl rfl (no_mods ..))
  obtain ⟨rb, hb, _⟩ := prog_body h rfl (d := stray main f) (rb := b.val)
    (by simp only [Source.progOf, hb, Option.map_some]) (fun _ _ => True) trivial
  obtain ⟨fd, mem⟩ := names.1 (stray main f) rb ⟨hb, rfl, rfl⟩
  obtain ⟨s, t, split⟩ := List.append_of_mem mem
  simp only [split, stray, fnDecl, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons] at long
  omega

/-- **The v4 session lift holds of every diagram**, whatever it associates or relates. -/
theorem sessionLiftV4_vacuous [FreshNames] (D : Diagram) : SessionLiftV4 D :=
  fun _ _ _ fixed main c h _ names _ => absurd names (not_names h fixed main c)

/-- **What the goal says**: only the diagram's own conjuncts; the lift is vacuous, the caller bound proved. -/
theorem v6_iff : Solidity.Goals.loweringBySimulationV6 ↔ letI : FreshNames := productionNames
    ∃ D : Diagram, D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 :=
  letI : FreshNames := productionNames
  ⟨fun ⟨_, D, a, b, c, _⟩ => ⟨D, a, b, c⟩,
    fun ⟨D, a, b, c⟩ => ⟨caller_bound, D, a, b, c, sessionLiftV4_vacuous D⟩⟩

/-! ## The other premises of the session lift -/
/-- `Compilation.Names` read over the declarations of the unit only. -/
def NamesOfUnit {E : Source.Env} (c : Compilation) (P : Source.SrcProg E) : Prop :=
  (∀ d ∈ E.decls, ∀ rb, SrcFun P d rb → ∃ fd, (d.name, fd) ∈ c.C.funs) ∧
  ∀ f fd, (f, fd) ∈ c.C.funs → ∃ d ∈ E.decls, ∃ rb, SrcFun P d rb ∧ d.name = f
section Session
variable {p : Roadmap.Pipeline} {el : Source.Elaborated}
  (h : Source.elaborate (resolution p) = some el) (fixed : Roadmap.Fixed)
include h
theorem env_eq : el.res.env = E := by rw [(elaborate_program h).1, resolution_env]
theorem origin : Origin (srcProgOf el fixed "C") unit compilation := by
  have hx : (el.res.env.exposed "C") = [] := by rw [env_eq h]; rfl
  refine ⟨⟨rfl, rfl, rfl, rfl, by decide⟩, ⟨_, _, srcParts, .cons srcVar .nil, [srcVar], [],
    [srcFun "set" setItems, srcFun "fail" failItems], rfl, .cons .nil, .contract nofun, rfl,
    .cons .nil, .cons (.cons (.cons .nil)), .inl ⟨rfl, rfl⟩, fun q hq => ?_⟩, fun _ => rfl,
    fun env F input hF => ?_, fun _ => rfl, nofun⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .mk (fd := setFun) (.head _) ⟨rfl, rfl, rfl, rfl, Total.Spells.items_spellsT _ _ _ rfl⟩
    · exact .mk (.tail _ (.head _)) ⟨rfl, rfl, rfl, rfl, Total.Spells.items_spellsT _ _ _ rfl⟩
  · simp only [compilation, entryOf, Source.Glob.pickFn, hF, srcProgOf, hx, List.find?_nil]

theorem namesOfUnit : NamesOfUnit compilation (srcProgOf el fixed "C") := by
  obtain ⟨_, hs, _⟩ := prog_body h (resolution_env p) set_resolved (fun _ _ => True) trivial
  obtain ⟨_, hf, _⟩ := prog_body h (resolution_env p) fail_resolved (fun _ _ => True) trivial
  refine ⟨fun d hd rb hb => ?_, fun f fd mem => ?_⟩
  · rw [env_eq h] at hd
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals first | exact ⟨setFun, .head _⟩ | exact ⟨failFun, .tail _ (.head _)⟩ | cases hb.2.1
  · simp only [compilation, contract, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨setDecl, by rw [env_eq h]; exact .tail _ (.tail _ (.head _)), _, ⟨hs, rfl, rfl⟩, rfl⟩
    · exact ⟨failDecl, by rw [env_eq h]; exact .tail _ (.tail _ (.tail _ (.head _))), _, ⟨hf, rfl, rfl⟩, rfl⟩
end Session
theorem accepted [FreshNames] : compilation.Accepted :=
  ⟨fun _ P h => by cases (Option.some.inj h : _ = P); exact .nil, nofun⟩

/-! ## The production runs -/
section Production
attribute [local instance] productionNames
def scope : ElabScope := { funs := contract.funs }
def start : Checker.Snapshot := ⟨([], 0), {}⟩
def site (fd : FunDecl) : Site := .callee fd [] false false [] contract.funs 0
/-- The scope the callee's body is elaborated under. -/
abbrev inner : ElabScope := calleeScope scope contract.funs false 0 0
/-- The resolved Source body `rb` with the raw function `fd` as production input. -/
def bodyOf {E : Source.Env} (rb : Source.RBody E) (fd : FunDecl) : Body :=
  Body.ofResolved rb fd.body (some []) scope start (site fd)
/-- `x = b;`, the lowered statement of `set` at `b = true`; that of `fail` is `.revert`. -/
def writeStmt (b : Bool) : Stmt contract [] [] := .assign (.root "x" rfl) (.val (.simple (.bool b)))
/-- The output of a run that lowers `fd` to its own body and elaborates it to `s`. -/
def emitted (fd : FunDecl) (s : Stmt contract [] []) : Emitted :=
  ⟨contract, [], ⟨fd.body, start, inner, start, start, [.of (ECtx.toNCtx []) s], [], ⟨[], .cons s .nil⟩⟩⟩

/-- Lowering leaves a body of one plain statement unchanged. -/
theorem lowered (f : String) (s : RawStmt) (h₁ : s.renameLeaf = true)
    (h₂ : Id.run (s.mapExprsM (pure ∘ RawExpr.rename [])) = s) (h₃ : loopFree [s] = true)
    (h₄ : s.returnLeaf = true) (h₅ : ∀ live, freshenStmt live [] s = pure s) (h₆ : s.owns = []) :
    calleeBody contract (rawFun f [s]) [] false false [] = pure [s] := by
  have fresh (avoid live : List String) : ElabM.lift (freshenBlocks avoid live [s]) = pure [s] := by
    simp only [freshenBlocks, freshenList_cons, RawStmt.declsList, List.flatMap_nil,
      List.nil_append, h₅, h₆, pure_bind, List.forIn_nil, freshenList_nil]
    rfl
  have liftPure : ElabM.lift (pure [s]) = pure [s] := rfl
  simp only [calleeBody, rawFun, renameStmts_leaf _ _ _ h₁, renameStmts_nil, h₂, List.map_nil,
    pure_bind, lowerLoops_loopFree _ [s] h₃, lowerReturns_leaf _ _ _ h₄, lowerReturns_nil, liftPure,
    wrapMods_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append, fresh]
  rfl

/-- The actual elaborator turns `x = true;` into the write of the state variable. -/
theorem set_elaborated (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract (.assign (.name "x") (.bool true)) inner ([], 0) {} =
      .ok (([.of (ECtx.toNCtx []) (writeStmt true)], ([], 0)), {}) := by
  rw [show elabStmtP contract = elabStmtPWith contract (elabRec contract ()) from
    (hk.1 contract).1.2.2.1]
  (conv => lhs; whnf); simp only [RawStmt.mapExprsM]; (conv => lhs; whnf); simp only [fnPure_other]
  (conv => lhs; whnf); simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]
  (conv => lhs; whnf); simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, if_false, narrowWholeUse?_other, narrowWholeUse?_name]
  (conv => lhs; whnf); simp only [narrowPure_other]
  (conv => lhs; whnf); rw [(hk.1 contract).1.2.2.2.2.1]
  unfold hoistStmtWith; dsimp only
  rw [(hk.1 contract).2.1.2.2.2.1, kernel_hoist_assign_bool hk]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure, ReaderT.pure,
    StateT.pure, Except.pure]
  rw [nctx_run]; (conv => lhs; whnf); dsimp only
  rw [(hk.1 contract).1.2.2.2.1]; unfold elabStmt1With; dsimp only
  (conv => lhs; whnf); dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [show narrowPost contract (.name "x") (.bool true) inner ([], 0) {} =
    .ok (([], ([], 0)), {}) from rfl]
  dsimp only; unfold synthM; dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [nctx_run]; dsimp only
  rw [show synth contract (ECtx.toNCtx []) (.name "x") =
    .ok (.path (.prim .bool) (.loc (.root "x" rfl))) by rw [synth]; rfl]
  dsimp only [ElabM.lift, StateT.lift, Bind.bind, ReaderT.bind, StateT.bind, Pure.pure,
    ReaderT.pure, StateT.pure, Except.bind, Except.pure]
  simp only [checkIn, check_bool]; rfl
theorem fail_elaborated (hk : Solidity.Goals.elabKernelTotal) :
    elabStmtP contract .revert inner ([], 0) {} =
      .ok (([.of (ECtx.toNCtx []) .revert], ([], 0)), {}) := by
  rw [show elabStmtP contract = elabStmtPWith contract (elabRec contract ()) from
    (hk.1 contract).1.2.2.1]
  (conv => lhs; whnf); rfl

/-- **`Production`**, with the caller placement `TotalV2` asks (`ProductionV2`). -/
theorem production {E : Source.Env} (rb : Source.RBody E) (f : String) {raw : RawStmt}
    {s : Stmt contract [] []} (low : calleeBody contract (rawFun f [raw]) [] false false [] = pure [raw])
    (elab_ : elabStmtP contract raw inner ([], 0) {} =
      .ok (([.of (ECtx.toNCtx []) s], ([], 0)), {})) :
    ProductionV2 (bodyOf rb (rawFun f [raw])) (emitted (rawFun f [raw]) s) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · change (((calleeBody contract (rawFun f [raw]) [] false false []).run _).run _).run _ = _
    rw [low]; rfl
  · exact CoverageBranch.actual_list (.cons elab_ (.nil ([], 0) ({} : CallMemo)))
end Production

/-! ## The runs, right and wrong -/
/-- `st` after the running account wrote `b` to `x`. -/
def written (F : Source.Fr) (st : Source.St E) (b : Bool) : Source.St E :=
  { st with ex := st.ex.apply (.account F.this fun a =>
      { a with storage := a.storage.set ⟨⟨some "C", "x"⟩, []⟩ (some (.bool b)) }) }
/-- `tgt` with the value `b` in `x`. -/
def withX (tgt : State contract []) (b : Bool) : State contract [] :=
  { tgt with storage := .cons (.prim b) .nil }
section Runs
variable (G : Source.Glob E) (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
  (src : Source.EMState E [])

/-- `set` writes `true` to `x`, from every state. -/
theorem set_run (static : F.static = false) : sourceRun (bodyOf setBody setFun) G F (n + 6) nps ph src =
    (.ok (.normal .nil), (.nil, written F src.2 true)) := by
  rcases src with ⟨⟨⟩, st⟩; rcases F with ⟨this, sender, value, _, c, checked, depth, cd⟩
  cases static; rfl
/-- `fail` reverts without data and leaves the state. -/
theorem fail_run : sourceRun (bodyOf failBody failFun) G F (n + 6) nps ph src =
    (.error (.revert []), src) := by rcases src with ⟨⟨⟩, st⟩; rfl
end Runs
theorem write_run (b : Bool) (k : Nat) (tgt : State contract []) :
    ∃ ext, (Prog.cons (writeStmt b) .nil).runF k tgt = .ok ⟨withX tgt b, ext⟩ := by
  obtain ⟨_ | ⟨⟨⟩, ⟨⟩⟩, H, heap, env, funds, tx⟩ := tgt; exact ⟨_, rfl⟩

/-- The written states are related exactly when both sides wrote the same value. -/
theorem written_rel {F : Source.Fr} {st : Source.St E} {tgt : State contract []} (b b' : Bool)
    {G : Source.Glob E} (glob : globRel st tgt) (frame : frameRel G F tgt) :
    globRel (written F st b) (withX tgt b') ↔ b = b' := by
  have read : cell (written F st b) F.this ⟨⟨some "C", "x"⟩, []⟩ = some ⟨.bool, .bool b⟩ := by
    simp only [cell, show E.transientRoot ⟨⟨some "C", "x"⟩, []⟩ = false from rfl, written,
      Source.ExecState.apply, Source.World.set_get, Source.Storage.read, Source.Storage.set,
      Bool.false_eq_true, if_false]
    rfl
  constructor
  · intro h
    obtain ⟨⟨v, hv, hw⟩, _⟩ := (h.at_frame (show frameRel G F (withX tgt b') from frame)).1
    cases read.symm.trans hv; cases hw; rfl
  · rintro rfl
    refine ⟨F.this, frame.1, ⟨⟨_, read, .bool b⟩, trivial⟩, fun fits => ?_⟩
    have hb : ((written F st b).ex.world.accounts F.this).balance =
        (st.ex.world.accounts F.this).balance := by
      simp only [written, Source.ExecState.apply, Source.World.set_get]
    rw [hb] at fits ⊢; exact (glob.at_frame frame).2 fits
theorem typed : StorageTyped E contract := by
  intro x T mem
  obtain ⟨rfl, rfl⟩ : x = "x" ∧ T = .prim .bool := by
    simpa only [contract, List.mem_singleton, Prod.mk.injEq] using mem
  exact ⟨.bool, rfl, rfl⟩

/-- The simulation clause of a body with no locals whose Source run is `r` from horizon six on. -/
theorem clause {b : Body} {fd : FunDecl} {s : Stmt contract [] []} (m : ContextMap b.ctx [])
    (fresh : LowerFresh b (emitted fd s))
    (init : ∀ src : Source.EMState b.E b.ctx, ∃ tgt : State contract [],
      m.Related (fun τ v => diagram.valRel τ v) src.1 tgt.env ∧ diagram.globRel src.2 tgt)
    (runs : ∀ G F nps ph src (tgt : State contract []), globRel src.2 tgt → frameRel G F tgt →
      ∃ r, (∀ n, sourceRun b G F (n + 6) nps ph src = r) ∧
        ∀ k, diagram.Final m .refl r ((Prog.cons s .nil).runF k tgt)) :
    RunSim₂ b (emitted fd s) m := by
  refine ⟨fresh, init, .refl, fun G F nps ph src tgt _ glob frame => ?_⟩
  obtain ⟨r, run, final⟩ := runs G F nps ph src tgt glob frame
  refine ⟨fun n done => ?_, fun _ _ le done => source_stable _ G F nps ph src le done,
    fun n _ => ⟨6, by rw [run 0]; exact final n⟩⟩
  rw [← source_stable _ G F nps ph src (Nat.le_add_right n 6) done, run n]; exact final _
theorem initial (m : ContextMap [] []) (src : Source.EMState E []) : ∃ tgt : State contract [],
    m.Related (fun τ v => diagram.valRel τ v) src.1 tgt.env ∧ diagram.globRel src.2 tgt :=
  let ⟨_, _, glob⟩ := globRel_total (Γ := []) typed src.2 ()
  ⟨_, (fun i => nomatch i), glob⟩

/-- **Storage**: with the relations of `diagramV4`, the simulation clause holds of the
program `x = b;` for the body of `set` exactly when it writes what `set` writes. -/
theorem set_separates (m : ContextMap [] []) (b : Bool) :
    RunSim₂ (bodyOf setBody setFun) (emitted setFun (writeStmt b)) m ↔ b = true := by
  constructor
  · intro ⟨_, _, emb, runs⟩
    let G : Source.Glob E := ⟨Source.progOf E, .legacy, Source.SemanticsExamples.toyFixed,
      fun _ => ⟨0, by decide⟩, fun _ _ => true, fun _ => .answer (.success []), ⟨0, by decide⟩⟩
    let F : Source.Fr := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, false, "C", true, 0, []⟩
    let src : Source.EMState E [] := (.nil, Source.St.init E)
    obtain ⟨tgt, _, _, glob, frame⟩ := globRel_frame (Γ := []) typed src.2 () G F rfl rfl
    have run := set_run G F 0 0 none src rfl
    have final := (runs G F 0 none src tgt (fun i => nomatch i) glob frame).1 6
      (by rw [run]; intro h; cases h)
    obtain ⟨ext, target⟩ := write_run b (diagram.fuel 6) tgt
    rw [run, show (emitted setFun (writeStmt b)).output.program.2.runF _ tgt = _ from target] at final
    exact ((written_rel true b glob frame).mp final.2).symm
  · rintro rfl
    refine clause (b := bodyOf setBody setFun) m ⟨Nat.le_refl _, nofun⟩ (initial m)
      fun G F nps ph src tgt glob frame =>
        ⟨_, fun n => set_run G F n nps ph src frame.2.2.2.2.1, fun k => ?_⟩
    obtain ⟨ext, target⟩ := write_run true k tgt
    rw [target]
    exact ⟨fun i => (nomatch i), (written_rel true true glob frame).mpr rfl⟩

/-- **Revert**: the clause holds of the lowered program of `fail`. -/
theorem fail_right (m : ContextMap [] []) :
    RunSim₂ (bodyOf failBody failFun) (emitted failFun .revert) m :=
  clause (b := bodyOf failBody failFun) m ⟨Nat.le_refl _, nofun⟩ (initial m)
    fun G F nps ph src _ _ _ => ⟨_, fun n => fail_run G F n nps ph src, fun _ => .inl rfl⟩

/-- A target run that ends normally matches the revert of `fail` in **no** diagram. -/
theorem fail_wrong (D : Diagram) {C Γ Γ' H} (m : ContextMap [] Γ) (emb : Thin Γ Γ') (G F n nps ph src)
    (o : Out C H Γ') : ¬ D.Final m emb (sourceRun (bodyOf failBody failFun) G F (n + 6) nps ph src)
      (.ok o) := by rw [fail_run]; exact id
/-- `diagramV4` with a global relation that relates every pair of states. -/
def blind : Diagram := { diagramV4 with globRel := fun _ _ => True }

/-- **Storage is separated by `globRel` alone**: under `blind` a program that writes `false`
matches `set`. -/
theorem blind_accepts (m : ContextMap [] []) (G F n nps ph src) (static : F.static = false)
    (k : Nat) (tgt : State contract []) (b : Bool) :
    blind.Final m .refl (sourceRun (bodyOf setBody setFun) G F (n + 6) nps ph src)
      ((Prog.cons (writeStmt b) .nil).runF k tgt) := by
  obtain ⟨ext, target⟩ := write_run b k tgt
  rw [set_run G F n nps ph src static, target]
  exact ⟨fun i => (nomatch i), trivial⟩

/-! ## The premises together -/
section Together
attribute [local instance] productionNames
/-- The premises of `loweringBySimulationV6` about one function `d` of the program `P`,
called as `fd` and lowered to `s`: those of `BodiesBoundV3`, `SimulatesV2`, `FrameTotal` and
`TotalV2` at `diagramV4`, with related states at every transactional frame, and then the
conclusion of `SimulatesV2` there. -/
def Met {E : Source.Env} (P : Source.SrcProg E) (d : Source.Decl) (fd : FunDecl)
    (s : Stmt contract [] []) : Prop :=
  ∃ rb, SrcFun P d rb ∧ (site fd).Calls contract d.name ∧ (site fd).Ordinary ∧
    (emitted fd s).Γ = (request (bodyOf rb fd) (emitted fd s)).context.ctx ∧
    (emitted fd s).output.names = (request (bodyOf rb fd) (emitted fd s)).context.names ∧
    ProductionV2 (bodyOf rb fd) (emitted fd s) ∧ Accepted (emitted fd s) ∧
    ∃ m, diagramV4.Assoc (bodyOf rb fd) (emitted fd s) m ∧
      (∀ (G : Source.Glob E) (F : Source.Fr), F.static = false → F.checked = true →
        ∀ src : Source.EMState E rb.locals, ∃ tgt : State contract [],
          m.Related (fun τ v => diagramV4.valRel τ v) src.1 tgt.env ∧
            diagramV4.globRel src.2 tgt ∧ FrameRel G F tgt) ∧
      RunSim₂ (bodyOf rb fd) (emitted fd s) m

/-- What a run owes: production, and the simulation clause at every context map. -/
def Runs {E : Source.Env} (rb : Source.RBody E) (fd : FunDecl) (s : Stmt contract [] []) : Prop :=
  ProductionV2 (bodyOf rb fd) (emitted fd s) ∧ ∀ m, RunSim₂ (bodyOf rb fd) (emitted fd s) m

/-- `Met` at a function of the unit, from its production run and simulation clause in `E`:
the association binds the actual body of the elaborated program. -/
theorem met {p : Roadmap.Pipeline} {el : Source.Elaborated}
    (h : Source.elaborate (resolution p) = some el) (fixed : Roadmap.Fixed) (i : Nat)
    {f : String} {raw : List RawStmt} {items : Items} {s : Stmt contract [] []}
    {rb₀ : Source.RBody E} (hd : E.decls[1 + 1 + i]? = some (fnDecl "C" f items))
    (hf : contract.funs[i]? = some (f, rawFun f raw))
    (first : Total.CalleeAliases.firstIndex f contract.funs = some i)
    (frame : (fnDecl "C" f items).frame? E = some (frameOf items))
    (spell : Total.Decode.Tables.WithExpr.items Total.Decode.tablesS
      (Total.Decode.Calls.expr Total.Decode.tablesS []) .body raw = some items)
    (body : (Source.progOf E).body (fnDecl "C" f items) = some rb₀)
    (acc : Accepted (emitted (rawFun f raw) s))
    (runs : Runs rb₀ (rawFun f raw) s) :
    Met (srcProgOf el fixed "C") (fnDecl "C" f items) (rawFun f raw) s := by
  obtain ⟨rb, hb, derived, prod, sim⟩ := prog_body h (resolution_env p) body (fun E rb =>
    (Source.elabBody E (fnDecl "C" f items)).map Subtype.val = some rb ∧
      Runs rb (rawFun f raw) s) ⟨body, runs⟩
  have env := env_eq h
  have ty : StorageTyped el.res.env contract := by rw [env]; exact typed
  rw [← env] at frame
  have hmem : fnDecl "C" f items ∈ el.res.env.decls := by rw [env]; exact List.mem_of_getElem? hd
  have hl : rb.locals = [] := by
    obtain ⟨g, _, hg, ⟨_, _, _, _, hl, _⟩, _⟩ := Source.mem_of_map_val derived
    cases Option.some.inj (hg.symm.trans frame); exact hl
  let σ : AssociationV2.BindingSite :=
    ⟨Total.Decode.tablesS, [], { pipeline := p }, "C", .cons srcVar .nil, i⟩
  have made : Total.Version.CalleeBinding.fromFunctions σ.tables σ.registry σ.settings σ.scope
      σ.leadingParts contract.funs i = some ⟨el, fnDecl "C" f items, frameOf items, rb⟩ := by
    unfold Total.Version.CalleeBinding.fromFunctions
    rw [show Total.Decode.Callee.withFunctions σ.tables σ.registry σ.scope σ.leadingParts
      contract.funs = some unit by
        simp only [σ, Total.Decode.Callee.withFunctions, Total.Decode.Callee.appendParts]; rfl]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change Total.Version.CalleeBinding.fromResolutionAt (resolution p) (1 + 1 + i) = _
    unfold Total.Version.CalleeBinding.fromResolutionAt Total.Version.CalleeBinding.fromResolution
    obtain ⟨b, he, rfl⟩ := Option.map_eq_some_iff.mp derived
    simp only [resolution_env, hd, h, frame, he, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  obtain ⟨ps, rs, inModifier, locals, after, its, mods⟩ := rb
  dsimp only at hl; subst hl
  have assoc := DiagramV4.of_assocV3 (UncheckedV2.of_assocV2
    (b := bodyOf ⟨ps, rs, inModifier, [], after, its, mods⟩ (rawFun f raw))
    (u := emitted (rawFun f raw) s) (m := .empty) ⟨rfl, rfl, .nil, .inr ⟨f, σ,
      ⟨rawFun f raw, [], false, false, [], contract.funs, 0⟩, _, made,
      ⟨⟨rfl, rfl, ⟨f, hf⟩, spell, hmem, frame, hb, derived, rfl, rfl⟩,
        first, hf⟩, rfl, ⟨after, its, rfl, rfl⟩, ty⟩⟩)
  have prod₁ := (⟨prod.1, prod.2.1, prod.2.2.1⟩ : Production _ _)
  exact ⟨_, ⟨hb, rfl, rfl⟩, List.mem_of_getElem? hf, rfl, rfl, rfl, prod, acc, _, assoc,
    DiagramV4.frame_matching _ _ _ prod₁ acc assoc, sim _⟩

/-- **The compilation and run premises other than `Names` are met together**, under kernel
totality, for a body that writes storage and one that reverts. -/
theorem premises (hk : Solidity.Goals.elabKernelTotal) (p : Roadmap.Pipeline)
    (fixed : Roadmap.Fixed) :
    ∃ el, Source.elaborate (Source.resolveUnit { pipeline := p } unit) = some el ∧
      Origin (srcProgOf el fixed "C") unit compilation ∧
      NamesOfUnit compilation (srcProgOf el fixed "C") ∧ compilation.Accepted ∧
      Met (srcProgOf el fixed "C") setDecl setFun (writeStmt true) ∧
      Met (srcProgOf el fixed "C") failDecl failFun .revert :=
  let ⟨el, h⟩ := elaborated p
  ⟨el, h, origin h fixed, namesOfUnit h fixed, accepted,
    met h fixed 0 rfl rfl rfl rfl rfl set_resolved (by repeat constructor)
      ⟨production _ _ (lowered _ _ rfl rfl rfl rfl (fun _ => by simp only [freshenStmt]) rfl)
        (set_elaborated hk), fun m => (set_separates m true).mpr rfl⟩,
    met h fixed 1 rfl rfl rfl rfl rfl fail_resolved (by repeat constructor)
      ⟨production _ _ (lowered _ _ rfl rfl rfl rfl (fun _ => by simp only [freshenStmt]) rfl)
        (fail_elaborated hk), fail_right⟩⟩
end Together

/-- info: 'Solidity.Examples.NonVacuity.LoweringSimulationV6.v6_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v6_iff
/-- info: 'Solidity.Examples.NonVacuity.LoweringSimulationV6.premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms premises
/-- info: 'Solidity.Examples.NonVacuity.LoweringSimulationV6.set_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms set_separates
/-- info: 'Solidity.Examples.NonVacuity.LoweringSimulationV6.fail_wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fail_wrong

end Solidity.Examples.NonVacuity.LoweringSimulationV6
