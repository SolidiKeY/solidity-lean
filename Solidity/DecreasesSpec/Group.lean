import Solidity.DecreasesSpec.Translate
import Solidity.Calculus.TotalRecursion.Frames

/-!
# The group of a `decreases` declaration

`decreases_group F := P D ["f" ↦ i, "g" ↦ j]` defines the `RecGroup` `F` of
the contract of the program `P` (a definition by `sol{ … }` that calls into the
group), one recursive group of the declaration `D`: the `requires` and
`ensures` of its functions (`recSpecContract`), the measures `translate` gives
them, and their frames (`rec_frame%`), read off `P`'s calls.  It is a command
because the frames are.  Nothing trusts it: the kernel checks `F.reads`, that
every other field is what the functions of this directory compute (`Reads`),
and for each function `P` calls from outside the group `F.source_f`, that the
body of `P`'s call is the group's unrolling.
-/

namespace Solidity.DecreasesSpec

open Solidity.TotalRecursion
open LoopMetrics (NatTuple)
open Lean Meta Elab

/-- The bound of a group's tuples: in each component the largest of the
functions' (a word's, where one gives none), below which `RecGroup.Defined`
asks every function's measure to be. -/
def groupBound (tuples : List (List Component)) : (n : Nat) → NatTuple n
  | 0 => ()
  | n + 1 => ((tuples.map fun cs => (cs.head?.bind (·.bound)).getD (2 ^ 256)).foldl max 0,
    groupBound (tuples.map List.tail) n)

/-- The clauses' tuples of the functions `fs`. -/
def tuplesOf (D : List Clause) (fs : List String) : List (List Component) :=
  fs.filterMap fun f => (D.find? (·.fn == f)).map (·.tuple)

variable {C : Contract} {D : List Clause} {ι : Type} {n : Nat} {F : RecGroup C ι n}
  {name : ι → String}

/-- **`F` is the group `D` declares**, `i` the function `name i`: its functions
are a whole recursive group, each with its source contract and its translated
measure.  Of the bodies it says nothing: `F.source_f` does. -/
structure Reads (C : Contract) (D : List Clause) (F : RecGroup C ι n) (name : ι → String) :
    Prop where
  group : ∀ i, group (graph C).calls (name i) = F.funs.map name
  bound : F.bound = groupBound (tuplesOf D (F.funs.map name)) n
  measure : ∀ i, (translate C D (name i)).map Measure.tuple = .ok ⟨F.ps i, n, F.measure i⟩
  contract : ∀ i, recSpecContract C (name i) = .ok ⟨F.ps i, F.rs i, F.requires i, F.ensures i⟩

/-- **The group's measure is the source's clause**: at a function's entry, the
values of the clause's components there. -/
theorem Reads.entry (h : Reads C D F name) (i : ι) :
    ∃ M, translate C D (name i) = .ok M ∧ ∃ (hp : F.ps i = M.ctx.toNCtx.ctx)
      (hn : M.clause.tuple.length = n), ∀ σ : State C (F.ps i),
      (LoopMetrics.eval σ (F.measure i)).toOption =
        hn ▸ entryValues M.decl M.ctx (hp ▸ σ) M.clause.tuple := by
  have hm := h.measure i
  cases ht : translate C D (name i) with
  | error => rw [ht] at hm; cases hm
  | ok M =>
    rw [ht] at hm
    refine ⟨M, rfl, ?_⟩
    have hm := Except.ok.inj hm
    unfold Measure.tuple at hm
    generalize F.measure i = m at hm ⊢
    generalize F.ps i = ps at m hm ⊢
    cases hm
    exact ⟨rfl, rfl, (translate_eval ht).2.2.2.2⟩

/-- **The call theorem of a declaration**: with the obligation `Measured`, a
call of `name i` (of the group's body: the source's, by `F.source_f`) whose
arguments meet its `requires` returns with its `ensures`: it is not exhausted,
nor does it revert, panic or diverge.  The premise `weight … < D` is the
caller's to show: fewer tuples below the measure, within the group's bound, than
the `D` frames the call is unrolled to (`recDepth`, 1024, in a source program).
**Without a bound that gives it, nothing is claimed about a deep call**: it may
be exhausted, which the diamond alone accepts. -/
theorem Reads.call [DecidableEq ι] (_ : Reads C D F name) {μ : ι → Mutability}
    (hF : F.Measured μ) (i : ι) (D : Nat) {Γ Γ' : Ctx} {args : Args C Γ (F.ps i)}
    (ret : CallRet Γ (F.rs i) Γ') {σ : State C Γ} {a : TEnv C σ.H (F.ps i)}
    (ha : args.evalT σ = .ok a) (hr : holds (σ.withEnv a) (F.requires i))
    (hw : weight F.bound (F.rank i (σ.withEnv a)) < D) :
    F.Returns i (F.callBody D i ()) (σ.withEnv a) ∧
    ∃ o, Stmt.run σ (.callRec (name i) D args ret (F.callBody D i)) = .ok o := by
  obtain ⟨_, _, _, h⟩ :=
    (recursive_decreases _ _ _ F).1 (.inr ⟨_, hF⟩) i D _ _ (name i) args ret σ a ha hr hw
  exact ⟨hF.returns i D _ hr hw, _, h⟩

/-! ## Evaluation in the kernel

The kernel does not unfold recursion on a measure: its equations are rewritten. -/

/-- `normal% t`: `t`, reduced. -/
elab "normal% " t:term : term => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  reduce (← instantiateMVars e)

/-- `graph C = …`, by the equations of the call graph. -/
macro "decreases_graph " C:ident : tactic => `(tactic|
  (have hf : Contract.funs $C = normal% (Contract.funs $C) := rfl
   have hv : Contract.vars $C = normal% (Contract.vars $C) := rfl
   unfold graph calls unreadableCall
   simp only [hf, hv, List.map, List.filterMap, FunDecl.callees, RawStmt.calleesList,
     RawStmt.flatMapDeep, RawStmt.exprs, RawExpr.callees, callValueName, RawStmt.declsList,
     RawStmt.decls, RawStmt.declared?, RawStmt.binds, RawLoopSpec.exprs,
     List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
     List.nil_append, List.cons_append, Option.toList_some, Option.toList_none]
   rfl))

/-- `recSpecContract C "f" = …`, by the equations of the specification compiler. -/
macro "decreases_contract " C:ident f:str : tactic => `(tactic|
  (have hd : Semantics.lookupBy $f (Contract.funs $C) =
     normal% (Semantics.lookupBy $f (Contract.funs $C)) := rfl
   unfold recSpecContract
   simp only [hd, FunDecl.paramCtx, List.mapM_cons, List.mapM_nil, SpecExpr.fml, SpecExpr.fml.cond,
     SpecExpr.fml.iff, SpecExpr.memPath,
     SpecExpr.term, SpecExpr.termPair, SpecExpr.read, SpecExpr.path, SpecExpr.isNum]
   rfl))

/-- `(translate C D "f").map Measure.tuple = …`, from `hg : graph C = …`. -/
macro "decreases_measure " C:ident D:ident f:str hg:ident : tactic => `(tactic|
  (have hv : List.findSome? (violation (graph $C) $D) $D = none := by rw [$hg:ident]; decide +kernel
   have hd : Semantics.lookupBy $f (Contract.funs $C) =
     normal% (Semantics.lookupBy $f (Contract.funs $C)) := rfl
   have hc : List.find? (fun c => c.fn == $f) $D =
     normal% (List.find? (fun c => c.fn == $f) $D) := rfl
   simp only [translate, hv, hd, hc, components, component, SpecExpr.usesOld, SpecExpr.any,
     SpecExpr.foldMap, SpecExpr.names, entryTerm, SpecExpr.term, SpecExpr.termPair, SpecExpr.read,
     SpecExpr.memPath,
     SpecExpr.path, SpecExpr.isNum, FunDecl.paramCtx]
   rfl))

/-! ## The command -/

/-- What `decreases_group` writes of the group of `f`, quoted at the contract
`c`: the call graph, the group, its bound, and of `f` its `ps`, `rs`,
`requires`, `ensures` and `measure`. -/
def quoteMember [FreshNames] (C : Contract) (c : Expr) (D : List Clause) (f : String) :
    Except String (Graph × List String × List Nat × List Expr) := do
  let M ← (translate C D f).mapError Error.toStr
  let ⟨ps, rs, req, ens⟩ ← recSpecContract C f
  let fs := group (graph C).calls f
  let rec list : {n : Nat} → NatTuple n → List Nat
    | 0, _ => [] | _ + 1, b => b.1 :: list b.2
  return (graph C, fs, list (groupBound (tuplesOf D fs) M.clause.tuple.length),
    [toExpr ps, toExpr rs, Fml.quote c req, Fml.quote c ens,
      M.metrics.quote c (toExpr M.ctx.toNCtx.ctx)])

/-- `quoteMember` of each function of `gs`, evaluated. -/
unsafe def evalMembers (c D : Lean.Name) (gs : Array (TSyntax `str)) :
    TermElabM (Array (Graph × List String × List Nat × List Expr)) :=
  gs.mapM fun g => do
    let e ← Term.elabTerm
      (← `(quoteMember $(mkCIdent c) (mkConst $(quote c)) $(mkCIdent D) $g)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    match ← evalExpr (Except String (Graph × List String × List Nat × List Expr))
      (← inferType e) e with
    | .ok r => return r
    | .error m => throwErrorAt g m

/-- `decreases_group F := P D ["f" ↦ i, …]`: see the module's docstring.  The
functions are in declaration order, and their indices are patterns that cover
the index type (`()`, or the constructors of an enumeration, by their full names). -/
syntax (name := decreasesGroup) (docComment)? "decreases_group " ident " := " ident ppSpace ident
  " [" (str " ↦ " term),* "]" : command

open Command in
@[command_elab decreasesGroup] unsafe def elabDecreasesGroup : CommandElab := fun stx => do
  let `($[$doc?:docComment]? decreases_group $F := $P $D [$[$gs ↦ $is],*]) := stx
    | throwUnsupportedSyntax
  let gs : Array (TSyntax `str) := gs.map (⟨·.raw⟩)
  let fs := gs.toList.map (·.getString)
  let P' ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo P
  let D' ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo D
  let info ← getConstInfo P'
  let some c := (info.type.getArg! 0).constName?
    | throwErrorAt P "decreases_group: {P'} is no program of a named contract"
  let members ← liftTermElabM <| evalMembers c D' gs
  let some (G, group, bound, _) := members[0]?
    | throwErrorAt F "decreases_group: a group has a function"
  unless group == fs do throwErrorAt F "decreases_group: the recursive group of {fs[0]!} is {group}"
  let cases (ts : Array Term) : TermElabM Term := `(fun $[| $is => $ts]*)
  -- a field all functions share is constant, so that it reduces at any index
  let family (ts : Array Term) (same : Bool) : TermElabM Term :=
    if same then `(fun _ => $(ts[0]!)) else cases ts
  let define (name : Lean.Name) (thm : Bool) (type : Expr) (value : TermElabM Expr) : TermElabM Unit :=
    Term.withDeclName name do
      let type ← instantiateMVars type
      let value ← value
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      let hints := .regular (getMaxHeight (← getEnv) value + 1)
      if thm then addDecl <| .thmDecl { name, levelParams := [], type, value }
      else addAndCompile <| .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }
      addDeclarationRangesFromSyntax name stx F
  let F' := (← getCurrNamespace) ++ F.getId
  liftTermElabM <| Term.withoutErrToSorry do
    let ι ← inferType (← Term.withSynthesize <| Term.elabTerm is[0]! none)
    let type := mkApp3 (mkConst ``RecGroup) (mkConst c) ι (toExpr bound.length)
    define F' false type do
      let quoted (k : Nat) : TermElabM Term := do
        let es := members.map fun m => m.2.2.2[k]!
        family (← es.mapM Term.exprToSyntax) (es.all (· == es[0]!))
      let bodies ← family (← gs.mapM fun g => `(rec_frame% $P $g:str [$[$gs:str ↦ $is],*]))
        (fs.length == 1)
      let bound ← bound.foldrM (fun b (t : Term) => `(($(quote b), $t))) (← `(()))
      Term.elabTermEnsuringType (← `({
        ps := $(← quoted 0), rs := $(← quoted 1), body := $bodies, requires := $(← quoted 2)
        ensures := $(← quoted 3), measure := $(← quoted 4), bound := $bound, funs := [$is,*]
        complete := fun i => by cases i <;> simp })) type
    if let some doc := doc? then addDocStringCore F' (← getDocStringText doc)
    for (f, i) in fs.toArray.zip is do
      -- a call from inside the group has a frame below, a bound variable
      let some s := info.value!.find? fun s => Frames.callee? s == some f &&
        !(s.getArg! 9).hasLooseBVars | continue
      let lhs ← Term.withSynthesize <| Term.elabTerm
        (← `(RecGroup.callBody $(mkCIdent F') recDepth $i)) none
      define (F' ++ Lean.Name.mkSimple s!"source_{f}") true (← mkEq lhs (s.getArg! 9)) (mkEqRefl lhs)
  let id (s : String) := mkIdentFrom F (F.getId ++ Lean.Name.mkSimple s)
  let (C, g, name) := (mkCIdent c, id "graph", ← liftTermElabM <| cases (gs.map (⟨·.raw⟩)))
  let proofs (tac : TSyntax `str → CommandElabM (TSyntax `tactic)) : CommandElabM Term := do
    let ts ← gs.mapM fun g => do `(by $(← tac g):tactic)
    liftTermElabM <| cases ts
  elabCommand <| ← `(theorem $g : graph $C = ⟨$(quote G.calls), $(quote G.unreadable)⟩ := by
    decreases_graph $C)
  elabCommand <| ← `(theorem $(id "reads") : Reads $C $D $F $name where
    group := $(← proofs fun _ => `(tactic| (rw [$g:ident]; decide +kernel)))
    bound := rfl
    measure := $(← proofs fun f => `(tactic| (
      show Except.map Measure.tuple (translate $C $D $f) = _
      decreases_measure $C $D $f $g)))
    contract := $(← proofs fun f => `(tactic| (
      show recSpecContract $C $f = _
      decreases_contract $C $f))))

end Solidity.DecreasesSpec
