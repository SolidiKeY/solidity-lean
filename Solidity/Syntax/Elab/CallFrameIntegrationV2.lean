import Solidity.Syntax.Elab.CallFrameProducerV2

/-! Integrate V2 lowering and frame observers into the callback-parametric call
core. Only freshly checked recursive frames emit events; public elaborator
identification remains a separate projection obligation. -/
namespace Solidity.ElabCallTrace
open Semantics
variable (C : Contract) [FreshNames]

/-- The unchanged post-assembly separation check and panic instrumentation. -/
def finishCallResultV2 (f : String) (Γs : NCtx) {ps : Ctx}
    (as : Args C Γs.ctx ps) (mret : Option (RefTy × Var × Bool))
    (mrets : List (Var × LocalTy)) (call : SStmt C) : ElabM (CallResult C) := do
  unless as.separated Γs.names do throw s!"{f}: an argument reads a parameter"
  let sc ← read
  let call := if sc.retainFailureData && sc.top then
    { call with s := call.s.withPanics } else call
  pure ([call], mret.map fun (R, r, storage) => (Γs, R, r, storage), mrets)

/-- Retain the actual checked recursive event alongside the original call result. -/
def elabCallRetCoreTraceV2 (rc : ElabRec C) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat := 256) (targets : Bool := false) (ctor : Bool := false) (resNew : Bool := false)
    (selfFrame : Bool := false) :
    ElabM (CallResult C × Option (FirstFrameEvent C)) := do
  let fnDispatch := @ElabRec.fnDispatch C rc
  let callValue := @ElabRec.callValue C rc
  let elabStmtsP := @ElabRec.elabStmtsP C rc
  let funs := (← read).funs
  if !ctor && f == callValueName then
    let h :: args := args | throw "internal: a call through a value with no callee"
    if targets then throw s!"{h.toStr}(…): a call through a function value in a tuple assignment"
    if res.isNone && ((fnTyOfExpr C (← ctx) h).bind fnParts?).any (fun (_, rs, ext) =>
        !ext && (match rs with | [r] => fnMemRet C r | _ => false)) then
      let some ty := fnTyOfExpr C (← ctx) h | throw "missing memory function type"
      return (((← rc.fnMemoryDispatch h ty args).1, none, []), none)
    return ((← callValue h args res resW resNew, none, []), none)
  if !ctor && funs.all (·.1 != f) then
    if let some ty := fnTyOf? C (← ctx) f then
      if targets then throw s!"{f}(…): a call through a function value in a tuple assignment"
      if res.isNone && (fnParts? ty).any (fun (_, rs, ext) => !ext && (match rs with | [r] => fnMemRet C r | _ => false)) then
        return (((← rc.fnMemoryDispatch (.name f) ty args).1, none, []), none)
      return ((← fnDispatch f ty args res resW resNew, none, []), none)
  let selfFrame := selfFrame || (← read).selfFrame
  let recs := (← read).recs
  let site := if ctor then none else recs.find? (·.name == f)
  let recursive := !ctor && (site.isSome || isRecursiveC C f)
  let (d, scope) ← if ctor then pure (C.ctor.getD { params := [], body := [] }, C.funs) else
    let some i := funs.findIdx? (·.1 == f) | throw s!"{f} is not a function declared before this one"
    let d := (funs[i]?.map (·.2)).getD default
    if recursive then
      let j := (C.funs.findIdx? (·.1 == f)).getD 0
      let partners := recPartnersC C f
      pure (d, C.funs.take j ++ (C.funs.drop j).filter (partners.contains ·.1))
    else pure (d, funs.take i)
  let fnValues : List (String × String) :=
    d.params.filterMap (fun (n, _) => (fnRow? d.widths n).map (n, ·)) ++
    d.body.flatMap (RawStmt.flatMapDeep fun s => match s with
      | .decl (.named t) x _ => if fnTy? t then [(x, t)] else []
      | _ => []) ++
    C.vars.filterMap (fun (n, _) => (fnRow? C.widths n).map (n, ·))
  ElabM.lift (calldataCheck scope 8 d.calldataParams d.refRets d.body fnValues)
  if recursive && d.rets.length > 1 && !targets then
    throw s!"{f} is recursive and returns several values: call it in a tuple assignment"
  let pickName (base : String) (frameNames : RecFrame → List Var) (j : Nat) : ElabM Var :=
    match site with
    | some rf => match (frameNames rf)[j]? with
      | some x => pure x
      | none => throw s!"internal: {f}'s recursive frame has no name {j}"
    | none => freshCapture base
  unless d.params.length == args.length do
    throw s!"{f} takes {d.params.length} arguments, not {args.length}"
  let Γ ← ctx
  let Γn ← nctx
  let k₀ := (← get).2
  let mut targs : (ps : Ctx) × Args C Γn.ctx ps := ⟨[], .nil⟩
  let mut ρ : List (String × String) := []
  let mut Γp : ECtx := []
  let mut pj := 0
  let mut pnames : List Var := []
  for ((n, T), a) in d.params.zip args do
    match T with
    | .prim p =>
      if (lookupBy n d.paramLocs).isSome then
        throw s!"{f}: data location on value parameter {n}"
      let w := (lookupBy n d.widths).getD 256
      ElabM.lift (fitCheck C Γ p w a)
      let e ← checkIn C Γn p a
      let x ← pickName "se" (·.params) pj
      pnames := pnames ++ [x]
      targs := ⟨_, targs.2.snoc p x e⟩
      ρ := (n, toString x) :: ρ
      Γp := (toString x, .val p w (shapeUnder d.widths n)) :: Γp
    | .ref R =>
      match lookupBy n d.paramLocs with
      | some .storage =>
        ElabM.lift (shapeCheck C Γ (shapeUnder d.widths n) a)
        let e ← ElabM.lift (checkPath C Γn (.ref R) a)
        let x ← pickName "sp" (·.params) pj
        pnames := pnames ++ [x]
        targs := ⟨_, targs.2.snocStorage R x e⟩
        ρ := (n, toString x) :: ρ
        Γp := (toString x, .alias R (shapeUnder d.widths n)) :: Γp
      | some .memory | some .calldata =>
        ElabM.lift (shapeCheck C Γ (shapeUnder d.widths n) a)
        let e ← ElabM.lift (checkMPath C Γn (.ref R) a)
        let x ← pickName "mv" (·.params) pj
        pnames := pnames ++ [x]
        targs := ⟨_, targs.2.snocMemory R x e⟩
        ρ := (n, toString x) :: ρ
        Γp := (toString x, .mem R (shapeUnder d.widths n)) :: Γp
      | none => throw s!"{f}: reference parameter {n} needs a data location"
    pj := pj + 1
  let mut mret : Option (RefTy × Var × Bool) := none
  let mut mrets : List (Var × LocalTy) := []
  let mut Γr : ECtx := []
  let kind ← match d.rets, res with
    | [], none => pure (if targets then RetKind.rets [] else RetKind.none)
    | [], some _ => throw s!"{f} returns no value"
    | [(n, .ref R)], none => do
      if targets then throw s!"{f} returns a {Ty.ref R}, which a tuple assignment does not take"
      if d.retMem && d.retStorage then throw s!"{f}: its return has two data locations"
      if d.retStorage then
        let r ← freshCapture "sp"
        ρ := (n, toString r) :: ρ
        Γr := [(toString r, .alias R (shapeUnder d.widths n))]
        mret := some ⟨R, r, true⟩
        pure (RetKind.storage R r)
      else
        unless d.retMem do throw s!"{f}: its return of reference type {Ty.ref R} needs `memory` or `storage`"
        let r ← freshCapture "mv"
        ρ := (n, toString r) :: ρ
        Γr := [(toString r, .mem R (shapeUnder d.widths n))]
        mret := some ⟨R, r, false⟩
        pure (RetKind.mem R r)
    | [(_, .ref R)], some (_, q) => throw s!"{f} returns a reference {Ty.ref R}, not a {q.toStr}"
    | [(n, .prim p)], res => do
      if d.retMem then throw s!"{f}: `memory` on its return of value type {p.toStr}"
      if d.retStorage then throw s!"{f}: `storage` on its return of value type {p.toStr}"
      if let some (_, q) := res then
        unless q = p do throw s!"{f} returns a {p.toStr}, not a {q.toStr}"
      let w := (lookupBy n d.widths).getD 256
      if resW < w then throw s!"{f} returns a {tyName p w}, where a {tyName p resW} is expected"
      let r ← pickName "se" (·.rets) 0
      ρ := (n, toString r) :: ρ
      Γr := [(toString r, .val p w (shapeUnder d.widths n))]
      if targets then
        mrets := [(r, .val p w (shapeUnder d.widths n))]
        pure (RetKind.rets [(.val p, r)])
      else pure (RetKind.val p r)
    | rs, some _ => throw s!"{f} returns {rs.length} values, which a tuple assignment takes"
    | rs, none => do
      if d.retMem && d.retStorage then
        throw s!"{f}: a return's data location does not match its type (a reference return \
          needs `memory`, a value return none)"
      if d.retStorage then throw s!"{f}: `storage` on a return of a function of several returns"
      for (n, T) in rs do
        match T with
        | .prim p =>
          let w := (lookupBy n d.widths).getD 256
          let r ← freshCapture "se"
          ρ := (n, toString r) :: ρ
          Γr := (toString r, .val p w (shapeUnder d.widths n)) :: Γr
          mrets := mrets ++ [(r, .val p w (shapeUnder d.widths n))]
        | .ref R =>
          unless d.retMem do
            throw s!"{f}: its return {n} of reference type {Ty.ref R} needs `memory`"
          if recursive then
            throw s!"{f} is recursive and returns a memory value among several"
          let r ← freshCapture "mv"
          ρ := (n, toString r) :: ρ
          Γr := (toString r, .mem R (shapeUnder d.widths n)) :: Γr
          mrets := mrets ++ [(r, .mem R (shapeUnder d.widths n))]
      if targets then pure (RetKind.rets (mrets.map fun (r, t) => (t.toLTy, r)))
      else pure RetKind.none
  let Γf := Γr ++ Γp
  let rnames : List Var := match kind with
    | .val _ r | .mem _ r | .storage _ r => [r]
    | .rets l => l.map (·.2)
    | .none => []
  let mut P : SProg C := []
  let mut recBody : Option (Nat × ((F : Ctx) → List Var →
      ElabM ((Unit → Prog C F F) × Option (FirstFrameEvent C)))) := none
  if let some rf := site then
    recBody := some (rf.depth, fun F _ =>
      if rf.below.frame == F then pure (rf.below.get C F, none)
      else throw s!"internal: {f}'s recursive frame has another context")
  else if recursive then
    let (body, loweringScope, beforeLower, afterLower) ←
      observeCallLowering (calleeBody C d ρ ctor selfFrame Γf)
    let k₁ := (← get).2
    recBody := some (recDepth, fun F ns => do
      let sc ← read
      (fun checked => (checked.1, some checked.2)) <$>
        checkFirstFrameEvent elabStmtsP
          (fun n bt =>
            { alias := f, params := pnames, rets := rnames, raw := body,
              outer := sc, funs := scope, selfFrame := selfFrame, locals := Γf,
              start := k₀, afterLowerCounter := k₁, placementNames := ns,
              depth := n, below := bt })
          d ((funs.findIdx? (·.1 == f)).getD 0)
          ((C.funs.findIdx? (·.1 == f)).getD 0) ρ
          loweringScope beforeLower afterLower)
  else
    P ← inlinedBody C rc f d ρ (!ctor && !targets && d.endsWithCall) ctor selfFrame scope k₀ Γ Γf
  let ⟨ps, as⟩ := targs
  let Γs : NCtx := match res with
    | some (x, p) => if resNew then (x, .val p) :: Γn else Γn
    | none => Γn
  let as := as.wk (← ElabM.lift (Γn.wkTo Γs))
  let checked ← assembleCallTrace f ps Γs as kind res Γp mrets P recBody
  (fun result => (result, checked.2)) <$>
    finishCallResultV2 C f Γs as mret mrets checked.1

/-- Erasure of the complete traced core, for arbitrary recursive callbacks. -/
theorem elabCallRetCoreTraceV2_erase (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (resW : Nat)
    (targets ctor resNew selfFrame : Bool) :
    Prod.fst <$> elabCallRetCoreTraceV2 C rc f args res resW targets ctor resNew selfFrame =
      elabCallRetCore C rc f args res resW targets ctor resNew selfFrame := by
  rw [← elabCallRetCoreV2_eq]
  unfold elabCallRetCoreTraceV2 elabCallRetCoreV2
  -- Keep the compiler continuations shared within the existing proof budget.
  extract_lets dispatch value stmts rho0 gp0 pj0 pnames0 mret0 mrets0 P0 rbT jT partners rbU jU
  simp -zeta only [map_bind]
  with_reducible apply bind_congr
  intro sc
  extract_lets funs namedT dispatchT namedU dispatchU
  have hn : ∀ u, Prod.fst <$> namedT u = namedU u := by
    intro u
    simp -zeta only [namedT, namedU, map_bind]
    clear_value namedT namedU dispatchT dispatchU
    with_reducible apply bind_congr
    intro selfScope
    extract_lets self
    simp -zeta only [map_bind]
    with_reducible apply bind_congr
    intro recScope
    extract_lets recs siteT recursiveT pickT selectedT siteU recursiveU pickU selectedU
    have hs : ∀ ds, Prod.fst <$> selectedT ds = selectedU ds := by
      intro ds
      simp -zeta only [selectedT, selectedU, map_bind]
      clear_value selectedT selectedU
      extract_lets valuesT paramsT arityT valuesU paramsU arityU
      have hp : ∀ u, Prod.fst <$> paramsT u = paramsU u := by
        intro u
        simp -zeta only [paramsT, paramsU, map_bind]
        clear_value paramsT paramsU arityT arityU
        with_reducible apply bind_congr
        intro Γ
        with_reducible apply bind_congr
        intro Γn
        with_reducible apply bind_congr
        intro initial
        extract_lets k0 targs0 iterT ΓsT iterU ΓsU
        simp -zeta only [map_bind]
        apply bind_congr
        intro params
        extract_lets finishT finishU
        have hf : ∀ mr mrs gr rho kind,
            Prod.fst <$> finishT mr mrs gr rho kind = finishU mr mrs gr rho kind := by
          intro mr mrs gr rho kind
          simp -zeta only [finishT, finishU]
          clear_value finishT finishU
          extract_lets Γf rnamesT assembleT rnamesU assembleU
          have hj : ∀ P rb u, Prod.fst <$> assembleT P rb u =
              assembleU P (rb.map fun b => (b.1, fun F ns => Prod.fst <$> b.2 F ns)) u := by
            intro P rb u
            simp -zeta only [assembleT, assembleU, map_bind, Functor.map_map, id_map']
            apply bind_congr
            intro wk
            extract_lets asT asU postU
            simp -zeta only [map_bind, Functor.map_map, id_map']
            rw [← bind_map_left Prod.fst
              (assembleCallTrace f _ _ _ kind res _ mrs P rb)
              (finishCallResultV2 C f _ _ mr mrs), assembleCallTrace_erase]
            cases kind <;> cases rb <;>
              simp only [Option.map, bind_assoc, pure_bind, finishCallResultV2, postU]
            all_goals first
              | rfl
              | (cases res <;> (try simp only [bind_assoc, pure_bind]) <;> rfl)
              | (apply bind_congr; intro ok; split <;> (try simp only [bind_assoc, pure_bind]) <;> rfl)
          clear_value assembleT assembleU
          have hsite : siteT = siteU := rfl
          have hrec : recursiveT = recursiveU := rfl
          simp only [← hsite, ← hrec, map_bind, pure_bind]
          cases siteT with
          | none =>
            simp only [map_bind, pure_bind, hj, Option.map]
            split
            · simp only [map_bind, hj, Option.map, Functor.map_map,
                checkFirstFrameEvent_erase, checkFirstRecursiveFrame_erase]
              conv => rhs; rw [← observeCallLowering_erase (calleeBody C ds.fst rho ctor self Γf)]
              simp only [bind_map_left]
              rfl
            · simp only [map_bind, hj, rbT, rbU, Option.map]
          | some rf =>
            simp only [map_bind, pure_bind, hj, Option.map]
            apply congrArg (fun mk => assembleU P0 (some (rf.depth, mk)) PUnit.unit)
            funext F ns
            split <;> rfl
        clear_value finishT finishU
        split <;> (try simp only [map_bind, map_pure, pure_bind, hf, *]) <;> (try rfl)
        all_goals
          cases hm : ds.fst.retMem <;> cases hs : ds.fst.retStorage <;> cases targets <;>
            simp only [hm, hs, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ite_true, ite_false, map_bind, map_pure, pure_bind, hf] <;> (try rfl)
        all_goals split <;> (try simp only [map_bind, map_pure, pure_bind, hf, *]) <;> (try rfl)
        all_goals split <;> (try simp only [map_bind, map_pure, pure_bind, hf, *]) <;> (try rfl)
        all_goals split <;> (try simp only [map_bind, map_pure, pure_bind, hf, *]) <;> (try rfl)

      clear_value paramsT paramsU
      have ha : ∀ u, Prod.fst <$> arityT u = arityU u := by
        intro u
        simp only [arityT, arityU]
        repeat' first
          | simp only [map_bind, map_pure, pure_bind, *]
          | (with_reducible apply bind_congr; intro x)
          | split
          | contradiction
          | rfl
      clear_value arityT arityU
      repeat' first
        | simp only [map_bind, map_pure, pure_bind, *]
        | (with_reducible apply bind_congr; intro x)
        | split
        | contradiction
        | rfl
    clear_value selectedT selectedU
    repeat' first
      | simp only [map_bind, map_pure, pure_bind, *]
      | (with_reducible apply bind_congr; intro x)
      | split
      | contradiction
      | rfl
  clear_value namedT namedU
  have hd : ∀ u, Prod.fst <$> dispatchT u = dispatchU u := by
    intro u
    simp -zeta only [dispatchT, dispatchU]
    repeat' first
      | simp only [map_bind, map_pure, pure_bind, *]
      | (with_reducible apply bind_congr; intro x)
      | split
      | contradiction
      | rfl
  clear_value dispatchT dispatchU
  repeat' first
    | simp only [map_bind, map_pure, pure_bind, *]
    | (with_reducible apply bind_congr; intro x)
    | split
    | contradiction
    | rfl

/-- Memo entry and exit surround the same traced core computation. -/
def elabCallRetWithTraceV2 (rc : ElabRec C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat := 256) (targets : Bool := false)
    (ctor : Bool := false) (resNew : Bool := false) (selfFrame : Bool := false) :
    ElabM (CallResult C × Option (FirstFrameEvent C)) := do
  let sc ← read
  let shared := !ctor && !targets && sc.recs.all (·.name != f) && !isRecursiveC C f &&
    ((sc.funs.find? (·.1 == f)).map (·.2.endsWithCall)).getD false
  let entry ← CallMemo.enter shared f (selfFrame || sc.selfFrame)
  let r ← elabCallRetCoreTraceV2 C rc f args res resW targets ctor resNew selfFrame
  CallMemo.leave entry
  pure r

/- Export kernel-checked reflexivity equations from the actual bodies, avoiding
another transcription of the dispatch/argument prefix. -/
open Lean Meta Elab.Command in
run_cmd liftTermElabM do
  for (source, name) in
      [(``elabCallRetCoreTraceV2, `Solidity.ElabCallTrace.elabCallRetCoreTraceV2_integration_eq),
       (``elabCallRetWithTraceV2, `Solidity.ElabCallTrace.elabCallRetWithTraceV2_integration_eq)] do
    let info ← getConstInfoDefn source
    let lhs := mkConst source (info.levelParams.map Level.param)
    addDecl (.thmDecl {
      name := name
      levelParams := info.levelParams
      type := (← mkEq lhs info.value)
      value := (← mkEqRefl lhs) })
    addDocStringCore name
      "Exact integrated control-flow equation, exported for occurrence, recursive and public-projection proofs."

/-- Forgetting events preserves memo entry/exit, all failures and both final
mutable states, with no restriction on the callback record. -/
theorem elabCallRetWithTraceV2_erase (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (resW : Nat)
    (targets ctor resNew selfFrame : Bool) :
    Prod.fst <$> elabCallRetWithTraceV2 C rc f args res resW targets ctor resNew selfFrame =
      elabCallRetWith C rc f args res resW targets ctor resNew selfFrame := by
  rw [← elabCallRetWithV2_eq]
  unfold elabCallRetWithTraceV2 elabCallRetWithV2
  simp only [map_bind, map_pure]
  apply bind_congr
  intro sc
  apply bind_congr
  intro entry
  rw [← bind_map_left Prod.fst
    (elabCallRetCoreTraceV2 C rc f args res resW targets ctor resNew selfFrame)
    (fun r => do CallMemo.leave entry; pure r), elabCallRetCoreTraceV2_erase, elabCallRetCoreV2_eq]

/-- A successful traced wrapper contains the actual core execution between the
exact memo-entry and memo-exit computations, retaining both mutable layers. -/
theorem elabCallRetWithTraceV2_eq_ok_iff (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C × Option (FirstFrameEvent C)) :
    elabCallRetWithTraceV2 C rc f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ (entry : Option Nat × Nat) (enteredSt : ECtx × Nat) (enteredMemo : CallMemo)
          (coreSt : ECtx × Nat) (coreMemo : CallMemo),
        CallMemo.enter
          (!ctor && !targets && sc.recs.all (·.name != f) && !isRecursiveC C f &&
            ((sc.funs.find? (·.1 == f)).map (·.2.endsWithCall)).getD false)
          f (self || sc.selfFrame) sc st memo = .ok ((entry, enteredSt), enteredMemo) ∧
        elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self sc enteredSt
          enteredMemo = .ok ((out, coreSt), coreMemo) ∧
        CallMemo.leave entry sc coreSt coreMemo = .ok (((), finalSt), finalMemo) := by
  let shared := !ctor && !targets && sc.recs.all (·.name != f) && !isRecursiveC C f &&
    ((sc.funs.find? (·.1 == f)).map (·.2.endsWithCall)).getD false
  change ((CallMemo.enter shared f (self || sc.selfFrame) sc st memo).bind fun entered =>
    (elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self sc
      entered.1.2 entered.2).bind fun core =>
    (CallMemo.leave entered.1.1 sc core.1.2 core.2).bind fun finished =>
      .ok ((core.1.1, finished.1.2), finished.2)) = .ok ((out, finalSt), finalMemo) ↔ _
  constructor
  · intro h
    cases he : CallMemo.enter shared f (self || sc.selfFrame) sc st memo with
    | error err => simp only [he, Except.bind, reduceCtorEq] at h
    | ok entered =>
      rcases entered with ⟨⟨entry, enteredSt⟩, enteredMemo⟩
      simp only [he, Except.bind] at h
      cases hc : elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self sc
          enteredSt enteredMemo with
      | error err => simp only [hc, reduceCtorEq] at h
      | ok core =>
        rcases core with ⟨⟨coreOut, coreSt⟩, coreMemo⟩
        simp only [hc] at h
        cases hl : CallMemo.leave entry sc coreSt coreMemo with
        | error err => simp only [hl, reduceCtorEq] at h
        | ok finished =>
          rcases finished with ⟨⟨u, endSt⟩, endMemo⟩
          cases u
          simp only [hl, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨ho, hs⟩, hm⟩
          subst coreOut endSt endMemo
          exact ⟨entry, enteredSt, enteredMemo, coreSt, coreMemo, rfl, hc, hl⟩
  · rintro ⟨entry, enteredSt, enteredMemo, coreSt, coreMemo, he, hc, hl⟩
    simp only [shared, he, Except.bind, hc, hl]

omit [FreshNames] in
/-- Erasing a returned component preserves exactly the successful computation's
value and both final mutable layers. -/
private theorem fst_map_eq_ok_iff {α β : Type} (action : ElabM (α × β))
    (sc : ElabScope) (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo) (a : α) :
    (Prod.fst <$> action) sc st memo = .ok ((a, finalSt), finalMemo) ↔
      ∃ b, action sc st memo = .ok (((a, b), finalSt), finalMemo) := by
  change Except.map (fun v => ((v.1.1.1, v.1.2), v.2)) (action sc st memo) =
    .ok ((a, finalSt), finalMemo) ↔ _
  cases h : action sc st memo with
  | error err =>
    simp only [Except.map, reduceCtorEq]
    exact ⟨False.elim, fun ⟨_, h⟩ => h⟩
  | ok result =>
    rcases result with ⟨⟨⟨a', b⟩, st'⟩, memo'⟩
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hs⟩, hm⟩
      exact ⟨b, ⟨⟨⟨ha, rfl⟩, hs⟩, hm⟩⟩
    · rintro ⟨b', ⟨⟨⟨ha, _⟩, hs⟩, hm⟩⟩
      exact ⟨⟨ha, hs⟩, hm⟩

/-- An original core success has an actual traced execution with the same
result and final states. The optional event need not be present; its fields
require the traced producer's occurrence analysis. -/
theorem elabCallRetCore_eq_ok_iff_traceV2 (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C) :
    elabCallRetCore C rc f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ event, elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self
        sc st memo = .ok (((out, event), finalSt), finalMemo) := by
  rw [← elabCallRetCoreTraceV2_erase C rc f args res w targets ctor fresh self]
  exact fst_map_eq_ok_iff _ sc st finalSt memo finalMemo out

/-- An original memo-wrapper success has an actual traced execution with the
same result and final states. This makes no unconditional public-elaborator
identification and does not assert that a first-frame event is present. -/
theorem elabCallRetWith_eq_ok_iff_traceV2 (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C) :
    elabCallRetWith C rc f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ event, elabCallRetWithTraceV2 C rc f args res w targets ctor fresh self
        sc st memo = .ok (((out, event), finalSt), finalMemo) := by
  rw [← elabCallRetWithTraceV2_erase C rc f args res w targets ctor fresh self]
  exact fst_map_eq_ok_iff _ sc st finalSt memo finalMemo out

/-- Every failure of the original core is exactly a failure of the traced core
with the same message, for any callback record. -/
theorem elabCallRetCore_eq_error_iff_traceV2 (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (err : String) :
    elabCallRetCore C rc f args res w targets ctor fresh self sc st memo = .error err ↔
      elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self sc st memo =
        .error err := by
  rw [← elabCallRetCoreTraceV2_erase C rc f args res w targets ctor fresh self]
  change Except.map _ _ = _ ↔ _
  cases elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self sc st memo <;>
    simp [Except.map]

/-- Every failure of the original memo wrapper is exactly a failure of the
traced wrapper with the same message, for any callback record. -/
theorem elabCallRetWith_eq_error_iff_traceV2 (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (err : String) :
    elabCallRetWith C rc f args res w targets ctor fresh self sc st memo = .error err ↔
      elabCallRetWithTraceV2 C rc f args res w targets ctor fresh self sc st memo =
        .error err := by
  rw [← elabCallRetWithTraceV2_erase C rc f args res w targets ctor fresh self]
  change Except.map _ _ = _ ↔ _
  cases elabCallRetWithTraceV2 C rc f args res w targets ctor fresh self sc st memo <;>
    simp [Except.map]

/-- An original memo-wrapper success, in both directions, is the exact shared
predicate's `CallMemo.enter`, an actual traced core run with the same output,
and `CallMemo.leave` producing both final mutable layers. -/
theorem elabCallRetWith_eq_ok_iff_traceV2_decomp (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor fresh self : Bool) (sc : ElabScope) (st finalSt : ECtx × Nat)
    (memo finalMemo : CallMemo) (out : CallResult C) :
    elabCallRetWith C rc f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ (event : Option (FirstFrameEvent C)) (entry : Option Nat × Nat)
          (enteredSt : ECtx × Nat) (enteredMemo : CallMemo)
          (coreSt : ECtx × Nat) (coreMemo : CallMemo),
        CallMemo.enter
          (!ctor && !targets && sc.recs.all (·.name != f) && !isRecursiveC C f &&
            ((sc.funs.find? (·.1 == f)).map (·.2.endsWithCall)).getD false)
          f (self || sc.selfFrame) sc st memo = .ok ((entry, enteredSt), enteredMemo) ∧
        elabCallRetCoreTraceV2 C rc f args res w targets ctor fresh self sc enteredSt
          enteredMemo = .ok (((out, event), coreSt), coreMemo) ∧
        CallMemo.leave entry sc coreSt coreMemo = .ok (((), finalSt), finalMemo) := by
  rw [elabCallRetWith_eq_ok_iff_traceV2]
  constructor
  · rintro ⟨event, h⟩
    exact ⟨event, (elabCallRetWithTraceV2_eq_ok_iff C rc f args res w targets ctor fresh self
      sc st finalSt memo finalMemo _).1 h⟩
  · rintro ⟨event, rest⟩
    exact ⟨event, (elabCallRetWithTraceV2_eq_ok_iff C rc f args res w targets ctor fresh self
      sc st finalSt memo finalMemo _).2 rest⟩

end Solidity.ElabCallTrace
