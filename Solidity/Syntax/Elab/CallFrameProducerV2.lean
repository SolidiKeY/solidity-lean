import Solidity.Syntax.Elab.Arms
import Solidity.Syntax.Elab.CallFrameTrace

/-! Additive call producer using the result-retaining recursive frame runner.
The core and memo wrapper preserve the complete frozen computations for every
callback and call argument. This is not yet a caller-occurrence or public
partial-elaborator theorem. The copied core keeps the frozen dispatch and
allocation branches unchanged; only its local recursive frame runner differs. -/
namespace Solidity.ElabCallTrace

open Semantics

/-- The existing call result, before adding any occurrence information. -/
abbrev CallResult (C : Contract) :=
  SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)

/-- Both mutable layers of a caller or lowering computation. -/
abbrev MutableState := (ECtx × Nat) × CallMemo

/-- Execution data for the first checked frame of a newly initiated recursive
call. This record supplies no success certificate: occurrence must be proved
from the traced caller's execution, not assumed from these fields. The caller
and contract indices are distinct, preserving the legacy fallback lookup. -/
structure FirstFrameEvent (C : Contract) where
  alias : String
  declaration : FunDecl
  callerIndex : Nat
  contractIndex : Nat
  «renaming» : List (String × String)
  parameterNames : List Var
  returnNames : List Var
  calleeLocals : ECtx
  loweringScope : ElabScope
  beforeLower : MutableState
  loweredRaw : List RawStmt
  afterLower : MutableState
  frameContext : Ctx
  frameInput : RecursiveFrameInput C frameContext
  frameOutput : RecursiveFrameOutput C frameContext

/-- Package a checked frame. Header lookup and lowering snapshots are supplied
by the caller; this constructor makes no assertion about their provenance. -/
def FirstFrameEvent.ofFrame {C : Contract} {F : Ctx}
    (d : FunDecl) (callerIndex contractIndex : Nat) (ρ : List (String × String))
    (loweringScope : ElabScope) (beforeLower afterLower : MutableState)
    (input : RecursiveFrameInput C F) (output : RecursiveFrameOutput C F) :
    FirstFrameEvent C :=
  { alias := input.alias, declaration := d, callerIndex, contractIndex, «renaming» := ρ,
    parameterNames := input.params, returnNames := input.rets, calleeLocals := input.locals,
    loweringScope, beforeLower, loweredRaw := input.raw, afterLower,
    frameContext := F, frameInput := input, frameOutput := output }

/-- Retain the output of the same eager first-frame check beside its original
lazy thunk. No second frame run is performed to manufacture an event. Supplied
header/lowering data still require a later caller-occurrence proof. -/
def checkFirstFrameEvent {C : Contract} {F : Ctx} [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (callerIndex contractIndex : Nat) (ρ : List (String × String))
    (loweringScope : ElabScope) (beforeLower afterLower : MutableState) :
    ElabM ((Unit → Prog C F F) × FirstFrameEvent C) :=
  (fun checked => (checked.1,
    FirstFrameEvent.ofFrame d callerIndex contractIndex ρ loweringScope beforeLower afterLower
      (input (recDepth - 1) (fun _ => Prog.recBase)) checked.2)) <$>
    checkFirstRecursiveFrame stmt input

/-- Forgetting the event preserves the complete computation for every callback,
including errors, caller states and the unchanged lazy thunk. -/
theorem checkFirstFrameEvent_erase {C : Contract} {F : Ctx} [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (callerIndex contractIndex : Nat) (ρ : List (String × String))
    (loweringScope : ElabScope) (beforeLower afterLower : MutableState) :
    Prod.fst <$> checkFirstFrameEvent stmt input d callerIndex contractIndex ρ
      loweringScope beforeLower afterLower =
      Prod.fst <$> checkFirstRecursiveFrame stmt input := by
  simp only [checkFirstFrameEvent, Functor.map_map]

/-- A successful packaged execution identifies the actual first checked output
and caller state. Header/lowering arguments are recorded, not certified here. -/
theorem checkFirstFrameEvent_success {C : Contract} {F : Ctx} [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (d : FunDecl) (callerIndex contractIndex : Nat) (ρ : List (String × String))
    (loweringScope : ElabScope) (beforeLower afterLower : MutableState)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo)
    (thunk : Unit → Prog C F F) (event : FirstFrameEvent C)
    (afterLocals : ECtx × Nat) (afterMemo : CallMemo)
    (h : (((checkFirstFrameEvent stmt input d callerIndex contractIndex ρ
      loweringScope beforeLower afterLower).run sc).run locals).run memo =
        .ok (((thunk, event), afterLocals), afterMemo)) :
    ∃ output, runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) =
        .ok output ∧
      afterLocals = (locals.1, output.afterLocals.2) ∧ afterMemo = memo ∧
      thunk = recursiveFrameThunk stmt input ∧
      event = FirstFrameEvent.ofFrame d callerIndex contractIndex ρ loweringScope
        beforeLower afterLower (input (recDepth - 1) (fun _ => Prog.recBase)) output := by
  change Except.map (fun v => (((v.1.1.1,
    FirstFrameEvent.ofFrame d callerIndex contractIndex ρ loweringScope beforeLower afterLower
      (input (recDepth - 1) (fun _ => Prog.recBase)) v.1.1.2), v.1.2), v.2))
      ((((checkFirstRecursiveFrame stmt input).run sc).run locals).run memo) =
        .ok (((thunk, event), afterLocals), afterMemo) at h
  cases hc : (((checkFirstRecursiveFrame stmt input).run sc).run locals).run memo with
  | error err => simp only [hc, Except.map, reduceCtorEq] at h
  | ok checked =>
    rcases checked with ⟨⟨⟨checkedThunk, output⟩, checkedLocals⟩, checkedMemo⟩
    simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨ht, he⟩, hl⟩, hm⟩
    subst checkedThunk checkedLocals checkedMemo
    obtain ⟨hrun, hlocals, hmemo, hthunk⟩ :=
      (checkFirstRecursiveFrame_eq_ok_iff stmt input sc locals memo thunk output
        afterLocals afterMemo).mp hc
    exact ⟨output, hrun, hlocals, hmemo, hthunk, he.symm⟩

/-- Observe the actual lowering computation without rerunning it. Both mutable
layers are recorded before and after the same action, including its scope. -/
def observeCallLowering (action : ElabM (List RawStmt)) :
    ElabM (List RawStmt × ElabScope × MutableState × MutableState) :=
  fun sc locals memo => (action sc locals memo).map fun result =>
    (((result.1.1, sc, (locals, memo), (result.1.2, result.2)), result.1.2), result.2)

/-- Discarding snapshots preserves every success, error and final state. -/
theorem observeCallLowering_erase (action : ElabM (List RawStmt)) :
    Prod.fst <$> observeCallLowering action = action := by
  funext sc locals memo
  cases hr : action sc locals memo <;>
    simp only [Functor.map, StateT.map, Bind.bind, Pure.pure, StateT.bind,
      StateT.pure, observeCallLowering, hr, Except.map, Except.bind, Except.pure]

/-- Snapshot fields are forced by the one successful lowering execution; they
cannot be chosen independently of its reader and mutable layers. -/
theorem observeCallLowering_success (action : ElabM (List RawStmt))
    (sc observedScope : ElabScope) (locals afterLocals : ECtx × Nat)
    (memo afterMemo : CallMemo) (body : List RawStmt) (before after : MutableState)
    (h : observeCallLowering action sc locals memo =
      .ok (((body, observedScope, before, after), afterLocals), afterMemo)) :
    observedScope = sc ∧ before = (locals, memo) ∧ after = (afterLocals, afterMemo) ∧
      action sc locals memo = .ok ((body, afterLocals), afterMemo) := by
  unfold observeCallLowering at h
  cases hr : action sc locals memo with
  | error err => simp only [hr, Except.map, reduceCtorEq] at h
  | ok result =>
    rcases result with ⟨⟨raw, finalLocals⟩, finalMemo⟩
    simp only [hr, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨hb, hs, hbefore, hafter⟩, hl⟩, hm⟩
    subst raw finalLocals finalMemo observedScope before after
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Assemble the original return-kind call while retaining only the event from
its actual frame maker. Nonrecursive assembly records no first-frame event. -/
def assembleCallTrace {C : Contract} [FreshNames]
    (f : String) (ps : Ctx) (Γs : NCtx) (as : Args C Γs.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C)
    (recBody : Option (Nat × ((F : Ctx) → List Var →
      ElabM ((Unit → Prog C F F) × Option (FirstFrameEvent C))))) :
    ElabM (SStmt C × Option (FirstFrameEvent C)) := do
  match kind with
    | .none =>
      -- several returns of a call that is a statement: declared on entry, at
      -- their defaults
      let (decls, _) ← mrets.foldlM (fun (acc : SProg C × NCtx) (r, t) => match t with
        | .mem R _ => do
          let ⟨hm⟩ ← ElabM.lift (memOk R)
          match hd : (Ty.ref R).defaultOkS with
          | true => pure (acc.1 ++ [.of acc.2 (.declMem R r none hd hm)], (r, .mem R) :: acc.2)
          | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
        | .val p _ _ => pure (acc.1 ++ [.of acc.2 (.declLocal p r none)], (r, .val p) :: acc.2)
        | _ => throw s!"internal: {f}'s return {r} is neither a value nor in memory")
        ([], ECtx.toNCtx Γp)
      match recBody with
      | some (n, mk) => (fun checked => (.of Γs (.callRec f n as .none checked.1), checked.2)) <$> mk ([] ++ ps) as.names
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain as.names ([] ++ ps) (decls ++ P))
        pure (.of Γs (.call f as .none b), none)
    | .val p r =>
      let res' ← match res with
        | some (x, _) => do pure (some (← ElabM.lift (Γs.idx x (.val p))))
        | none => pure none
      match recBody with
      | some (n, mk) =>
        (fun checked => (.of Γs (.callRec f n as (.val p r res') checked.1), checked.2)) <$> mk ([.val p] ++ ps) (r :: as.names)
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.val p] ++ ps) P)
        pure (.of Γs (.call f as (.val p r res') b), none)
    | .rets l =>
      let ⟨ρs, bs⟩ ← ElabM.lift (RetBinders.ofList l)
      match recBody with
      | some (n, mk) =>
        (fun checked => (.of Γs (.callRec f n as (.rets bs) checked.1), checked.2)) <$> mk (ρs ++ ps) (bs.names ++ as.names)
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain (bs.names ++ as.names) (ρs ++ ps) P)
        pure (.of Γs (.call f as (.rets bs) b), none)
    | .mem R r =>
      -- a memory return variable: declared on entry, a fresh default object
      let ⟨hm⟩ ← ElabM.lift (memOk R)
      match hd : (Ty.ref R).defaultOkS with
      | true =>
        match recBody with
        | some (n, mk) =>
          (fun checked => (.of Γs (.callRec f n as (.mem R r hd hm) checked.1), checked.2)) <$> mk ([.mem R] ++ ps) (r :: as.names)
        | none =>
          let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.mem R] ++ ps) P)
          pure (.of Γs (.call f as (.mem R r hd hm) b), none)
      | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
    | .storage R r =>
      match recBody with
      | some (n, mk) =>
        (fun checked => (.of Γs (.callRec f n as (.storage R r) checked.1), checked.2)) <$> mk ([.alias R] ++ ps) (r :: as.names)
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.alias R] ++ ps) P)
        pure (.of Γs (.call f as (.storage R r) b), none)

/-- Erasure of return-kind assembly, including all default-value, placement and
return-index failures. The right side is the unchanged legacy assembly body. -/
theorem assembleCallTrace_erase {C : Contract} [FreshNames]
    (f : String) (ps : Ctx) (Γs : NCtx) (as : Args C Γs.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C)
    (recBody : Option (Nat × ((F : Ctx) → List Var →
      ElabM ((Unit → Prog C F F) × Option (FirstFrameEvent C))))) :
    Prod.fst <$> assembleCallTrace f ps Γs as kind res Γp mrets P recBody =
      (do
        let recBody : Option (Nat × ((F : Ctx) → List Var →
            ElabM (Unit → Prog C F F))) := recBody.map fun body =>
          (body.1, fun F ns => Prod.fst <$> body.2 F ns)
        match kind with
          | .none =>
            -- several returns of a call that is a statement: declared on entry, at
            -- their defaults
            let (decls, _) ← mrets.foldlM (fun (acc : SProg C × NCtx) (r, t) => match t with
              | .mem R _ => do
                let ⟨hm⟩ ← ElabM.lift (memOk R)
                match hd : (Ty.ref R).defaultOkS with
                | true => pure (acc.1 ++ [.of acc.2 (.declMem R r none hd hm)], (r, .mem R) :: acc.2)
                | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
              | .val p _ _ => pure (acc.1 ++ [.of acc.2 (.declLocal p r none)], (r, .val p) :: acc.2)
              | _ => throw s!"internal: {f}'s return {r} is neither a value nor in memory")
              ([], ECtx.toNCtx Γp)
            match recBody with
            | some (n, mk) => pure (.of Γs (.callRec f n as .none (← mk ([] ++ ps) as.names)))
            | none =>
              let ⟨_, b⟩ ← ElabM.lift (SProg.chain as.names ([] ++ ps) (decls ++ P))
              pure (.of Γs (.call f as .none b))
          | .val p r =>
            let res' ← match res with
              | some (x, _) => do pure (some (← ElabM.lift (Γs.idx x (.val p))))
              | none => pure none
            match recBody with
            | some (n, mk) =>
              pure (.of Γs (.callRec f n as (.val p r res') (← mk ([.val p] ++ ps) (r :: as.names))))
            | none =>
              let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.val p] ++ ps) P)
              pure (.of Γs (.call f as (.val p r res') b))
          | .rets l =>
            let ⟨ρs, bs⟩ ← ElabM.lift (RetBinders.ofList l)
            match recBody with
            | some (n, mk) =>
              pure (.of Γs (.callRec f n as (.rets bs) (← mk (ρs ++ ps) (bs.names ++ as.names))))
            | none =>
              let ⟨_, b⟩ ← ElabM.lift (SProg.chain (bs.names ++ as.names) (ρs ++ ps) P)
              pure (.of Γs (.call f as (.rets bs) b))
          | .mem R r =>
            -- a memory return variable: declared on entry, a fresh default object
            let ⟨hm⟩ ← ElabM.lift (memOk R)
            match hd : (Ty.ref R).defaultOkS with
            | true =>
              match recBody with
              | some (n, mk) =>
                pure (.of Γs (.callRec f n as (.mem R r hd hm) (← mk ([.mem R] ++ ps) (r :: as.names))))
              | none =>
                let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.mem R] ++ ps) P)
                pure (.of Γs (.call f as (.mem R r hd hm) b))
            | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
          | .storage R r =>
            match recBody with
            | some (n, mk) =>
              pure (.of Γs (.callRec f n as (.storage R r) (← mk ([.alias R] ++ ps) (r :: as.names))))
            | none =>
              let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.alias R] ++ ps) P)
              pure (.of Γs (.call f as (.storage R r) b))
) := by
  cases kind <;> cases recBody <;>
    simp only [assembleCallTrace, Option.map, map_bind, Functor.map_map,
      map_pure, bind_map_left, map_eq_pure_bind, bind_assoc, pure_bind]
  case val.none =>
    cases res <;> simp only [bind_assoc, pure_bind]
  case val.some =>
    cases res <;> simp only [bind_assoc, pure_bind]
  all_goals
    apply bind_congr
    intro memoryOk
    split <;> (try simp only [bind_assoc, pure_bind]) <;> rfl

variable (C : Contract) [FreshNames]

/-- The versioned call core, using the result-retaining recursive frame runner. -/
def elabCallRetCoreV2 (rc : ElabRec C) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat := 256) (targets : Bool := false) (ctor : Bool := false) (resNew : Bool := false)
    (selfFrame : Bool := false) :
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) := do
  let fnDispatch := @ElabRec.fnDispatch C rc
  let callValue := @ElabRec.callValue C rc
  let elabStmtsP := @ElabRec.elabStmtsP C rc
  let funs := (← read).funs
  -- a call through a value that is not a name (`callValue`)
  if !ctor && f == callValueName then
    let h :: args := args | throw "internal: a call through a value with no callee"
    if targets then throw s!"{h.toStr}(…): a call through a function value in a tuple assignment"
    if res.isNone && ((fnTyOfExpr C (← ctx) h).bind fnParts?).any (fun (_, rs, ext) =>
        !ext && (match rs with | [r] => fnMemRet C r | _ => false)) then
      let some ty := fnTyOfExpr C (← ctx) h | throw "missing memory function type"
      return ((← rc.fnMemoryDispatch h ty args).1, none, [])
    return (← callValue h args res resW resNew, none, [])
  -- a call through a function value (`fnDispatch`)
  if !ctor && funs.all (·.1 != f) then
    if let some ty := fnTyOf? C (← ctx) f then
      if targets then throw s!"{f}(…): a call through a function value in a tuple assignment"
      if res.isNone && (fnParts? ty).any (fun (_, rs, ext) => !ext && (match rs with | [r] => fnMemRet C r | _ => false)) then
        return ((← rc.fnMemoryDispatch (.name f) ty args).1, none, [])
      return (← fnDispatch f ty args res resW resNew, none, [])
  let selfFrame := selfFrame || (← read).selfFrame
  -- a call of a recursive function whose body is being elaborated: the frame
  -- below, its names the frame's (`ElabScope.recs`)
  let recs := (← read).recs
  let site := if ctor then none else recs.find? (·.name == f)
  let recursive := !ctor && (site.isSome || isRecursiveC C f)
  -- the callee and the functions its body may call: the constructor (`elabCtor`)
  -- may call every function, a function those declared before it, and a
  -- recursive function those it is mutually recursive with too
  let (d, scope) ← if ctor then pure (C.ctor.getD { params := [], body := [] }, C.funs) else
    let some i := funs.findIdx? (·.1 == f) | throw s!"{f} is not a function declared before this one"
    let d := (funs[i]?.map (·.2)).getD default
    if recursive then
      let j := (C.funs.findIdx? (·.1 == f)).getD 0
      let partners := recPartnersC C f
      pure (d, C.funs.take j ++ (C.funs.drop j).filter (partners.contains ·.1))
    else pure (d, funs.take i)
  -- the names of function type a call may go through (`calldataCheck`)
  let fnValues : List (String × String) :=
    d.params.filterMap (fun (n, _) => (fnRow? d.widths n).map (n, ·)) ++
    d.body.flatMap (RawStmt.flatMapDeep fun s => match s with
      | .decl (.named t) x _ => if fnTy? t then [(x, t)] else []
      | _ => []) ++
    C.vars.filterMap (fun (n, _) => (fnRow? C.widths n).map (n, ·))
  ElabM.lift (calldataCheck scope 8 d.calldataParams d.refRets d.body fnValues)
  -- a recursive function's frame is one context, `rs ++ ps`, at every call:
  -- a call of several returns returns to its targets (`CallRet.rets`)
  if recursive && d.rets.length > 1 && !targets then
    throw s!"{f} is recursive and returns several values: call it in a tuple assignment"
  -- a parameter's or return variable's name: fresh, or the recursive frame's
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
  -- the callee's locals are numbered from here to `k₁` (`ElabScope.inlined`)
  let k₀ := (← get).2
  let mut targs : (ps : Ctx) × Args C Γn.ctx ps := ⟨[], .nil⟩
  let mut ρ : List (String × String) := []
  -- the frame: the parameters, then the return variables, each newest first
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
    -- a void call with targets (a void function's obligation, `f(x̄)@C;`)
    -- is a `FunctionBodyStatement` all the same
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
      -- declared in the caller's context too (`CallRet.rets`): fresh at
      -- every call, a recursive one's too; a memory one a fresh default
      -- object on entry, its pointer what the caller's target reads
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
  -- the body: at a recursive function's call in its own body, the frame
  -- below (`ElabScope.recs`); for a recursive function, its body elaborated
  -- per frame, lazily (`recUnroll`, `Stmt.callRec`); otherwise inlined
  let mut P : SProg C := []
  let mut recBody : Option (Nat × ((F : Ctx) → List Var → ElabM (Unit → Prog C F F))) := none
  if let some rf := site then
    recBody := some (rf.depth, fun F _ =>
      if rf.below.frame == F then pure (rf.below.get C F)
      else throw s!"internal: {f}'s recursive frame has another context")
  else if recursive then
    let body ← calleeBody C d ρ ctor selfFrame Γf
    let k₁ := (← get).2
    recBody := some (recDepth, fun F ns => do
      let sc ← read
      let frame (n : Nat) (bt : Unit → Prog C F F) : Except String (Prog C F F × Nat) :=
        (runRecursiveFrame elabStmtsP
          { alias := f, params := pnames, rets := rnames, raw := body,
            outer := sc, funs := scope, selfFrame := selfFrame, locals := Γf,
            start := k₀, afterLowerCounter := k₁, placementNames := ns,
            depth := n, below := bt }).map RecursiveFrameOutput.erase
      -- elaborated once here, for its errors and the names it takes
      let (_, kEnd) ← ElabM.lift (frame (recDepth - 1) fun _ => Prog.recBase)
      modify fun (Γc, _) => (Γc, kEnd)
      pure fun _ => recUnroll Prog.recBase
        (fun n bt => match frame n bt with
          | .ok (Q, _) => Q
          -- unreachable (a frame elaborates as the one checked above);
          -- were it reached, a panic, which no modality accepts
          | .error _ => .cons (.assert (.simple (.bool false))) .nil) recDepth)
  else
    P ← inlinedBody C rc f d ρ (!ctor && !targets && d.endsWithCall) ctor selfFrame scope k₀ Γ Γf
  -- the call's context: the caller's, with `res` pushed when the statement
  -- before the call declares it
  let ⟨ps, as⟩ := targs
  let Γs : NCtx := match res with
    | some (x, p) => if resNew then (x, .val p) :: Γn else Γn
    | none => Γn
  let as := as.wk (← ElabM.lift (Γn.wkTo Γs))
  let call : SStmt C ← match kind with
    | .none =>
      -- several returns of a call that is a statement: declared on entry, at
      -- their defaults
      let (decls, _) ← mrets.foldlM (fun (acc : SProg C × NCtx) (r, t) => match t with
        | .mem R _ => do
          let ⟨hm⟩ ← ElabM.lift (memOk R)
          match hd : (Ty.ref R).defaultOkS with
          | true => pure (acc.1 ++ [.of acc.2 (.declMem R r none hd hm)], (r, .mem R) :: acc.2)
          | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
        | .val p _ _ => pure (acc.1 ++ [.of acc.2 (.declLocal p r none)], (r, .val p) :: acc.2)
        | _ => throw s!"internal: {f}'s return {r} is neither a value nor in memory")
        ([], ECtx.toNCtx Γp)
      match recBody with
      | some (n, mk) => pure (.of Γs (.callRec f n as .none (← mk ([] ++ ps) as.names)))
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain as.names ([] ++ ps) (decls ++ P))
        pure (.of Γs (.call f as .none b))
    | .val p r =>
      let res' ← match res with
        | some (x, _) => do pure (some (← ElabM.lift (Γs.idx x (.val p))))
        | none => pure none
      match recBody with
      | some (n, mk) =>
        pure (.of Γs (.callRec f n as (.val p r res') (← mk ([.val p] ++ ps) (r :: as.names))))
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.val p] ++ ps) P)
        pure (.of Γs (.call f as (.val p r res') b))
    | .rets l =>
      let ⟨ρs, bs⟩ ← ElabM.lift (RetBinders.ofList l)
      match recBody with
      | some (n, mk) =>
        pure (.of Γs (.callRec f n as (.rets bs) (← mk (ρs ++ ps) (bs.names ++ as.names))))
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain (bs.names ++ as.names) (ρs ++ ps) P)
        pure (.of Γs (.call f as (.rets bs) b))
    | .mem R r =>
      -- a memory return variable: declared on entry, a fresh default object
      let ⟨hm⟩ ← ElabM.lift (memOk R)
      match hd : (Ty.ref R).defaultOkS with
      | true =>
        match recBody with
        | some (n, mk) =>
          pure (.of Γs (.callRec f n as (.mem R r hd hm) (← mk ([.mem R] ++ ps) (r :: as.names))))
        | none =>
          let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.mem R] ++ ps) P)
          pure (.of Γs (.call f as (.mem R r hd hm) b))
      | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
    | .storage R r =>
      match recBody with
      | some (n, mk) =>
        pure (.of Γs (.callRec f n as (.storage R r) (← mk ([.alias R] ++ ps) (r :: as.names))))
      | none =>
        let ⟨_, b⟩ ← ElabM.lift (SProg.chain (r :: as.names) ([.alias R] ++ ps) P)
        pure (.of Γs (.call f as (.storage R r) b))
  unless as.separated Γs.names do throw s!"{f}: an argument reads a parameter"
  -- Instrument only the external entry's source body, not the adapter's ABI
  -- decoder or encoder. Nested bodies are traversed here once; their scopes
  -- have top=false. Exact-data lowering never changes the caller environment.
  let sc ← read
  let call := if sc.retainFailureData && sc.top then
    { call with s := call.s.withPanics } else call
  -- after a repeated callee, the caller's numbering goes on from where it was
  pure ([call], mret.map fun (R, r, storage) => (Γs, R, r, storage), mrets)

/-- `elabCallRet`, outside its `mutual` block (`elabRec`).  A callee all of
whose locals end with the call (not recursive, not the constructor, no
return variable left in the caller) has its locals numbered from where its
first call's were (`CallMemo`), so that its body is one term at every call. -/
def elabCallRetWithV2 (rc : ElabRec C) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat := 256) (targets : Bool := false) (ctor : Bool := false) (resNew : Bool := false)
    (selfFrame : Bool := false) :
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) := do
  let sc ← read
  let shared := !ctor && !targets && sc.recs.all (·.name != f) && !isRecursiveC C f &&
    ((sc.funs.find? (·.1 == f)).map (·.2.endsWithCall)).getD false
  let entry ← CallMemo.enter shared f (selfFrame || sc.selfFrame)
  let r ← elabCallRetCoreV2 C rc f args res resW targets ctor resNew selfFrame
  CallMemo.leave entry
  pure r

/-- Equality of complete reader/state/error computations, for arbitrary callbacks.
Both eagerly checked and lazily unrolled recursive frames use exact erasure. -/
theorem elabCallRetCoreV2_eq (rc : ElabRec C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool) :
    elabCallRetCoreV2 C rc f args res resW targets ctor resNew selfFrame =
      elabCallRetCore C rc f args res resW targets ctor resNew selfFrame := by
  unfold elabCallRetCoreV2 elabCallRetCore
  simp (config := { zeta := false }) only [runRecursiveFrame_erase, RecursiveFrameInput.scope]
  rfl

/-- The memo wrapper preserves both mutable state layers and failures, with no
successful-run assumption and the same arbitrary recursive callback record. -/
theorem elabCallRetWithV2_eq (rc : ElabRec C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool) :
    elabCallRetWithV2 C rc f args res resW targets ctor resNew selfFrame =
      elabCallRetWith C rc f args res resW targets ctor resNew selfFrame := by
  unfold elabCallRetWithV2 elabCallRetWith
  simp only [elabCallRetCoreV2_eq]

end Solidity.ElabCallTrace

namespace Solidity

/-! ## Indexed recursive frames, version 2

These carriers retain the contract and frame indices instead of recovering
them through the opaque legacy accessor. Erasure below exposes the stored
payload; it supplies no equation for `RecThunk.get`. -/

/-- A lazy recursive body at its actual contract and frame. -/
structure RecThunkV2 (C : Contract) (F : Ctx) where
  thunk : Unit → Prog C F F

/-- Read the stored thunk without evaluating its body. -/
def RecThunkV2.get {C : Contract} {F : Ctx} (r : RecThunkV2 C F) :
    Unit → Prog C F F := r.thunk

/-- Transport only the frame index; the contract stays fixed. -/
def RecThunkV2.castFrame {C : Contract} {G F : Ctx} (h : G = F)
    (r : RecThunkV2 C G) : RecThunkV2 C F := h ▸ r

/-- Forget indices by retaining them beside the exact typed payload. -/
def RecThunkV2.toLegacy {C : Contract} {F : Ctx} (r : RecThunkV2 C F) : RecThunk :=
  ⟨C, F, r.thunk⟩

/-- A recursive call reads exactly the supplied lazy body. -/
theorem RecThunkV2.get_mk {C : Contract} {F : Ctx} (t : Unit → Prog C F F) :
    (RecThunkV2.mk t).get = t := rfl

/-- Keeping a recursive call's frame requires no transport. -/
theorem RecThunkV2.castFrame_rfl {C : Contract} {F : Ctx} (r : RecThunkV2 C F) :
    r.castFrame rfl = r := rfl

/-- Two successive frame identifications preserve the same recursive body. -/
theorem RecThunkV2.castFrame_trans {C : Contract} {F G H : Ctx}
    (r : RecThunkV2 C F) (h : F = G) (k : G = H) :
    (r.castFrame h).castFrame k = r.castFrame (h.trans k) := by
  cases h
  cases k
  rfl

/-- Erasure retains a recursive body's actual contract. -/
theorem RecThunkV2.toLegacy_ctr {C : Contract} {F : Ctx} (r : RecThunkV2 C F) :
    r.toLegacy.ctr = C := rfl

/-- Erasure retains a recursive body's actual frame. -/
theorem RecThunkV2.toLegacy_frame {C : Contract} {F : Ctx} (r : RecThunkV2 C F) :
    r.toLegacy.frame = F := rfl

/-- Erasure retains the payload, independently of the opaque legacy getter. -/
theorem RecThunkV2.toLegacy_thunk {C : Contract} {F : Ctx} (r : RecThunkV2 C F) :
    r.toLegacy.thunk = r.get := rfl

/-- Recursive frame metadata with the current contract retained in its type. -/
structure RecFrameV2 (C : Contract) where
  name : String
  params : List Var
  rets : List Var
  depth : Nat
  frame : Ctx
  below : RecThunkV2 C frame

/-- Erase a frame while retaining all metadata and its typed payload. -/
def RecFrameV2.toLegacy {C : Contract} (rf : RecFrameV2 C) : RecFrame :=
  { name := rf.name, params := rf.params, rets := rf.rets, depth := rf.depth,
    below := rf.below.toLegacy }

/-- The legacy Boolean frame guard tests precisely the transported index. -/
theorem RecFrameV2.frame_guard {C : Contract} (rf : RecFrameV2 C) (F : Ctx) :
    (rf.toLegacy.below.frame == F) = true ↔ rf.frame = F := by
  exact beq_iff_eq

/-- A recursive-site lookup preserves the existing frame mismatch error.
There is no contract test: the contract is already the carrier's index. -/
def RecFrameV2.getAt {C : Contract} (f : String) (rf : RecFrameV2 C) (F : Ctx) :
    Except String (Unit → Prog C F F) :=
  if h : rf.frame = F then .ok ((rf.below.castFrame h).get)
  else .error s!"internal: {f}'s recursive frame has another context"

/-- Matching frames return the transported thunk, still unevaluated. -/
theorem RecFrameV2.getAt_eq {C : Contract} (f : String) (rf : RecFrameV2 C)
    (F : Ctx) (h : rf.frame = F) :
    rf.getAt f F = .ok ((rf.below.castFrame h).get) := by
  simp only [getAt, h, dite_true]

/-- A mismatching frame returns exactly the existing refusal string. -/
theorem RecFrameV2.getAt_ne {C : Contract} (f : String) (rf : RecFrameV2 C)
    (F : Ctx) (h : rf.frame ≠ F) :
    rf.getAt f F = .error s!"internal: {f}'s recursive frame has another context" := by
  simp only [getAt, h, dite_false]

/-- Erasing a recursive frame retains all metadata and its exact lazy payload. -/
example {C : Contract} (rf : RecFrameV2 C) :
    let erased := RecFrameV2.toLegacy rf
    (erased.name, erased.params, erased.rets, erased.depth) =
      (rf.name, rf.params, rf.rets, rf.depth) ∧
    erased.below = RecThunkV2.toLegacy rf.below ∧
    erased.below.ctr = C ∧ erased.below.frame = rf.frame ∧
    erased.below.thunk = rf.below.get :=
  ⟨rfl, rfl, RecThunkV2.toLegacy_ctr rf.below, RecThunkV2.toLegacy_frame rf.below,
    RecThunkV2.toLegacy_thunk rf.below⟩

/-- A round trip through another frame retains the function, without forcing it. -/
example {C : Contract} {F G : Ctx} (t : Unit → Prog C F F) (h : F = G) :
    (((RecThunkV2.mk t).castFrame h).castFrame h.symm).get = t := by
  rw [RecThunkV2.castFrame_trans]
  have hh : h.trans h.symm = (rfl : F = F) := Subsingleton.elim _ _
  rw [hh, RecThunkV2.castFrame_rfl, RecThunkV2.get_mk]

/-- A concrete frame accepts its own context and refuses a different one,
using the caller's name in the refusal rather than the stored frame's name. -/
example {C : Contract} (t : Unit → Prog C [] []) :
    let rf : RecFrameV2 C :=
      { name := "stored", params := [], rets := [], depth := 3, frame := [], below := ⟨t⟩ }
    rf.getAt "caller" [] = .ok t ∧
      rf.getAt "caller" [.old] =
        .error "internal: caller's recursive frame has another context" := by
  let rf : RecFrameV2 C :=
    { name := "stored", params := [], rets := [], depth := 3, frame := [], below := ⟨t⟩ }
  change rf.getAt "caller" [] = .ok t ∧ rf.getAt "caller" [.old] = _
  have h : rf.frame = [] := (RecFrameV2.frame_guard rf []).mp rfl
  constructor
  · rw [RecFrameV2.getAt_eq _ _ _ h]
    rfl
  · exact RecFrameV2.getAt_ne _ _ _ (by intro h; cases h)

/-! ## Shared callee bodies, version 2

The frozen `CallMemo` erases each recorded body and its contract, and its
logical `body?` is `none` while the compiled one reads the body back. This store
keeps the contract as its index and the bodies typed, so reading back is one
definition for both readings. No elaborator uses it yet. -/

/-- The bodies elaborated for contract `C`, by key and first index, newest first. -/
structure CallBodiesV2 (C : Contract) where
  bodies : List ((String × Nat) × (SProg C × Nat)) := []

/-- The body recorded under the key and first index, with the index after it. -/
def CallBodiesV2.body? {C : Contract} (key : String) (k₀ : Nat) (m : CallBodiesV2 C) :
    Option (SProg C × Nat) := Semantics.lookupBy (key, k₀) m.bodies

/-- Record a body; an earlier record under the same key and index is shadowed. -/
def CallBodiesV2.setBody {C : Contract} (key : String) (k₀ : Nat) (P : SProg C) (kEnd : Nat)
    (m : CallBodiesV2 C) : CallBodiesV2 C := ⟨((key, k₀), (P, kEnd)) :: m.bodies⟩

/-- A recorded body is read back, with its end index. -/
theorem CallBodiesV2.body?_setBody {C : Contract} (key : String) (k₀ : Nat) (P : SProg C)
    (kEnd : Nat) (m : CallBodiesV2 C) :
    (m.setBody key k₀ P kEnd).body? key k₀ = some (P, kEnd) := by
  simp only [body?, setBody, Semantics.lookupBy, if_true]

/-- Recording under another key or index leaves a read unchanged. -/
theorem CallBodiesV2.body?_setBody_ne {C : Contract} {key key' : String} {k₀ k₀' : Nat}
    (h : (key', k₀') ≠ (key, k₀)) (P : SProg C) (kEnd : Nat) (m : CallBodiesV2 C) :
    (m.setBody key k₀ P kEnd).body? key' k₀' = m.body? key' k₀' := by
  simp only [body?, setBody, Semantics.lookupBy, h, if_false]

/-- The empty store has no body; after a first call records one, a second call
of the same callee from the same index reads it back, and another index does not. -/
example {C : Contract} (P : SProg C) :
    let m := (({} : CallBodiesV2 C).setBody "f|false" 3 P 7)
    ({} : CallBodiesV2 C).body? "f|false" 3 = none ∧ m.body? "f|false" 3 = some (P, 7) ∧
      m.body? "f|false" 4 = none :=
  ⟨rfl, CallBodiesV2.body?_setBody "f|false" 3 P 7 {},
    (CallBodiesV2.body?_setBody_ne (by decide) P 7 {}).trans rfl⟩

end Solidity
