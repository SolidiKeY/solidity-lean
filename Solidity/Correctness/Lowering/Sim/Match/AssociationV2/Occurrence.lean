import Solidity.Syntax.Elab.CallFrameProducerV2

/-! Exact local assembly laws for `Solidity.Goals.loweringBySimulation`.
These laws expose the actual helper computations, not accepted-domain coverage
or integration into a whole producer. An absent event can accompany `callRec`.
-/
namespace Solidity.Correctness.Lowering.Sim.AssociationV2.Occurrence

open Solidity.ElabCallTrace

/-- The dependent return slots selected by assembly, with its inline body. -/
structure Prepared (C : Contract) (Γ : NCtx) where
  slots : Ctx
  out : Ctx
  ret : CallRet Γ.ctx slots out
  body : SProg C

/-- The published assembly's validations, before choosing recursion or placement. -/
def prepare {C : Contract} [FreshNames] (f : String) (Γ : NCtx)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C) : ElabM (Prepared C Γ) := do
  match kind with
  | .none =>
    let (decls, _) ← mrets.foldlM (fun (acc : SProg C × NCtx) (r, t) => match t with
      | .mem R _ => do
        let ⟨hm⟩ ← ElabM.lift (memOk R)
        match hd : (Ty.ref R).defaultOkS with
        | true => pure (acc.1 ++ [.of acc.2 (.declMem R r none hd hm)], (r, .mem R) :: acc.2)
        | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
      | .val p _ _ => pure (acc.1 ++ [.of acc.2 (.declLocal p r none)], (r, .val p) :: acc.2)
      | _ => throw s!"internal: {f}'s return {r} is neither a value nor in memory")
      ([], ECtx.toNCtx Γp)
    pure ⟨[], Γ.ctx, .none, decls ++ P⟩
  | .val p r =>
    let target ← match res with
      | some (x, _) => do pure (some (← ElabM.lift (Γ.idx x (.val p))))
      | none => pure none
    pure ⟨[.val p], Γ.ctx, .val p r target, P⟩
  | .rets l =>
    let ⟨rs, bs⟩ ← ElabM.lift (RetBinders.ofList l)
    pure ⟨rs, rs ++ Γ.ctx, .rets bs, P⟩
  | .mem R r =>
    let ⟨hm⟩ ← ElabM.lift (memOk R)
    match hd : (Ty.ref R).defaultOkS with
    | true => pure ⟨[.mem R], .mem R :: Γ.ctx, .mem R r hd hm, P⟩
    | false => throw s!"{f} returns a {Ty.ref R}, whose default is not well-formed"
  | .storage R r => pure ⟨[.alias R], .alias R :: Γ.ctx, .storage R r, P⟩

abbrev Maker (C : Contract) := (F : Ctx) → List Var →
  ElabM ((Unit → Prog C F F) × Option (FirstFrameEvent C))

/-- Shared dispatch retains the very maker thunk in the emitted statement. -/
def dispatch {C : Contract} [FreshNames] (f : String) (ps : Ctx)
    (Γ : NCtx) (args : Args C Γ.ctx ps) (p : Prepared C Γ)
    (recursive : Option (Nat × Maker C)) : ElabM (SStmt C × Option (FirstFrameEvent C)) :=
  match recursive with
  | some (n, mk) =>
    (fun checked => (.of Γ (.callRec f n args p.ret checked.1), checked.2)) <$>
      mk (p.slots ++ ps) (p.ret.names ++ args.names)
  | none => do
    let ⟨_, block⟩ ← ElabM.lift (SProg.chain (p.ret.names ++ args.names) (p.slots ++ ps) p.body)
    pure (.of Γ (.call f args p.ret block), none)

/-- Universal computation equality: all five kinds, both branches, all errors
and both mutable state layers. No successful preparation is assumed. -/
theorem assemble_eq {C : Contract} [FreshNames] (f : String) (ps : Ctx)
    (Γ : NCtx) (args : Args C Γ.ctx ps) (kind : RetKind)
    (res : Option (Var × PrimTy)) (Γp : ECtx) (mrets : List (Var × LocalTy))
    (P : SProg C) (recursive : Option (Nat × Maker C)) :
    assembleCallTrace f ps Γ args kind res Γp mrets P recursive =
      (prepare f Γ kind res Γp mrets P >>= fun p => dispatch f ps Γ args p recursive) := by
  cases kind <;> cases recursive <;>
    simp only [assembleCallTrace, prepare, dispatch, bind_assoc, pure_bind, CallRet.names,
      List.nil_append, List.cons_append]
  case val.none => cases res <;> simp only [bind_assoc, pure_bind] <;> rfl
  case val.some => cases res <;> simp only [bind_assoc, pure_bind] <;> rfl
  all_goals try rfl
  all_goals
    apply bind_congr
    intro h
    split <;> split <;> (try simp_all) <;> rfl

variable {C : Contract} [FreshNames]

/-- Exact execution, including the preparation's intermediate mutable state. -/
theorem assemble_run (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C) (recursive : Option (Nat × Maker C))
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace f ps Γ args kind res Γp mrets P recursive sc locals memo =
      match prepare f Γ kind res Γp mrets P sc locals memo with
      | .error err => .error err
      | .ok ((p, ls), ms) => dispatch f ps Γ args p recursive sc ls ms := by
  rw [assemble_eq]
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  cases h : prepare f Γ kind res Γp mrets P sc locals memo with
  | error err => rfl
  | ok v => rcases v with ⟨⟨p, ls⟩, ms⟩; rfl

/-- Success is exactly preparation followed by dispatch, not an assumed event. -/
theorem assemble_success (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C) (recursive : Option (Nat × Maker C))
    (sc : ElabScope) (locals afterLocals : ECtx × Nat) (memo afterMemo : CallMemo)
    (call : SStmt C) (event : Option (FirstFrameEvent C)) :
    assembleCallTrace f ps Γ args kind res Γp mrets P recursive sc locals memo =
        .ok (((call, event), afterLocals), afterMemo) ↔
      ∃ p ls ms, prepare f Γ kind res Γp mrets P sc locals memo = .ok ((p, ls), ms) ∧
        dispatch f ps Γ args p recursive sc ls ms =
          .ok (((call, event), afterLocals), afterMemo) := by
  rw [assemble_run]
  cases h : prepare f Γ kind res Γp mrets P sc locals memo with
  | error err => simp
  | ok v => rcases v with ⟨⟨p, a, b⟩, ms⟩; simp [and_assoc]

/-- Errors retain their exact string and the failing stage. -/
theorem assemble_error (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C) (recursive : Option (Nat × Maker C))
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (err : String) :
    assembleCallTrace f ps Γ args kind res Γp mrets P recursive sc locals memo = .error err ↔
      prepare f Γ kind res Γp mrets P sc locals memo = .error err ∨
      ∃ p ls ms, prepare f Γ kind res Γp mrets P sc locals memo = .ok ((p, ls), ms) ∧
        dispatch f ps Γ args p recursive sc ls ms = .error err := by
  rw [assemble_run]
  cases h : prepare f Γ kind res Γp mrets P sc locals memo with
  | error e => simp
  | ok v => rcases v with ⟨⟨p, a, b⟩, ms⟩; simp [and_assoc]

/-- A recursive call contains precisely the thunk and optional event returned
by its maker at the selected dependent context and placement names. -/
theorem recursive_success (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (p : Prepared C Γ) (n : Nat) (mk : Maker C)
    (sc : ElabScope) (locals afterLocals : ECtx × Nat) (memo afterMemo : CallMemo)
    (call : SStmt C) (event : Option (FirstFrameEvent C)) :
    dispatch f ps Γ args p (some (n, mk)) sc locals memo =
        .ok (((call, event), afterLocals), afterMemo) ↔
      ∃ thunk, mk (p.slots ++ ps) (p.ret.names ++ args.names) sc locals memo =
        .ok (((thunk, event), afterLocals), afterMemo) ∧
        .of Γ (.callRec f n args p.ret thunk) = call := by
  change Except.map _ (mk _ _ sc locals memo) = _ ↔ _
  cases h : mk (p.slots ++ ps) (p.ret.names ++ args.names) sc locals memo with
  | error err => simp [Except.map]
  | ok v =>
    rcases v with ⟨⟨⟨thunk, ev⟩, ls⟩, ms⟩
    simp [Except.map, and_comm, and_left_comm]

/-- A nonrecursive call uses the actual placed block and returns no event. -/
theorem nonrecursive_success (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (p : Prepared C Γ) (sc : ElabScope) (locals afterLocals : ECtx × Nat)
    (memo afterMemo : CallMemo) (call : SStmt C) (event : Option (FirstFrameEvent C)) :
    dispatch f ps Γ args p none sc locals memo =
        .ok (((call, event), afterLocals), afterMemo) ↔
      ∃ placed : Blk C (p.slots ++ ps),
        SProg.chain (p.ret.names ++ args.names) (p.slots ++ ps) p.body = .ok placed ∧
        .of Γ (.call f args p.ret placed.2) = call ∧
        event = none ∧ afterLocals = locals ∧ afterMemo = memo := by
  cases h : SProg.chain (p.ret.names ++ args.names) (p.slots ++ ps) p.body with
  | error err =>
    simp [dispatch, ElabM.lift, Bind.bind, ReaderT.bind, StateT.bind, StateT.lift, h, Except.bind]
  | ok placed =>
    rcases placed with ⟨F, block⟩
    simp [dispatch, ElabM.lift, Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure,
      StateT.bind, StateT.pure, StateT.lift, h, Except.bind, Except.pure,
      eq_comm, and_comm, and_left_comm, and_assoc]

/-- Recursive dispatch preserves maker errors without manufacturing an event. -/
theorem recursive_error (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (p : Prepared C Γ) (n : Nat) (mk : Maker C)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (err : String) :
    dispatch f ps Γ args p (some (n, mk)) sc locals memo = .error err ↔
      mk (p.slots ++ ps) (p.ret.names ++ args.names) sc locals memo = .error err := by
  change Except.map _ (mk _ _ sc locals memo) = _ ↔ _
  cases mk (p.slots ++ ps) (p.ret.names ++ args.names) sc locals memo <;> simp [Except.map]

/-- Nonrecursive dispatch preserves the exact placement error. -/
theorem nonrecursive_error (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (p : Prepared C Γ) (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (err : String) :
    dispatch f ps Γ args p none sc locals memo = .error err ↔
      SProg.chain (p.ret.names ++ args.names) (p.slots ++ ps) p.body = .error err := by
  cases h : SProg.chain (p.ret.names ++ args.names) (p.slots ++ ps) p.body with
  | error err =>
    simp [dispatch, ElabM.lift, Bind.bind, ReaderT.bind, StateT.bind, StateT.lift, h, Except.bind]
  | ok placed =>
    rcases placed with ⟨F, block⟩
    simp [dispatch, ElabM.lift, Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure,
      StateT.bind, StateT.pure, StateT.lift, h, Except.bind, Except.pure,
      eq_comm]

/-- A successful nonrecursive assembly has no first-frame event, for every
return kind and every successful preparation and placement. -/
theorem nonrecursive_no_event (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C)
    (sc : ElabScope) (locals afterLocals : ECtx × Nat) (memo afterMemo : CallMemo)
    (call : SStmt C) (event : Option (FirstFrameEvent C))
    (h : assembleCallTrace f ps Γ args kind res Γp mrets P none sc locals memo =
      .ok (((call, event), afterLocals), afterMemo)) : event = none := by
  obtain ⟨p, ls, ms, _, hd⟩ :=
    (assemble_success f ps Γ args kind res Γp mrets P none sc locals afterLocals
      memo afterMemo call event).mp h
  obtain ⟨_, _, _, he, _, _⟩ :=
    (nonrecursive_success f ps Γ args p sc ls afterLocals ms afterMemo call event).mp hd
  exact he

/-- Checked-frame occurrence in the actual assembled call. The only local
hypotheses identify preparation, placement names and the selected maker computation; the event,
frame success, callback states, placement and installed lazy thunk are derived.
Header/lowering metadata are recorded, not certified as whole-producer runs. -/
theorem checked_occurrence (f : String) (ps : Ctx) (Γ : NCtx) (args : Args C Γ.ctx ps)
    (kind : RetKind) (res : Option (Var × PrimTy)) (Γp : ECtx)
    (mrets : List (Var × LocalTy)) (P : SProg C) (p : Prepared C Γ) (n : Nat) (mk : Maker C)
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C (p.slots ++ ps) (p.slots ++ ps)) →
      RecursiveFrameInput C (p.slots ++ ps))
    (d : FunDecl) (i j : Nat) (ρ : List (String × String))
    (loweringScope : ElabScope) (beforeLower afterLower : MutableState)
    (sc : ElabScope) (locals ls afterLocals : ECtx × Nat) (memo ms afterMemo : CallMemo)
    (call : SStmt C) (event : Option (FirstFrameEvent C))
    (hp : prepare f Γ kind res Γp mrets P sc locals memo = .ok ((p, ls), ms))
    (hnames : (input (recDepth - 1) (fun _ => Prog.recBase)).placementNames =
      p.ret.names ++ args.names)
    (hmk : mk (p.slots ++ ps) (p.ret.names ++ args.names) =
      (fun checked => (checked.1, some checked.2)) <$>
        checkFirstFrameEvent stmt input d i j ρ loweringScope beforeLower afterLower)
    (h : assembleCallTrace f ps Γ args kind res Γp mrets P (some (n, mk)) sc locals memo =
      .ok (((call, event), afterLocals), afterMemo)) :
    ∃ output,
      runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .ok output ∧
      stmt (input (recDepth - 1) (fun _ => Prog.recBase)).raw
        (input (recDepth - 1) (fun _ => Prog.recBase)).scope
        ((input (recDepth - 1) (fun _ => Prog.recBase)).locals,
          (input (recDepth - 1) (fun _ => Prog.recBase)).afterLowerCounter) {} =
          .ok ((output.elaborated, output.afterLocals), output.afterMemo) ∧
      SProg.chain (p.ret.names ++ args.names) (p.slots ++ ps) output.elaborated = .ok output.placed ∧
      afterLocals = (ls.1, output.afterLocals.2) ∧ afterMemo = ms ∧
      event = some (FirstFrameEvent.ofFrame d i j ρ loweringScope beforeLower afterLower
        (input (recDepth - 1) (fun _ => Prog.recBase)) output) ∧
      .of Γ (.callRec f n args p.ret (recursiveFrameThunk stmt input)) = call := by
  rw [assemble_run, hp] at h
  obtain ⟨thunk, hm, hcall⟩ :=
    (recursive_success f ps Γ args p n mk sc ls afterLocals ms afterMemo call event).mp h
  rw [hmk] at hm
  change Except.map (fun v => (((v.1.1.1, some v.1.1.2), v.1.2), v.2))
    (checkFirstFrameEvent stmt input d i j ρ loweringScope beforeLower afterLower sc ls ms) = _ at hm
  cases hc : checkFirstFrameEvent stmt input d i j ρ loweringScope beforeLower afterLower sc ls ms with
  | error err => simp only [hc, Except.map, reduceCtorEq] at hm
  | ok v =>
    rcases v with ⟨⟨⟨t, ev⟩, finalLocals⟩, finalMemo⟩
    simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨⟨ht, he⟩, hl⟩, hmem⟩
    subst thunk afterLocals afterMemo
    obtain ⟨output, hr, hls, hms, hthunk, hev⟩ :=
      checkFirstFrameEvent_success stmt input d i j ρ loweringScope beforeLower afterLower
        sc ls ms t ev finalLocals finalMemo hc
    obtain ⟨hstmt, hplace⟩ := (runRecursiveFrame_eq_ok_iff stmt _ output).mp hr
    rw [hnames] at hplace
    refine ⟨output, hr, hstmt, hplace, hls, hms, he.symm.trans (congrArg some hev), ?_⟩
    simpa only [hthunk] using hcall

end Solidity.Correctness.Lowering.Sim.AssociationV2.Occurrence
