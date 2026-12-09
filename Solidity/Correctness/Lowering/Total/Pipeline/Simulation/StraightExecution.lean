import Solidity.Source.AssumptionV2.Recursive
import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-! Exact straight-line statement executions (w3l-straight-execution). -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution
section Source
open Solidity.Source Solidity.Source.AssumptionV2
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ : RCtx}

/-- A scoped Source action: its result and globals, the outer locals kept. -/
theorem sub_bind_run {Γo Δ : RCtx} {α β : Type} (l : Locals E.layout Δ) (a : AM E Δ α)
    (next : α × Locals E.layout Δ → AM E Γo β) (outer : Locals E.layout Γo) (st : St E) :
    (AM.sub l a >>= next).run (outer, st) = match a.run (l, st) with
      | (.ok v, (l', st')) => (next (v, l')).run (outer, st')
      | (.error w, (_, st')) => (.error w, (outer, st')) := by
  rw [AM.run_bind]
  simp only [AM.sub, ExceptT.run, ExceptT.mk]
  rcases a (l, st) with ⟨_ | _, _, _⟩ <;> rfl

theorem expr_run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) {τ : STy} (e : RExpr E Γ τ)
    (l : Locals E.layout Γ) (outer : Locals E.layout []) (st : St E) {r l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (r, (l1, st1))) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.expr e) l).run
        (outer, st) = (r.map fun _ => Out.normal l1, (outer, st1)) := by
  simp only [StatementStep.old]
  rw [sub_bind_run, hexpr]
  cases r <;> rfl


/-- `T x;`: the zero value pushed on the actual locals and globals it leaves. -/
theorem declVar_run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) (τ : STy)
    (l : Locals E.layout Γ) (outer : Locals E.layout []) (st : St E) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.declVar τ) l).run
        (outer, st) = match (zeroVal (E := E) (Γ := Γ) n τ).run (l, st) with
      | (.ok v, (l', st')) => (.ok (.normal (.cons v l')), (outer, st'))
      | (.error w, (_, st')) => (.error (.source w), (outer, st')) := by
  simp only [StatementStep.old]
  rw [sub_bind_run]
  simp only [AM.lift, ExceptT.run, ExceptT.mk, AM.inject]
  rcases (zeroVal (E := E) (Γ := Γ) n τ) (l, st) with ⟨_ | _, _, _⟩ <;> rfl

/-- The rest of `T x = e;` from the initializer's result `r`, locals `l1` and globals `st1`. -/
def initFrom (F : Fr) (n : Nat) {σ : STy} (τ : STy) (outer : Locals E.layout [])
    (r : Except (AssumptionV2.Halt E) (RVal E.layout σ)) (l1 : Locals E.layout Γ) (st1 : St E) :
    Except (AssumptionV2.Halt E) (Source.Out E.layout Γ (τ :: Γ)) × AssumptionV2.State E [] :=
  match r with
  | .error w => (.error w, (outer, st1))
  | .ok rv => match (convRV F n τ rv >>= getV : EM E Γ _).run (l1, st1) with
    | (.ok v, (l2, st2)) => (.ok (.normal (.cons v l2)), (outer, st2))
    | (.error w, (_, st2)) => (.error (.source w), (outer, st2))

/-- `T x = e;`: the initializer's named result, then conversion and the push. -/
theorem declInit_run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) {σ τ : STy}
    (e : RExpr E Γ σ) (h : σ.implicit E.isBase E.mapFree τ = true)
    (l : Locals E.layout Γ) (outer : Locals E.layout []) (st : St E) {r l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (r, (l1, st1))) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.declInit e h) l).run
        (outer, st) = initFrom F n τ outer r l1 st1 := by
  simp only [StatementStep.old]
  rw [sub_bind_run, AM.run_bind, hexpr]
  cases r with
  | error w => rfl
  | ok rv =>
    simp only [initFrom, AM.lift, ExceptT.run, ExceptT.mk, AM.inject]
    rcases (convRV F n τ rv >>= getV : EM E Γ _) (l1, st1) with ⟨_ | _, _, _⟩ <;> rfl

/-- Every Source expression step passes the library-calldata gate first. -/
theorem withLibraryCalldata_run {α : Type} (known : Bool) (ty : STy) (action : AM E Γ α)
    (s : AssumptionV2.State E Γ) : (AM.withLibraryCalldata known ty action).run s =
      if known = false ∧ ty.containsCalldata = true then
        (.error (.source (.stuck "unsupported calldata observation")), s)
      else action.run s := by
  cases known <;> cases h : ty.containsCalldata <;>
    simp only [AM.withLibraryCalldata, h, Bool.false_eq_true, and_true, and_false, if_true,
      if_false, reduceCtorEq] <;> rfl

/-- The write after `l = e`'s operands, as `ExpressionStep.run` runs it. -/
def assignTail (F : Fr) (n : Nat) {τ : STy} (loc : Source.Loc E.layout Γ τ) (v : RVal E.layout τ) :
    AM E Γ (RVal E.layout τ) := do
  let x ← AM.lift (getV v)
  AM.lift (writeLoc F n loc x)
  return .val x

/-- The rest of `l = e` from the RHS result `r` (state `s1`) and location `rl` (state `s2`). -/
def assignFrom (F : Fr) (n : Nat) {τ : STy} (s1 s2 : AssumptionV2.State E Γ)
    (r : Except (AssumptionV2.Halt E) (RVal E.layout τ))
    (rl : Except (AssumptionV2.Halt E) (Source.Loc E.layout Γ τ)) : Result E Γ (RVal E.layout τ) :=
  match r with
  | .error w => (.error w, s1)
  | .ok v => match rl with
    | .error w => (.error w, s2)
    | .ok loc => (assignTail F n loc v).run s2

/-- `l = e` (to a local or to storage): RHS first, then the location, then the write. -/
theorem assign_run (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (calls : ExpressionCalls E)
    (path : List Nat) {τ : STy} (lv : RLVal E Γ τ) (rhs : RExpr E Γ τ)
    (s0 : AssumptionV2.State E Γ) {r s1 rl s2}
    (hrhs : (calls.arguments (path ++ [1]) (.expr rhs)).run s0 = (r, s1))
    (hloc : (calls.location (path ++ [0]) lv).run s1 = (rl, s2)) :
    (ExpressionStep.run G F n known calls path (.assign lv rhs)).run s0 =
      if known = false ∧ τ.containsCalldata = true then
        (.error (.source (.stuck "unsupported calldata observation")), s0)
      else assignFrom F n s1 s2 r rl := by
  simp only [ExpressionStep.run]; rw [withLibraryCalldata_run]
  split
  · rfl
  · rw [AM.run_bind, hrhs]
    cases r with
    | error w => rfl
    | ok v => simp only [assignFrom]; rw [AM.run_bind, hloc]; cases rl <;> rfl

/-- A local write: the actual locals updated, globals unchanged. -/
theorem assignTail_local (F : Fr) (n : Nat) {τ : STy} (i : Source.Idx Γ τ) (v : RVal E.layout τ)
    {x : Source.Val E.layout τ} (hv : v.get = .ok x) (l : Locals E.layout Γ) (st : St E) :
    (assignTail F n (.local i) v).run (l, st) = (.ok (.val x), (l.set i x, st)) := by
  simp only [assignTail, getV, hv]
  rfl

/-- A storage write: the actual Source store result, the value returned. -/
theorem assignTail_stor (F : Fr) (n : Nat) {τ : STy} (p : Source.SPath) (v : RVal E.layout τ)
    {x : Source.Val E.layout τ} (hv : v.get = .ok x) (s : AssumptionV2.State E Γ) :
    (assignTail F n (.stor p) v).run s =
      match ((if τ.byRef then storeVal F n τ p x else writeAt F p x : EM E Γ Unit)).run s with
      | (.ok _, s') => (.ok (.val x), s')
      | (.error w, s') => (.error (.source w), s') := by
  simp only [assignTail, getV, hv]
  change (AM.lift (writeLoc F n (.stor p) x) >>= fun _ => (pure (RVal.val x) : AM E Γ _)).run s = _
  rw [AM.run_bind]
  simp only [AM.lift, ExceptT.run, ExceptT.mk, AM.inject, writeLoc]
  rcases (if τ.byRef then storeVal F n τ p x else writeAt F p x : EM E Γ Unit) s with ⟨_ | _, _⟩ <;> rfl

/-- A failed value read halts before any write. -/
theorem assignTail_get_error (F : Fr) (n : Nat) {τ : STy} (loc : Source.Loc E.layout Γ τ)
    (v : RVal E.layout τ) {w : Halt} (hv : v.get = .error w) (s : AssumptionV2.State E Γ) :
    (assignTail F n loc v).run s = (.error (.source w), s) := by
  simp only [assignTail, getV, hv]
  rfl

/-- The read, operation and write after `l op= e`'s operands, as `ExpressionStep.run` runs them. -/
def compoundTail (F : Fr) (n : Nat) {τ σ : STy} (op : AssignOp) (loc : Source.Loc E.layout Γ τ)
    (v : RVal E.layout σ) : AM E Γ (RVal E.layout τ) := do
  let old ← AM.lift (readLoc F loc)
  let new ← match op.kind? with
    | some .shift =>
      AM.lift (EM.lift (shiftVal F.checked (if op = .shl then .shl else if op = .sar then .sar else .shr)
        (← AM.lift (EM.lift v.amount)) old))
    | _ => do
      let y ← AM.lift (getV (← AM.lift (convRV F n τ v)))
      AM.lift (EM.lift (binVal F.checked (AssignOp.binOp op) old y))
  AM.lift (writeLoc F n loc new)
  return .val new

/-- The rest of `l op= e` from the RHS result `r` (state `s1`) and location `rl` (state `s2`). -/
def compoundFrom (F : Fr) (n : Nat) {τ σ : STy} (op : AssignOp) (s1 s2 : AssumptionV2.State E Γ)
    (r : Except (AssumptionV2.Halt E) (RVal E.layout σ))
    (rl : Except (AssumptionV2.Halt E) (Source.Loc E.layout Γ τ)) : Result E Γ (RVal E.layout τ) :=
  match r with
  | .error w => (.error w, s1)
  | .ok v => match rl with
    | .error w => (.error w, s2)
    | .ok loc => (compoundTail F n op loc v).run s2

/-- `l op= e` (to a local or to storage): RHS first, then the location, the read and the write. -/
theorem compound_run (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (calls : ExpressionCalls E)
    (path : List Nat) {τ σ : STy} (op : AssignOp) (lv : RLVal E Γ τ) (rhs : RExpr E Γ σ)
    (h : op.fits E.isBase E.mapFree σ τ = true) (s0 : AssumptionV2.State E Γ) {r s1 rl s2}
    (hrhs : (calls.arguments (path ++ [1]) (.expr rhs)).run s0 = (r, s1))
    (hloc : (calls.location (path ++ [0]) lv).run s1 = (rl, s2)) :
    (ExpressionStep.run G F n known calls path (.compound op lv rhs h)).run s0 =
      if known = false ∧ τ.containsCalldata = true then
        (.error (.source (.stuck "unsupported calldata observation")), s0)
      else compoundFrom F n op s1 s2 r rl := by
  simp only [ExpressionStep.run]; rw [withLibraryCalldata_run]
  split
  · rfl
  · rw [AM.run_bind, hrhs]
    cases r with
    | error w => rfl
    | ok v => simp only [compoundFrom]; rw [AM.run_bind, hloc]; cases rl <;> rfl

end Source
section Intrinsic
open IntrinsicExhaustionSites
variable {C : Contract} {Γ Γ₁ : Ctx}

/-- An assignment or expression statement after its capture prefix `pre`: the
prefix, the write, then the capture temporaries dropped. -/
def captured (h : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (write : TStep C Γ₁ Γ₁) : TStep C Γ Γ :=
  TRun.block h (TRun.seq pre write)

/-- Complete result of a captured write: each halt of the prefix or the write, else the
written state with the temporaries dropped over the composed heap growth. -/
theorem captured_run (h : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (write : TStep C Γ₁ Γ₁)
    (σ : State C Γ) : captured h pre write σ = match pre σ with
      | .error e => .error e
      | .ok o => match write o.st with
        | .error e => .error e
        | .ok o' => .ok ⟨o'.st.drop h, o.ext.trans o'.ext⟩ := by
  unfold captured TRun.block TRun.seq
  cases pre σ with
  | error e => rfl
  | ok o => dsimp only; cases write o.st <;> simp only [Except.map]

theorem captured_ok (h : Ext Γ Γ₁) {pre : TStep C Γ Γ₁} {write : TStep C Γ₁ Γ₁} {σ : State C Γ}
    {o o'} (hpre : pre σ = .ok o) (hw : write o.st = .ok o') :
    captured h pre write σ = .ok ⟨o'.st.drop h, o.ext.trans o'.ext⟩ := by
  rw [captured_run, hpre]; simp only [hw]

/-- Failure in the prefix (revert, panic, exhaustion or divergence) is the statement's. -/
theorem captured_pre_error (h : Ext Γ Γ₁) {pre : TStep C Γ Γ₁} (write : TStep C Γ₁ Γ₁)
    {σ : State C Γ} {e} (hpre : pre σ = .error e) : captured h pre write σ = .error e := by
  rw [captured_run, hpre]

theorem captured_write_error (h : Ext Γ Γ₁) {pre : TStep C Γ Γ₁} {write : TStep C Γ₁ Γ₁}
    {σ : State C Γ} {o e} (hpre : pre σ = .ok o) (hw : write o.st = .error e) :
    captured h pre write σ = .error e := by
  rw [captured_run, hpre]; simp only [hw]

theorem captured_error_iff (h : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (write : TStep C Γ₁ Γ₁)
    (σ : State C Γ) (e : THalt) : captured h pre write σ = .error e ↔
      pre σ = .error e ∨ ∃ o, pre σ = .ok o ∧ write o.st = .error e := by
  rw [captured_run]
  cases hp : pre σ with
  | error e' => simp only [Except.error.injEq, reduceCtorEq, false_and, exists_false, or_false]
  | ok o =>
    cases hw : write o.st <;>
      simp only [Except.error.injEq, reduceCtorEq, false_or, Except.ok.injEq, exists_eq_left', hw]

/-- A write that cannot exhaust (`atomicNonproducer_ends`) leaves exhaustion to the prefix. -/
theorem captured_exhausted_iff (h : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (write : TStep C Γ₁ Γ₁)
    (hw : ∀ s, (write s).Ends) (σ : State C Γ) :
    captured h pre write σ = .error .exhausted ↔ pre σ = .error .exhausted := by
  rw [captured_error_iff]
  refine ⟨fun hc => hc.elim id fun ⟨o, _, he⟩ => absurd he (hw o.st).2, Or.inl⟩

/-- An expression statement: its capture prefix, temporaries dropped. -/
theorem exprStmt_run (h : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (σ : State C Γ) :
    captured h pre TRun.nil σ = (pre σ).map fun o => ⟨o.st.drop h, o.ext.trans (List.prefix_refl _)⟩ := by
  rw [captured_run]
  cases pre σ <;> rfl

/-- A declaration after its capture prefix: the new local pushed above the temporaries. -/
def declCaptured (pre : TStep C Γ Γ₁) (p : PrimTy) (init : Option (Val C Γ₁ p)) :
    TStep C Γ (.val p :: Γ₁) :=
  TRun.seq pre (TRun.declLocal p init)

theorem declCaptured_run (pre : TStep C Γ Γ₁) (p : PrimTy) (init : Option (Val C Γ₁ p))
    (σ : State C Γ) : declCaptured pre p init σ = match pre σ with
      | .error e => .error e
      | .ok o => match init with
        | none => .ok ⟨o.st.push (t := .val p) (PrimTy.dflt p), o.ext.trans (List.prefix_refl _)⟩
        | some v => (v.evalT o.st).map fun x =>
            ⟨o.st.push (t := .val p) x, o.ext.trans (List.prefix_refl _)⟩ := by
  unfold declCaptured TRun.seq
  cases pre σ with
  | error e => rfl
  | ok o =>
    cases init with
    | none => rfl
    | some v => dsimp only; cases hv : v.evalT o.st <;> simp only [hv, Except.map, TRun.declLocal, bind, Except.bind, pure, Except.pure]

theorem declCaptured_exhausted_iff (pre : TStep C Γ Γ₁) (p : PrimTy) (init : Option (Val C Γ₁ p))
    (σ : State C Γ) : declCaptured pre p init σ = .error .exhausted ↔ pre σ = .error .exhausted := by
  rw [declCaptured, seq_exhausted_iff]
  exact ⟨fun hc => hc.elim id fun ⟨o, _, he⟩ =>
    absurd he (atomicNonproducer_ends (.declLocal p (Var.ofName "x") init) trivial o.st).2, Or.inl⟩

/-! ### The writes: plain and compound, to locals and to storage -/

/-- `x = v` to a value local: the evaluated value set, nothing else changed. -/
theorem assignLocal_run {p : PrimTy} (i : Idx Γ (.val p)) (v : Val C Γ p) (σ : State C Γ) :
    TRun.assignLocal i v σ = (v.evalT σ).map fun x => ⟨σ.setLocal i x, List.prefix_refl _⟩ := by
  unfold TRun.assignLocal
  cases v.evalT σ <;> rfl

/-- `l = v` to storage: value, then the resolved place, then the store's write. -/
theorem assign_val_run {p : PrimTy} (l : Loc C Γ (.prim p)) (v : Val C Γ p) (σ : State C Γ) :
    TRun.assign l (.val v) σ = (v.evalT σ >>= fun x => l.resolveT σ >>= fun ref =>
      (TRes.ofOpt (σ.storage.write ref (.prim x))).map fun st =>
        ⟨σ.withStorage st, List.prefix_refl _⟩) := by
  simp only [TRun.assign, Src.valueT]
  cases v.evalT σ with
  | error => rfl
  | ok x =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases l.resolveT σ with
    | error => rfl
    | ok ref => cases TRes.ofOpt (σ.storage.write ref (.prim x)) <;> rfl

/-- `l op= v` (local or storage place): the value, then the place's checked store. -/
theorem opAssign_run {p : PrimTy} (op : BinOp) (l : OpLoc C Γ p) (v : Val C Γ p)
    (σ : State C Γ) : TRun.opAssign op l v σ = (v.evalT σ >>= l.storeT σ op) := rfl

/-- These writes never exhaust: a captured write exhausts exactly at its prefix. -/
theorem assignLocal_ends {p : PrimTy} (i : Idx Γ₁ (.val p)) (v : Val C Γ₁ p) (s : State C Γ₁) :
    (TRun.assignLocal i v s).Ends := atomicNonproducer_ends (.assignLocal i v) trivial s

theorem assign_ends {T : Ty} (l : Loc C Γ₁ T) (r : Src C Γ₁ T) (s : State C Γ₁) :
    (TRun.assign l r s).Ends := atomicNonproducer_ends (.assign l r) trivial s

theorem opAssign_ends {p : PrimTy} (op : BinOp) (hop : op.hasCompoundAssign = true)
    (hp : p.isNumeric = true) (l : OpLoc C Γ₁ p) (v : Val C Γ₁ p) (s : State C Γ₁) :
    (TRun.opAssign op l v s).Ends := atomicNonproducer_ends (.opAssign op hop hp l v) trivial s

end Intrinsic

/-! ## Both sides: `hexpr` names the Source expression result, `hpre` the intrinsic
capture prefix result; relating them is the caller's obligation. -/
section Paired
open Solidity.Source Solidity.Source.AssumptionV2
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γs : RCtx} {C : Contract} {Γ Γ₁ : Ctx}

/-- Failure in the initializer: each side halts with its own named halt. -/
theorem declInit_fail (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) {σs τ : STy}
    (e : RExpr E Γs σs) (h : σs.implicit E.isBase E.mapFree τ = true) (l : Locals E.layout Γs)
    (outer : Locals E.layout []) (st : St E) {w l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (.error w, (l1, st1)))
    (pre : TStep C Γ Γ₁) (p : PrimTy) (init : Option (Val C Γ₁ p)) (σ : State C Γ) {t}
    (hpre : pre σ = .error t) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.declInit e h) l).run
        (outer, st) = (.error w, (outer, st1)) ∧ declCaptured pre p init σ = .error t :=
  ⟨declInit_run G F n nps ph ops path calls e h l outer st hexpr,
    by rw [declCaptured_run, hpre]⟩

/-- Success of the initializer on both sides: the converted Source value and the
evaluated intrinsic initializer pushed over the actual post-states. -/
theorem declInit_ok (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) {σs τ : STy}
    (e : RExpr E Γs σs) (h : σs.implicit E.isBase E.mapFree τ = true) (l : Locals E.layout Γs)
    (outer : Locals E.layout []) (st : St E) {rv l1 st1 v l2 st2}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (.ok rv, (l1, st1)))
    (hconv : (convRV F n τ rv >>= getV : EM E Γs _).run (l1, st1) = (.ok v, (l2, st2)))
    (pre : TStep C Γ Γ₁) (p : PrimTy) (init : Val C Γ₁ p) (σ : State C Γ) {o x}
    (hpre : pre σ = .ok o) (hinit : init.evalT o.st = .ok x) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.declInit e h) l).run
        (outer, st) = (.ok (.normal (.cons v l2)), (outer, st2)) ∧
      declCaptured pre p (some init) σ =
        .ok ⟨o.st.push (t := .val p) x, o.ext.trans (List.prefix_refl _)⟩ := by
  refine ⟨?_, ?_⟩
  · rw [declInit_run G F n nps ph ops path calls e h l outer st hexpr]
    simp only [initFrom, hconv]
  · rw [declCaptured_run, hpre]; simp only [hinit, Except.map]

/-- Failure in the expression of an expression statement: each side halts with its own
named halt, Source globals kept. For `x = e;` the expression is the whole assignment;
`assign_run`/`compound_run` split its own result into the RHS, location and write. -/
theorem expr_fail (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) {τ : STy} (e : RExpr E Γs τ)
    (l : Locals E.layout Γs) (outer : Locals E.layout []) (st : St E) {w l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (.error w, (l1, st1)))
    (hc : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (write : TStep C Γ₁ Γ₁) (σ : State C Γ) {t}
    (hpre : pre σ = .error t) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.expr e) l).run
        (outer, st) = (.error w, (outer, st1)) ∧ captured hc pre write σ = .error t :=
  ⟨expr_run G F n nps ph ops path calls e l outer st hexpr, captured_pre_error hc write hpre⟩

/-- Success of an expression statement on both sides: the Source locals and globals
after the expression, the intrinsic write with the temporaries dropped. -/
theorem expr_ok (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) {τ : STy} (e : RExpr E Γs τ)
    (l : Locals E.layout Γs) (outer : Locals E.layout []) (st : St E) {rv l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (.ok rv, (l1, st1)))
    (hc : Ext Γ Γ₁) (pre : TStep C Γ Γ₁) (write : TStep C Γ₁ Γ₁) (σ : State C Γ) {o o'}
    (hpre : pre σ = .ok o) (hw : write o.st = .ok o') :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.expr e) l).run
        (outer, st) = (.ok (.normal l1), (outer, st1)) ∧
      captured hc pre write σ = .ok ⟨o'.st.drop hc, o.ext.trans o'.ext⟩ :=
  ⟨expr_run G F n nps ph ops path calls e l outer st hexpr, captured_ok hc hpre hw⟩

end Paired

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution
