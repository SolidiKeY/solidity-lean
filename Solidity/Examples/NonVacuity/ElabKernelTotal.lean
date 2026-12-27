import Solidity.Goals.ElabTotal
import Solidity.Correctness.Elab.KnotLaws.Induction
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-!
# Inputs for the elaborator's totality goal

Inputs at which the laws of `Goals/ElabTotal.lean` say something, not a proof
of them.  The public knot is `partial`, so opaque: statements about it take the
laws as hypotheses.  The measured knot `elabRecV2` is total, but it is not shown
here to satisfy `ElabKernelFix` or to equal the public one.

* A loop, `while (x < 3) { x = x + 1; }` as the raw `.loop` that `lowerLoops`
  leaves: `loop_public` from `ElabKernelFix`; `loop_measured`, no hypothesis.
* A nested call, `f();` where `f` calls `g`: `nested_public` from `ElabKernelFix`
  and the `elabCallRet` law of `ElabKernelNames`; `nested_measured` from neither.
  Both assume `Accepted`: `calldataCheck`, also `partial`, accepts the two
  bodies.  No proof here runs it; the `#guard`s run its compiled code.
* A refusal, `break;` where no loop is left: `brk_refused` from `ElabKernelFix`,
  `brk_sat` from `ElabKernelInduction`, `brk_measured` with no hypothesis.
* `ElabSat` at the loop: `sat_at_loop`, `sat_rejects_empty`.
* `ElabKernelFix` rejects `drops_rejected` (the public record, `elabStmtsP`
  yielding nothing) and `zero_rejected` (the knot cut by a constant measure).

All at the default `FreshNames` instance.
-/

namespace Solidity.Examples.NonVacuity.ElabKernelTotal

open Semantics Goals

/-! ## Evaluation -/

private def isCtor (e : Lean.Expr) : Lean.MetaM Bool := do return e.isLit || e.isLambda ||
  e.isSort || (e.getAppFn.constName?.any (← Lean.getEnv).isConstructor)

/-- Kernel reductions run outside the heartbeats, so the tactic hands the kernel only terms of at
most 2000 `Expr` nodes; the largest below has about 1100. -/
private def small (e : Lean.Expr) : Lean.MetaM Bool := return (← e.numObjs) ≤ 2000

open Lean Meta in
mutual
/-- Evaluate `e`: weak head normal form, then the same at the argument it is stuck on. Returns the
result and the innermost stuck term; a closed `Bool` is left to the kernel. -/
private partial def deep (e : Expr) : MetaM (Expr × Expr) := do
  let (e, c) ← deepWhnf e
  if !(← isCtor e) && !e.hasFVar && !e.hasMVar && (← inferType e).isConstOf ``Bool then
    if ← small e then
      if let .ok b := Kernel.whnf (← getEnv) {} e then if ← isCtor b then return (b, b)
  return (e, c)

private partial def deepWhnf (e : Expr) : MetaM (Expr × Expr) := do
  let e ← whnf e
  if e.isAppOf ``ite && e.getAppNumArgs ≥ 5 then
    let as := e.getAppArgs
    let pick (b : Bool) := deep (mkAppN as[if b then 3 else 4]! (as.extract 5 as.size))
    let (b, v) := ((as[1]!.eq?).map (·.2)).getD (e, e)
    if v.isConstOf ``true then
      let (b, c) ← deep b
      if b.isConstOf ``true then return ← pick true
      if b.isConstOf ``false then return ← pick false
      let inst ← mkAppM ``instDecidableEqBool #[b, v]
      return (mkAppN e.getAppFn (as.set! 1 (← mkEq b v) |>.set! 2 inst), c)
    let mut d := as[2]!
    if ← small d then d := (Kernel.whnf (← getEnv) (← getLCtx) d).toOption.getD d
    if d.isAppOf ``isTrue then return ← pick true
    if d.isAppOf ``isFalse then return ← pick false
    return (e, e)
  if let some a ← matchMatcherApp? e then
    let mut a := a
    for i in [0:a.discrs.size] do
      let (d, c) ← deep a.discrs[i]!
      a := { a with discrs := a.discrs.set! i d }
      unless ← isCtor d do return (a.toExpr, c)
      let e' ← whnf a.toExpr
      if e' != a.toExpr then return ← deep e'
    -- a nested pattern: evaluate the constructors' fields
    for i in [0:a.discrs.size] do
      let d := a.discrs[i]!
      for j in [0:d.getAppNumArgs] do
        let x := d.getAppArgs[j]!
        if ← isType x <||> isProof x then continue
        let (x', c) ← deep x
        if x' == x then continue
        a := { a with discrs := a.discrs.set! i (mkAppN d.getAppFn (d.getAppArgs.set! j x')) }
        unless ← isCtor x' do return (a.toExpr, c)
        return ← deep a.toExpr
  let sub (mk : Expr → Expr) (x : Expr) : MetaM (Expr × Expr) := do
    let (x', c) ← deep x
    if (← isCtor x') && x' != x then deep (mk x') else return (mk x', c)
  if let .proj n i x := e then return ← sub (.proj n i) x
  if let .const n _ := e.getAppFn then
    let as := e.getAppArgs
    let at? : Option Nat ← match (← getEnv).find? n with
      | some (.recInfo v) => pure (some v.getMajorIdx)
      | _ => match ← getProjectionFnInfo? n with
        | some p => pure (some p.numParams)
        | none => getStructuralRecArgPos? n
    if let some i := at? then
      if i < as.size then return ← sub (fun x => mkAppN e.getAppFn (as.set! i x)) as[i]!
  return (e, e)
end

open Lean Meta in
/-- Where to rewrite: the stuck term, that with evaluated arguments, where those are stuck. -/
private def targets (l c : Expr) : MetaM (List (Expr × Expr)) := do
  let as ← c.getAppArgs.mapM deep
  let c' := mkAppN c.getAppFn (as.map (·.1))
  let l' := l.replace fun e => if e == c then some c' else none
  return (l, c) :: (l', c') :: (as.toList.map fun a => (l', a.2))

open Lean Meta Elab Tactic in
/-- `elab_run [h₁, …]` proves `l = r` by evaluating `l`, each stuck term rewritten with the first
equation that fits it. The kernel checks the resulting proof. -/
local elab "elab_run" "[" ls:term,* "]" : tactic => withMainContext do
  for _ in [0:60] do
    let g ← getMainGoal
    let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "an equation"
    let (l, c) ← deep l
    let g ← g.replaceTargetDefEq (← mkEq l r)
    replaceMainGoal [g]
    let mut hit := false
    for (l, c) in ← targets l c do
      if hit then break
      for t in ls.getElems do
        let saved ← saveState
        let h ← elabTerm t none
        let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType h)
        if let some (_, x, v) := ty.eq? then
          if x.getAppFn == c.getAppFn || c.getAppFn.isProj then
            if ← isDefEq c x then
              let v ← instantiateMVars v
              let h ← mkExpectedTypeHint (← instantiateMVars (mkAppN h ms)) (← mkEq c v)
              let f ← withLocalDeclD `a (← inferType c) fun a =>
                mkLambdaFVars #[a] (l.replace fun e => if e == c then some a else none)
              Meta.check f
              let new ← mkFreshExprSyntheticOpaqueMVar (← mkEq (f.beta #[v]) r)
              g.assign (← mkExpectedTypeHint (← mkEqTrans (← mkCongrArg f h) new) (← g.getType))
              replaceMainGoal [new.mvarId!]
              hit := true
              break
        saved.restore
    unless hit do
      if (← small (← mkEq l r)) &&
          (Kernel.isDefEq (← getEnv) (← getLCtx) l r).toOption.getD false then
        g.assign (← mkEqRefl l); replaceMainGoal []; return
      throwError "stuck at {c}"

/-! ## The knot's equations, at a run -/

section Equations
variable {K : Contract}

private theorem stmt_eq (fix : ElabKernelFix K (elabRec K ())) (a c st m) :
    elabStmtP K a c st m = elabStmtPWith K (elabRec K ()) a c st m :=
  congrFun (congrFun (congrFun (congrFun fix.2.2.1 a) c) st) m

private theorem call_eq (names : ElabKernelNames K) (f as res w t k n b c st m) :
    elabCallRet K f as res w t k n b c st m =
      elabCallRetWith K (elabRec K ()) f as res w t k n b c st m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h⟩ := names
  exact congrFun (congrFun (congrFun (h f as res w t k n b) c) st) m

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α)

/-- The knot measured by `μ`, below the entry `i` in the scope `c`. -/
def below (K : Contract) (i : ElabV2.Call) (c : ElabScope) :=
  ElabV2.cut μ (μ i c) (knotWith μ K)

/-- The measured knot unfolds once, over itself `below` the entry. -/
private theorem step (K : Contract) (i : ElabV2.Call) (c st m) :
    knotWith μ K i c st m = knotF K (below μ K i c) i c st m :=
  congrFun (congrFun (ElabV2.fix_eq μ (knotF K) i c) st) m

private theorem below_eq (K : Contract) {i j : ElabV2.Call} {c d : ElabScope}
    (h : WellFoundedRelation.rel (μ j d) (μ i c)) (st m) :
    below μ K i c j d st m = knotWith μ K j d st m := congrFun (congrFun (if_pos h) st) m

private theorem below_zero (i c j d st m) :
    below (fun _ _ => (0 : Nat)) K i c j d st m = .error "" := rfl

end Equations

/-! ## A loop -/

section Loop

/-- A contract with no declarations. -/
def C : Contract := { vars := [] }
/-- `x < 3`. -/
def cond : RawExpr := .binop .lt (.name "x") (.num 3)
/-- `x + 1`. -/
def sum : RawExpr := .binop .add (.name "x") (.num 1)
/-- `x = x + 1;`. -/
def inc : RawStmt := .assign (.name "x") sum
/-- `while (x < 3) { x = x + 1; }`, as `lowerLoops` leaves it. -/
def loop : RawStmt := .loop {} cond [inc]
/-- One local, `uint x`. -/
def Γx : ECtx := [("x", .val .uint 256)]
/-- No function in scope; `t`: at the top level. -/
abbrev sc (t : Bool) : ElabScope := {funs := [], top := t}

private theorem synthX :
    synth C Γx.toNCtx (.name "x") = .ok (.val .uint (.simple (.local .here))) := by rw [synth]; rfl
private theorem checkX : check C Γx.toNCtx .uint (.name "x") = .ok (.simple (.local .here)) := by
  rw [check, checkVia, synthX]; rfl
  all_goals intros; contradiction
private theorem check3 : check C Γx.toNCtx .uint (.num 3) = .ok (.simple (.lit 3 (by decide))) := by
  rw [check]; rfl
private theorem check1 : check C Γx.toNCtx .uint (.num 1) = .ok (.simple (.lit 1 (by decide))) := by
  rw [check]; rfl
/-- `x < 3`, elaborated. -/
def ltV : Val C Γx.toNCtx.ctx .bool :=
  .binop .lt rfl rfl (.simple (.local .here)) (.simple (.lit 3 (by decide)))
/-- `x + 1`, elaborated. -/
def sumV : Val C Γx.toNCtx.ctx .uint :=
  .binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide)))
local macro "check_binop" e:term : tactic => `(tactic| (
  rw [check]
  change checkVia C Γx.toNCtx _ $e = _
  rw [checkVia, synth]
  simp only [show ($e).constRat? = none from rfl, RawExpr.isLit, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind, bind, Except.bind, synthX, TExpr.toVal?]
  simp only [checkX, check3, check1]
  rfl
  all_goals intros; contradiction))
private theorem checkLt : check C Γx.toNCtx .bool cond = .ok ltV := by
  unfold cond; check_binop (RawExpr.binop .lt (.name "x") (.num 3))
private theorem checkSum : check C Γx.toNCtx .uint sum = .ok sumV := by
  unfold sum; check_binop (RawExpr.binop .add (.name "x") (.num 1))

private theorem anyX (p x) : (RawExpr.name x).any p = p (.name x) := by simp [RawExpr.any]
private theorem anyN (p n) : (RawExpr.num n).any p = p (.num n) := by simp [RawExpr.any]
private theorem anyB (p op a b) :
    (RawExpr.binop op a b).any p = (p (.binop op a b) || (a.any p || b.any p)) := by
  simp [RawExpr.any]
/-- The cast passes leave a name as it is. -/
private theorem pureX (K : Contract) (Γ u) (x : String) : fnPure K Γ (.name x) = .ok (.name x) ∧
    bytesPure K Γ (.name x) = .ok (.name x) ∧ narrowPure K u Γ (.name x) = .ok (.name x) := by
  simp only [fnPure_other, bytesPure_other, narrowPure_other]; exact ⟨rfl, rfl, rfl⟩
/-- The cast passes leave a literal as it is. -/
private theorem pureN (K : Contract) (Γ u n) : fnPure K Γ (.num n) = .ok (.num n) ∧
    bytesPure K Γ (.num n) = .ok (.num n) ∧ narrowPure K u Γ (.num n) = .ok (.num n) := by
  simp only [fnPure_other, bytesPure_other, narrowPure_other]; exact ⟨rfl, rfl, rfl⟩
private theorem nwX : narrowWholeUse? C Γx (.name "x") = none := by rw [narrowWholeUse?_name]; rfl
private theorem nwN n : narrowWholeUse? C Γx (.num n) = none := by
  simp only [narrowWholeUse?_other]

section Hoist
variable (fb : RawExpr → ElabM (SProg C × RawExpr)) (s : RawStmt → ElabM (SProg C))
  (r : String → List RawExpr → Option (Var × PrimTy) → Nat → Bool → Bool → Bool → Bool →
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)))
variable (t : Bool) (k : Nat) (m : CallMemo)

private theorem hoN (n c st) : hoistWithCallbacks C fb s r (.num n) c st m =
    .ok ((([], .num n), st), m) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq, Correctness.Lowering.Sim.hoist_num C _ n]; rfl
private theorem hoX (c st) : hoistWithCallbacks C fb s r (.name "x") c st m =
    .ok ((([], .name "x"), st), m) := rfl
attribute [local irreducible] hoistWithCallbacks ite in
private theorem hoE (e) (he : e = cond ∨ e = sum) :
    hoistWithCallbacks C fb s r e (sc t) (Γx, k) m = .ok ((([], e), (Γx, k)), m) := by
  rcases he with rfl | rfl <;> (
    rw [show hoistWithCallbacks C fb s r _ = _ from by
      delta hoistWithCallbacks; exact ElabHoist.namedStructural_eq ..]
    elab_run [hoN, hoX, anyX, anyN, anyB])
end Hoist

attribute [local irreducible] hoistWithCallbacks ite knotWith below
local macro "steps" "[" ts:term,* "]" : tactic => `(tactic| elab_run [(pureX _ _ false _).1,
  (pureX _ _ false _).2.1, (pureX _ _ _ _).2.2, (pureN _ _ false _).1, (pureN _ _ false _).2.1,
  (pureN _ _ _ _).2.2, fnPure_binop, bytesPure_binop, narrowPure_binop, narrowWholeUse?_binop, nwX,
  nwN, hoN, hoX, anyX, anyN, anyB, hoE _ _ _ _ _ _ _ (.inl rfl), hoE _ _ _ _ _ _ _ (.inr rfl),
  synthX, checkSum, checkLt, $ts,*])

/-- `while (x < 3) { x = x + 1; }`, elaborated: a typed loop over a typed assignment. -/
def loopOut : SProg C :=
  [.of Γx.toNCtx (.loop .auto ltV (.cons (.assignLocal .here sumV) .nil))]

/-- `while (x < 3) { x = x + 1; }` runs in the public knot, given its equations. -/
theorem loop_public (fix : ElabKernelFix C (elabRec C ())) (t k) :
    ElabRan ((elabRec C ()).elabStmtsP [loop]) (sc t) (Γx, k) loopOut (Γx, k) :=
  ⟨{}, {}, by steps [stmt_eq fix]⟩

private theorem loop_below (t) : WellFoundedRelation.rel (ElabV2.rank C (.stmt inc) (sc false))
    (ElabV2.rank C (.stmt loop) (sc t)) := by cases t <;> decide +kernel

/-- The measured knot, at the candidate rank. -/
abbrev V2 (K : Contract) : ElabRec K := elabRecV2 (ElabV2.rank K) K ()

/-- `while (x < 3) { x = x + 1; }` runs in the measured knot: no hypothesis. -/
theorem loop_measured (t k) :
    ElabRan ((V2 C).elabStmtsP [loop]) (sc t) (Γx, k) loopOut (Γx, k) :=
  ⟨{}, {}, by steps [step (ElabV2.rank C) C, below_eq (ElabV2.rank C) C (loop_below t)]⟩

/-- `ElabSat` used at `while (x < 3) { x = x + 1; }`: what it says of blocks, at the typed loop. -/
theorem sat_at_loop {Q} (sat : ElabSat Q (V2 C).elabStmtsP) (t k) :
    Q [loop] (sc t) (Γx, k) loopOut (Γx, k) := sat _ _ _ _ _ (loop_measured t k)

/-- `ElabSat` is no formality: `while (x < 3) { x = x + 1; }` refutes "every block elaborates to
nothing". -/
theorem sat_rejects_empty : ¬ ElabSat (fun _ _ _ out _ => out = []) (V2 C).elabStmtsP :=
  fun sat => nomatch sat_at_loop sat true 0

/-- The knot cut by a constant measure: every recursive call fails. -/
abbrev zero : ElabRec C := elabRecV2 (fun _ _ => (0 : Nat)) C ()

/-- `zero` is no kernel, though it has the induction (`elabRecV2_induction`):
`while (x < 3) { x = x + 1; }` fails in it, and runs in its one-step unfolding. -/
theorem zero_rejected : ¬ ElabKernelFix C zero := by
  rintro ⟨-, -, hP, -⟩
  have h := congrFun (congrFun (congrFun (congrFun hP loop) (sc true)) (Γx, 0)) {}
  have bad : zero.elabStmtP loop (sc true) (Γx, 0) {} = .error "" := by
    steps [step (fun _ _ => (0 : Nat)) C, below_zero]
  have good : elabStmtPWith C zero loop (sc true) (Γx, 0) {} = .ok ((loopOut, (Γx, 0)), {}) := by
    steps [step (fun _ _ => (0 : Nat)) C]
  cases bad.symm.trans (h.trans good)

end Loop

/-! ## A nested call -/

section Nested

/-- `function g() {}`. -/
def g : FunDecl := { params := [], body := [] }
/-- `function f() { g(); }`. -/
def f : FunDecl := { params := [], body := [.call (.name "g") []] }
/-- The contract declaring `g`, then `f`. -/
def D : Contract := { vars := [], funs := [("g", g), ("f", f)] }

private theorem callees_g : FunDecl.callees g = [] ∧ FunDecl.valueCallees D g = [] := by
  simp [FunDecl.valueCallees, D, g, FunDecl.callees, RawStmt.calleesList]
private theorem callees_f : FunDecl.callees f = ["g"] ∧ FunDecl.valueCallees D f = [] := by
  simp [FunDecl.valueCallees, D, f, FunDecl.callees, RawStmt.calleesList, RawStmt.flatMapDeep,
    RawStmt.exprs, RawExpr.callees]
attribute [local irreducible] FunDecl.callees FunDecl.valueCallees ite in
private theorem not_rec : isRecursiveC D "g" = false ∧ isRecursiveC D "f" = false := by
  constructor <;> (
    unfold isRecursiveC reachableC reachableBy
    dsimp only
    rw [Std.Range.forIn_eq_forIn_range']
    elab_run [callees_f.1, callees_f.2, callees_g.1, callees_g.2])
private theorem nwC (x) (h : x ≠ "#array" := by decide) :
    narrowWholeUse? D [] (.call x []) = none := by rw [narrowWholeUse?_call _ _ _ _ h]; simp
/-- The scope of `f();`: both functions. -/
abbrev sf : ElabScope := {funs := D.funs}
/-- The scope of the body of `f`: `g` alone. -/
abbrev sg : ElabScope := {funs := D.funs.take 1, top := false, inlined := [(0, 0)]}
/-- The memo after `f();`. -/
abbrev mg : CallMemo := {starts := [(calleeKey "g" false sg, 0), (calleeKey "f" false sf, 0)]}
/-- `f();`, elaborated: the call of `g` is in the body it carries. -/
def outF : SProg D := [.of [] (.call "f" .nil .none (.cons (.call "g" .nil .none .nil) .nil))]

/-- `g();` in the body of `f`. -/
abbrev cg : RawStmt := .call (.name "g") []
private theorem renG (a b c) : renameStmts [] [] a b c = .ok (([], b), c) := by
  rw [renameStmts_nil]; rfl
private theorem renF (a b c) : renameStmts [] [cg] a b c = .ok (([cg], b), c) := by
  rw [renameStmts_leaf _ _ _ rfl, renameStmts_nil]; rfl
private theorem deepF {α : Type} (h : RawStmt → List α) :
    RawStmt.flatMapDeep h cg = h cg ++ [] := by rw [RawStmt.flatMapDeep_eq]; rfl
private theorem looG (rs a b c) : lowerLoops rs [] a b c = .ok (([], b), c) := by
  unfold lowerLoops; rw [lowerList]; rfl
private theorem looF (rs a b c) : lowerLoops rs [cg] a b c = .ok (([cg], b), c) := by
  unfold lowerLoops; rw [lowerList, lowerList, lowerStmt.eq_def]; rfl
private theorem retF (rs) : lowerReturns rs [cg] = .ok [cg] := by
  rw [lowerReturns_leaf _ _ _ rfl, lowerReturns_nil]; rfl
private theorem freF (av lv) : freshenBlocks av lv [cg] = .ok [cg] := by
  unfold freshenBlocks; rw [freshenList_cons, freshenStmt_eq]
  simp [RawStmt.owns, RawStmt.declared?, freshenList_nil]; rfl

/-- `calldataCheck` accepts the bodies of `g` and `f`, as `elabCallRetWith` asks it. -/
def Accepted : Prop :=
  calldataCheck [] 8 [] [] g.body [] = .ok () ∧ calldataCheck [("g", g)] 8 [] [] f.body [] = .ok ()

#guard (calldataCheck [] 8 [] [] g.body []).isOk
#guard (calldataCheck [("g", g)] 8 [] [] f.body []).isOk

attribute [local irreducible] isRecursiveC lowerLoops freshenBlocks hoistWithCallbacks ite
  knotWith below
local macro "calls" "[" ts:term,* "]" : tactic => `(tactic| elab_run [(pureX _ _ false _).1,
  (pureX _ _ false _).2.1, (pureX _ _ _ _).2.2, nwC "f", nwC "g", not_rec.1, not_rec.2, renG, renF,
  looG, looF, lowerReturns_nil, retF, freshenBlocks_nil, freF, deepF, $ts,*])

/-- `f();`, whose body is `g();`, runs in the public knot, given its laws and `Accepted`. -/
theorem nested_public (fix : ElabKernelFix D (elabRec D ())) (names : ElabKernelNames D)
    (ok : Accepted) :
    ElabRan ((elabRec D ()).elabStmtsP [.call (.name "f") []]) sf ([], 0) outF ([], 0) :=
  ⟨{}, mg, by calls [stmt_eq fix, call_eq names, ok.1, ok.2]⟩

/-- `f();`, whose body is `g();`, runs in the measured knot, given `Accepted` only. -/
theorem nested_measured (ok : Accepted) :
    ElabRan ((V2 D).elabStmtsP [.call (.name "f") []]) sf ([], 0) outF ([], 0) := by
  have h1 := below_eq (ElabV2.rank D) D <| ElabV2.rank_stmt_call D sf (s := .call (.name "f") [])
    (f := "f") (args := []) (by rw [ElabV2.stmtHeight]; exact Nat.le_max_right _ _)
    none 256 false false false false nofun
  have h2 := below_eq (ElabV2.rank D) D <| ElabV2.rank_body D sf sg cg "f" [] none 256 false false
    false false rfl (.inl ⟨rfl, .inr ⟨1, by decide +kernel, rfl⟩⟩)
  have h3 := below_eq (ElabV2.rank D) D <| ElabV2.rank_stmt_call D sg (s := cg) (f := "g")
    (args := []) (by rw [ElabV2.stmtHeight]; exact Nat.le_max_right _ _)
    none 256 false false false false nofun
  exact ⟨{}, mg, by calls [step (ElabV2.rank D) D, h1, h2, h3, ok.1, ok.2]⟩

end Nested

/-! ## A refusal -/

section Refusal
variable {K : Contract}

private theorem brk_stmt (rc : ElabRec K) (hS : ElabSat (fun a _ _ o _ => a = .brk → o.2 = .brk)
      rc.hoistStmt) (h1 : ElabSat (fun a _ _ _ _ => a ≠ .brk) rc.elabStmt1) :
    ElabSat (fun a _ _ _ _ => a ≠ .brk) (elabStmtPWith K rc) := by
  rintro _ ⟨c₁, c₂, c₃, c₄, c₅, u, c₇, c₈, c₉, c₀⟩ ⟨Γ, k⟩ b st' ⟨m, m', h⟩ rfl
  change elabStmtPWith K rc .brk _ (Γ, k) m = _ at h
  rcases hh : rc.hoistStmt .brk ⟨c₁, c₂, c₃, c₄, c₅, u, c₇, c₈, c₉, c₀⟩ (Γ, k) m
    with e | ⟨⟨⟨P, s⟩, Γ', k'⟩, m1⟩
  · cases (show _ = Except.error e by cases u <;> elab_run [hh]).symm.trans h
  · obtain rfl : s = .brk := hS _ _ _ _ _ ⟨m, m1, hh⟩ rfl
    rcases h2 : rc.elabStmt1 .brk ⟨c₁, c₂, c₃, c₄, c₅, u, c₇, c₈, c₉, c₀⟩ (Γ', k') m1
      with e | ⟨⟨Q, st2⟩, m2⟩
    · cases (show _ = Except.error e by cases u <;> elab_run [hh, h2]).symm.trans h
    · exact h1 _ _ _ _ _ ⟨m1, m2, h2⟩ rfl

private theorem brk_hoist (rc : ElabRec K) :
    ElabSat (fun a _ _ o _ => a = .brk → o.2 = .brk) (hoistStmtWith K rc) := by
  rintro _ c st b st' ⟨m, m', h⟩ rfl; cases h; rfl

private theorem brk_stmt1 (rc : ElabRec K) :
    ElabSat (fun a _ _ _ _ => a ≠ .brk) (elabStmt1With K rc) := by
  rintro _ c st b st' ⟨m, m', h⟩ rfl; cases h

private theorem brk_list (rc : ElabRec K) (hP : ElabSat (fun a _ _ _ _ => a ≠ .brk) rc.elabStmtP)
    (hL : ElabSat (fun ss _ _ _ _ => .brk ∉ ss) rc.elabStmtsP) :
    ElabSat (fun ss _ _ _ _ => .brk ∉ ss) (elabStmtsStep K rc) := by
  rintro (_ | ⟨s, ss⟩) c st b st' ⟨m, m', h⟩
  · exact List.not_mem_nil
  · change (rc.elabStmtP s c st m >>= fun p => (rc.elabStmtsP ss c p.1.2 p.2 >>= _)) = _ at h
    rcases h1 : rc.elabStmtP s c st m with e | ⟨⟨P, st1⟩, m1⟩ <;> rw [h1] at h
    · cases h
    · change (rc.elabStmtsP ss c st1 m1 >>= _) = _ at h
      rcases h2 : rc.elabStmtsP ss c st1 m1 with e | ⟨⟨Q, st2⟩, m2⟩
      · rw [h2] at h; cases h
      · intro hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hP _ _ _ _ _ ⟨m, m1, h1⟩ rfl
        · exact hL _ _ _ _ _ ⟨m1, m2, h2⟩ hm

/-- **The induction, used**: no block with `break;` at its top elaborates. -/
theorem brk_sat {rc : ElabRec K} (ind : ElabKernelInduction K rc) :
    ElabSat (fun ss _ _ _ _ => .brk ∉ ss) rc.elabStmtsP :=
  (ind (fun _ _ _ _ _ => True) _ _ _ _ fun r _ hS _ h1 hL =>
    ⟨fun _ _ _ _ _ _ => trivial, brk_hoist r, brk_stmt r hS h1, brk_stmt1 r,
      brk_list r ‹_› hL⟩).2.2.2.2

/-- No measured knot, at any measure, elaborates `break;` at the top of a block: no hypothesis. -/
theorem brk_measured {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α) :
    ElabSat (fun ss _ _ _ _ => .brk ∉ ss) (elabRecV2 μ K ()).elabStmtsP :=
  brk_sat (Correctness.Elab.KnotLaws.elabRecV2_induction μ K)

/-- A record satisfying the knot's equations refuses `break; …`. -/
theorem brk_refused {rc : ElabRec K} (fix : ElabKernelFix K rc) (ss c st b st') :
    ¬ ElabRan (rc.elabStmtsP (.brk :: ss)) c st b st' := by
  obtain ⟨-, h1, hP, h1', hS, -⟩ := fix
  rintro ⟨m, m', h⟩
  rw [h1] at h
  change (rc.elabStmtP .brk c st m >>= _) = _ at h
  rcases h2 : rc.elabStmtP .brk c st m with e | ⟨⟨P, st1⟩, m1⟩
  · rw [h2] at h; cases h
  · rw [hP] at h2
    exact brk_stmt rc (hS ▸ brk_hoist rc) (h1' ▸ brk_stmt1 rc) .brk c st P st1 ⟨m, m1, h2⟩ rfl

end Refusal

/-! ## Wrong kernels -/

/-- The public record with `elabStmtsP` yielding nothing is no kernel: it accepts `break;`. -/
theorem drops_rejected (K : Contract) :
    ¬ ElabKernelFix K {elabRec K () with elabStmtsP := fun _ => pure []} := fun fix =>
  brk_refused fix [] {funs := []} ([], 0) [] ([], 0) ⟨{}, {}, rfl⟩

/-- Every result above, for one axiom pin. -/
def results := And.intro @loop_public <| And.intro @loop_measured <|
  And.intro @nested_public <| And.intro @nested_measured <| And.intro @sat_at_loop <|
  And.intro @sat_rejects_empty <| And.intro @brk_sat <| And.intro @brk_measured <|
  And.intro @brk_refused <| And.intro @drops_rejected @zero_rejected

/-- info: 'Solidity.Examples.NonVacuity.ElabKernelTotal.results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms results

end Solidity.Examples.NonVacuity.ElabKernelTotal
