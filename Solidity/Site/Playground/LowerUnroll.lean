import Solidity.Site.Playground.RetryAgree

/-! # `lowerLoops` on a body and on its `unrollLoops`

Plan step `pg-lowerloops-unroll-relation`, part of `Solidity.Goals.playground`
(H9363), toward `RetryAgreeProof.ObligationsAgree` (the H10080 gap). A retry
elaborates `DirectRuntime.unrollLoops` of a body; this module relates what
`Solidity.lowerLoops` makes of the two.

* `eraseSpecs`: lowered output with every loop specification cleared.
* `lowerList_unrollLoops`, `lowerLoops_unrollLoops`: on a body with
  `unrollCommutes`, lowering the unrolled body is lowering the body and erasing,
  as one computation: output, abrupt lists, flags, fresh counter and errors.
* `lowerStmt_unroll_effectful`: an annotated `while` with an effectful condition
  is the one loop the two sides lower differently. Unrolled, it lowers as the
  rewritten `while (true) { if (!c) break; body }` does.
* `namesList_unrollLoops`: the unrolled body's names are a sublist of the body's.

`unrollCommutes` also asks that each `try` has the same `hasJump` unrolled:
`RawStmt.anyDeep` (`Syntax/Elab/Context.lean`) is a `partial def`, so the kernel
cannot prove that true fact. Nothing here uses `elabStmtP` or `hasLoopReturn`. -/

namespace Solidity.Site.Playground.LowerUnrollProof

open Solidity Solidity.Tools.DirectRuntime Solidity.LowerKernel

/-! ## Erasure of loop specifications -/

/-- One statement of `eraseSpecs`. -/
abbrev eraseStmt : RawStmt → RawStmt := unrollStmt

/-- Lowered output with every loop specification cleared, at any depth: the
map `unrollLoops`, read on output (`eraseSpecs_eq_map`). -/
abbrev eraseSpecs : List RawStmt → List RawStmt := unrollLoops

/-- The erasure maps each statement through `mapBlocks`, then clears a loop's
specification. -/
theorem eraseSpecs_eq_map (ss : List RawStmt) :
    eraseSpecs ss = ss.map fun s => match s.mapBlocks eraseSpecs with
      | .whileLoop _ c b => .whileLoop {} c b
      | .forLoop _ i c u b => .forLoop {} i c u b
      | .doWhile _ b c => .doWhile {} b c
      | .loop _ c b => .loop {} c b
      | s => s := RetryAgreeProof.unrollLoops_eq_map ss

theorem unrollLoops_append (a b : List RawStmt) :
    unrollLoops (a ++ b) = unrollLoops a ++ unrollLoops b := by
  induction a with
  | nil => rfl
  | cons s a ih => simp [unrollLoops, ih]

theorem unrollLoops_isEmpty (a : List RawStmt) : (unrollLoops a).isEmpty = a.isEmpty := by
  cases a <;> rfl

theorem unrollLoops_map {α : Type} (f : α → RawStmt) (hf : ∀ a, unrollStmt (f a) = f a) (l : List α) :
    unrollLoops (l.map f) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [unrollLoops, hf, ih]

mutual

theorem unrollStmt_idem (s : RawStmt) : unrollStmt (unrollStmt s) = unrollStmt s := by
  cases s <;> simp [unrollStmt, unrollLoops_idem]

/-- Erasing twice is erasing once. -/
theorem unrollLoops_idem (ss : List RawStmt) : unrollLoops (unrollLoops ss) = unrollLoops ss := by
  cases ss with
  | nil => rfl
  | cons s ss => simp [unrollLoops, unrollStmt_idem s, unrollLoops_idem ss]

end

/-! ## Names -/

mutual

theorem flatMapDeep_unrollStmt {α : Type} (f : RawStmt → List α)
    (hf : ∀ s, (f (unrollStmt s)).Sublist (f s)) (s : RawStmt) :
    ((unrollStmt s).flatMapDeep f).Sublist (s.flatMapDeep f) := by
  have h := hf s
  cases s <;> simp only [unrollStmt, RawStmt.flatMapDeep] at h ⊢ <;> refine h.append ?_ <;>
    repeat' first
      | exact List.Sublist.refl _
      | exact flatMapDeep_unrollLoops f hf _
      | apply List.Sublist.append

theorem flatMapDeep_unrollLoops {α : Type} (f : RawStmt → List α)
    (hf : ∀ s, (f (unrollStmt s)).Sublist (f s)) (ss : List RawStmt) :
    ((unrollLoops ss).flatMap (RawStmt.flatMapDeep f)).Sublist (ss.flatMap (RawStmt.flatMapDeep f)) := by
  cases ss with
  | nil => exact List.Sublist.refl _
  | cons s ss =>
    simp only [unrollLoops, List.flatMap_cons]
    exact (flatMapDeep_unrollStmt f hf s).append (flatMapDeep_unrollLoops f hf ss)

end

/-- **Names.** The names of the unrolled body are a sublist of the body's
(`elabProgAtS.go` seeds fresh names from them): unrolling drops exactly the
names of the cleared annotations, and adds none. -/
theorem namesList_unrollLoops (ss : List RawStmt) :
    (RawStmt.namesList (unrollLoops ss)).Sublist (RawStmt.namesList ss) := by
  refine flatMapDeep_unrollLoops _ (fun s => ?_) ss
  cases s <;> simp [unrollStmt, RawStmt.exprs, RawLoopSpec.exprs] <;>
    exact List.sublist_append_of_sublist_right (List.sublist_append_of_sublist_right
      (List.sublist_append_of_sublist_right (List.Sublist.refl _)))

/-! ## Lowering: `loopFinish` -/

/-- The erasure on what `lowerList` returns; the abrupt list is kept. -/
@[simp] def onList (p : List RawStmt × List Abrupt) : List RawStmt × List Abrupt := (eraseSpecs p.1, p.2)
/-- The erasure on what `lowerStmt` and `lowerLoop` return. -/
@[simp] def onStmt (p : RawStmt × List Abrupt) : RawStmt × List Abrupt := (eraseStmt p.1, p.2)

theorem map_ite {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : LowerM α) :
    f <$> (if c then a else b) = if c then f <$> a else f <$> b := by
  split <;> rfl

theorem map_throw {α β : Type} (f : α → β) (e : String) : f <$> (throw e : LowerM α) = throw e := rfl

theorem lift_bind_congr {α β : Type} (x : Except String α) (f g : α → LowerM β)
    (h : ∀ a, x = .ok a → f a = g a) :
    (liftM (ElabM.lift x) >>= f) = (liftM (ElabM.lift x) >>= g) := by
  cases x with
  | error e => rfl
  | ok a => exact h a rfl

/-! `loopFinish` after its body call, cut into four pieces (`loopFinish_eq`,
by `rfl`), so the erasure is carried through one `if` at a time. -/

def tailC (spec : RawLoopSpec) (outer : LoopFlags) (exits : List Abrupt) (fl : LoopFlags)
    (before iter : List RawStmt) (cond : RawExpr) (heads : List String) :
    LowerM (RawStmt × List Abrupt) := do
  let outermost := !outer.inLoop
  let returns := exits.contains .ret
  let retX := fl.ret.getD ""
  let spec := if spec.inv.isEmpty && spec.qinv.isEmpty then spec else
    { spec with inv := spec.inv ++ heads.map fun f => .binop .or (.name f) (.unop .not (.name f)),
                brk := spec.brk || exits.contains .brk }
  let w := RawStmt.loop spec cond iter
  let ab' := if returns then [Abrupt.ret] else []
  if before.isEmpty && !(returns && outermost) then return (w, ab')
  if returns && outermost then
    return (.block (before ++ [w, .ite (.name retX) [.ret none] []]), [])
  pure (.block (before ++ [w]), ab')

section Finish
variable (spec : RawLoopSpec) (outer : LoopFlags) (exits : List Abrupt) (fl : LoopFlags)
  {before before' iter iter' : List RawStmt} (cond : RawExpr) (heads heads' : List String)
  (hb : before' = unrollLoops before) (hi : iter' = unrollLoops iter)
include hb hi

theorem tailC_congr : tailC {} outer exits fl before' iter' cond heads' =
    onStmt <$> tailC spec outer exits fl before iter cond heads := by
  subst hb hi
  unfold tailC
  simp only [unrollLoops_isEmpty]
  split
  · simp [unrollStmt]
  · split <;> simp [unrollStmt, unrollLoops, unrollLoops_append]

variable [FreshNames]

omit hb hi in
def tailB' (spec : RawLoopSpec) (outer : LoopFlags) (exits : List Abrupt) (fl : LoopFlags)
    (before₀ iter : List RawStmt) (cond : RawExpr) (heads : List String) :
    LowerM (RawStmt × List Abrupt) := do
  let outermost := !outer.inLoop
  let mut before := before₀
  if let some x := fl.brk then before := before ++ [.declBool x false]
  let returns := exits.contains .ret
  let retX := fl.ret.getD ""
  if returns && outermost then before := before ++ [.declBool retX false]
  set { outer with ret := if outermost then outer.ret else fl.ret }
  tailC spec outer exits fl before iter cond heads

def tailB (spec : RawLoopSpec) (outer : LoopFlags) (exits : List Abrupt)
    (before₀ iter : List RawStmt) (cond₀ : RawExpr) (heads₀ : List String) :
    LowerM (RawStmt × List Abrupt) := do
  let mut before := before₀
  let mut cond := cond₀
  let mut heads := heads₀
  unless exits.isEmpty do cond ← notAny exits (some cond)
  let fl ← get
  if exits.contains .brk then heads := heads ++ fl.brk.toList
  if exits.contains .ret then heads := heads ++ fl.ret.toList
  tailB' spec outer exits fl before iter cond heads

def tailA (spec : RawLoopSpec) (outer : LoopFlags) (upd : List RawStmt) (exits : List Abrupt)
    (body' before iter₀ : List RawStmt) (cond : RawExpr) (heads : List String) :
    LowerM (RawStmt × List Abrupt) := do
  let mut iter := iter₀
  if let some x := (← get).cnt then iter := iter ++ [.declBool x false]
  iter := iter ++ body'
  unless upd.isEmpty do
    if exits.isEmpty then iter := iter ++ upd
    else iter := iter ++ [.ite (← notAny exits) upd []]
  tailB spec outer exits before iter cond heads

def tail0 (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt) (isDo : Bool)
    (outer : LoopFlags) : List RawStmt × List Abrupt → LowerM (RawStmt × List Abrupt)
  | (body', ab) => do
    let exits := ab.filter (· != .cnt)
    let mut before : List RawStmt := init
    let mut iter : List RawStmt := []
    let mut cond := c
    let mut heads : List String := []
    if isDo then
      let first := toString (← freshCapture "first")
      before := before ++ [.declBool first true]
      iter := [.setBool first false]
      cond := .binop .or (.name first) cond
      heads := heads ++ [first]
    tailA spec outer upd exits body' before iter cond heads

omit hb hi in
theorem loopFinish_eq (c : RawExpr) (init upd : List RawStmt) (isDo : Bool)
    (x : LowerM (List RawStmt × List Abrupt)) :
    loopFinish spec c init upd isDo x = (do
      let outer ← get
      set ({ ret := if !outer.inLoop then none else outer.ret, inLoop := true } : LoopFlags)
      let p ← x
      tail0 spec c init upd isDo outer p) := rfl

local macro "lockstep " e:term : tactic => `(tactic|
  (simp only [map_bind, pure_bind, bind_assoc, map_ite, unrollLoops_isEmpty]
   repeat' first
    | (refine bind_congr (m := LowerM) fun _ => ?_)
    | split
    | (apply $e <;> simp [unrollStmt, unrollLoops, unrollLoops_append, RawStmt.declBool, RawStmt.setBool])
    | (simp only [map_bind, map_ite])))

omit [FreshNames] in
theorem tailB'_congr : tailB' {} outer exits fl before' iter' cond heads' =
    onStmt <$> tailB' spec outer exits fl before iter cond heads := by
  subst hb hi
  unfold tailB'
  lockstep tailC_congr

theorem tailB_congr : tailB {} outer exits before' iter' cond heads =
    onStmt <$> tailB spec outer exits before iter cond heads := by
  subst hb hi
  unfold tailB
  lockstep tailB'_congr

theorem tailA_congr (upd body' : List RawStmt) :
    tailA {} outer (unrollLoops upd) exits (unrollLoops body') before' iter' cond heads =
      onStmt <$> tailA spec outer upd exits body' before iter cond heads := by
  subst hb hi
  unfold tailA
  lockstep tailB_congr

omit hb hi in
theorem tail0_congr (c : RawExpr) (init upd : List RawStmt) (isDo : Bool) (p : List RawStmt × List Abrupt) :
    tail0 {} c (unrollLoops init) (unrollLoops upd) isDo outer (onList p) =
      onStmt <$> tail0 spec c init upd isDo outer p := by
  unfold tail0 onList
  lockstep tailA_congr

omit hb hi in
/-- `loopFinish` carries the erasure of its body call, of `init` and of `upd`
to the erasure of its output; the specification plays no part. -/
theorem loopFinish_congr (c : RawExpr) (init upd : List RawStmt) (isDo : Bool)
    (x : LowerM (List RawStmt × List Abrupt)) :
    loopFinish {} c (unrollLoops init) (unrollLoops upd) isDo (onList <$> x) =
      onStmt <$> loopFinish spec c init upd isDo x := by
  simp only [loopFinish_eq, map_bind, bind_map_left, tail0_congr spec]

end Finish

variable [FreshNames]

/-! ## Lowering: lists and statements -/

theorem list_congr {rs : Option (List String)} {s s' : RawStmt} {ss ss' : List RawStmt}
    (hs : lowerStmt rs s' = onStmt <$> lowerStmt rs s) (hj : s'.isJump = s.isJump)
    (hl : lowerList rs ss' = onList <$> lowerList rs ss) :
    lowerList rs (s' :: ss') = onList <$> lowerList rs (s :: ss) := by
  rw [fixed.1 rs (s' :: ss'), fixed.1 rs (s :: ss)]
  simp only [listStep, hs, hl, hj, bind_map_left, map_bind, onList, onStmt]
  refine bind_congr fun p => ?_
  split
  · simp [unrollLoops]
  · split
    · simp [unrollLoops]
    · simp only [map_bind]
      refine bind_congr (m := LowerM) fun q => ?_
      rw [unrollLoops_isEmpty]
      split <;> simp [unrollStmt, unrollLoops]

section Congr
variable {rs : Option (List String)} {b b' t t' e e' : List RawStmt}

local macro "stmt_congr" : tactic => `(tactic|
  (simp only [fixed.2.1 _]
   simp [stmtStep, stmtOutside, stmtInside, LowerM.outside, unrollStmt, map_ite, *]))

theorem block_congr (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.block b') = onStmt <$> lowerStmt rs (.block b) := by stmt_congr

theorem unchecked_congr (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.unchecked b') = onStmt <$> lowerStmt rs (.unchecked b) := by stmt_congr

theorem checked_congr (o : OFMode) (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.checked o b') = onStmt <$> lowerStmt rs (.checked o b) := by stmt_congr

theorem ite_congr (c : RawExpr) (ht : lowerList rs t' = onList <$> lowerList rs t)
    (he : lowerList rs e' = onList <$> lowerList rs e) :
    lowerStmt rs (.ite c t' e') = onStmt <$> lowerStmt rs (.ite c t e) := by stmt_congr

theorem try_congr (r : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (code : Option String) {ok ok' err err' pnc pnc' other other' : List RawStmt}
    (hj : (RawStmt.tryCall r g args rets ok' err' code pnc' other').hasJump =
      (RawStmt.tryCall r g args rets ok err code pnc other).hasJump)
    (h1 : lowerList rs ok' = onList <$> lowerList rs ok)
    (h2 : lowerList rs err' = onList <$> lowerList rs err)
    (h3 : lowerList rs pnc' = onList <$> lowerList rs pnc)
    (h4 : lowerList rs other' = onList <$> lowerList rs other) :
    lowerStmt rs (.tryCall r g args rets ok' err' code pnc' other') =
      onStmt <$> lowerStmt rs (.tryCall r g args rets ok err code pnc other) := by stmt_congr

omit [FreshNames] in
theorem lowerReturn_ok {ns : List String} {e : RawExpr} {pre : List RawStmt}
    (h : lowerReturn ns e = .ok pre) : unrollLoops pre = pre := by
  unfold lowerReturn at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  all_goals subst h
  all_goals first | rfl | exact unrollLoops_map _ (fun _ => rfl) _

theorem ret_congr (e : Option RawExpr) : lowerStmt rs (.ret e) = onStmt <$> lowerStmt rs (.ret e) := by
  stmt_congr
  refine bind_congr (m := LowerM) fun fl => ?_
  split
  · split
    · split
      · simp [unrollStmt, unrollLoops, RawStmt.setBool]
      · simp only [map_bind]
        refine lift_bind_congr _ _ _ fun pre h => ?_
        simp [unrollStmt, unrollLoops, unrollLoops_append, RawStmt.setBool, lowerReturn_ok h]
    · rfl
  · rfl

/-- A statement without blocks lowers to output the erasure leaves alone. -/
theorem leaf_congr (s : RawStmt) (h : s.blocks = []) :
    lowerStmt rs s = onStmt <$> lowerStmt rs s := by
  cases s <;> first
    | (cases h; done)
    | exact ret_congr _
    | (stmt_congr; done)
    | (stmt_congr; simp [RawStmt.setBool, unrollStmt, map_throw])

theorem nil_congr : lowerList rs [] = onList <$> lowerList rs [] := by
  rw [fixed.1]; rfl

local macro "loop_congr " e:term : tactic => `(tactic|
  (simp only [fixed.2.1 _, stmtStep]
   rw [fixed.2.2 rs, fixed.2.2 rs, ← factoredStep_eq, ← factoredStep_eq]
   simp only [factoredStep, loopParts, loopGuard]
   simpa [*] using $e))

theorem for_congr (a : RawLoopSpec) (i u : List RawStmt) (c : Option RawExpr)
    (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.forLoop {} (unrollLoops i) c (unrollLoops u) b') =
      onStmt <$> lowerStmt rs (.forLoop a i c u b) := by
  loop_congr loopFinish_congr a (c.getD (.bool true)) i u false (lowerList rs b)

theorem doWhile_congr (a : RawLoopSpec) (c : RawExpr)
    (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.doWhile {} b' c) = onStmt <$> lowerStmt rs (.doWhile a b c) := by
  loop_congr loopFinish_congr a c [] [] true (lowerList rs b)

theorem loop_congr (a : RawLoopSpec) (c : RawExpr)
    (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.loop {} c b') = onStmt <$> lowerStmt rs (.loop a c b) := by
  loop_congr loopFinish_congr a c [] [] false (lowerList rs b)

/-- A `while` whose condition has no effect: the specification plays no part. -/
theorem while_congr (a : RawLoopSpec) (c : RawExpr) (hc : c.hasIncDec = false)
    (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.whileLoop {} c b') = onStmt <$> lowerStmt rs (.whileLoop a c b) := by
  loop_congr loopFinish_congr a c [] [] false (lowerList rs b)

/-- `lowerLoop`'s rewrite of an unannotated `while` with an effectful condition. -/
theorem lowerStmt_while_effectful (a : RawLoopSpec) (c : RawExpr) (b : List RawStmt)
    (hc : c.hasIncDec = true) (ha : loopAnnotated (.whileLoop a c b) = false) :
    lowerStmt rs (.whileLoop a c b) =
      lowerStmt rs (.whileLoop a (.bool true) [.ite (.unop .not c) [.brk] [], .block b]) := by
  simp only [fixed.2.1 _, stmtStep]
  rw [fixed.2.2 rs (.whileLoop a c b), ← factoredStep_eq]
  simp [loopAnnotated] at ha
  simp [factoredStep, loopParts, loopGuard, loopRewrite, hc, ha]

/-- **The effectful-condition case.** The unrolled `while` lowers as the
rewritten loop `while (true) { if (!c) break; body }` does, under any
specification `a'`, up to the erasure. -/
theorem while_effectful_congr (a' : RawLoopSpec) (c : RawExpr) (hc : c.hasIncDec = true)
    (hb : lowerList rs b' = onList <$> lowerList rs b) :
    lowerStmt rs (.whileLoop {} c b') = onStmt <$>
      lowerStmt rs (.whileLoop a' (.bool true) [.ite (.unop .not c) [.brk] [], .block b]) := by
  rw [lowerStmt_while_effectful {} c b' hc rfl]
  exact while_congr a' _ (by simp [RawExpr.hasIncDec, RawExpr.any])
    (list_congr (ite_congr _ (list_congr (leaf_congr .brk rfl) rfl nil_congr) nil_congr) rfl
      (list_congr (block_congr hb) rfl nil_congr))

end Congr

/-! ### The precondition and the relation -/

mutual

/-- One statement of `unrollCommutes`. -/
def unrollCommutesStmt : RawStmt → Bool
  | .ite _ t e => unrollCommutes t && unrollCommutes e
  | .unchecked b | .checked _ b | .block b => unrollCommutes b
  | .tryCall r g args rets ok err code pnc other =>
    ((unrollStmt (.tryCall r g args rets ok err code pnc other)).hasJump ==
        (RawStmt.tryCall r g args rets ok err code pnc other).hasJump) &&
      unrollCommutes ok && unrollCommutes err && unrollCommutes pnc && unrollCommutes other
  | .whileLoop a c b => !(c.hasIncDec && loopAnnotated (.whileLoop a c b)) && unrollCommutes b
  | .forLoop _ _ _ _ b | .doWhile _ b _ | .loop _ _ b => unrollCommutes b
  | _ => true

/-- The bodies on which lowering commutes with unrolling: at any depth
`lowerLoops` reaches, no annotated `while` has an effectful condition, and a
`try` has the same `hasJump` unrolled. -/
def unrollCommutes : List RawStmt → Bool
  | [] => true
  | s :: ss => unrollCommutesStmt s && unrollCommutes ss

end

omit [FreshNames] in
theorem isJump_unrollStmt (s : RawStmt) : (unrollStmt s).isJump = s.isJump := by
  cases s <;> rfl

mutual

theorem lowerStmt_unrollStmt (rs : Option (List String)) (s : RawStmt)
    (h : unrollCommutesStmt s = true) :
    lowerStmt rs (unrollStmt s) = onStmt <$> lowerStmt rs s := by
  cases s with
  | ite c t e =>
    simp only [unrollCommutesStmt, Bool.and_eq_true] at h
    exact ite_congr c (lowerList_unrollLoops rs t h.1) (lowerList_unrollLoops rs e h.2)
  | block b => exact block_congr (lowerList_unrollLoops rs b (by simpa [unrollCommutesStmt] using h))
  | unchecked b => exact unchecked_congr (lowerList_unrollLoops rs b (by simpa [unrollCommutesStmt] using h))
  | checked o b => exact checked_congr o (lowerList_unrollLoops rs b (by simpa [unrollCommutesStmt] using h))
  | tryCall r g args rets ok err code pnc other =>
    simp only [unrollCommutesStmt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hj, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact try_congr r g args rets code hj (lowerList_unrollLoops rs ok h1)
      (lowerList_unrollLoops rs err h2) (lowerList_unrollLoops rs pnc h3) (lowerList_unrollLoops rs other h4)
  | whileLoop a c b =>
    simp only [unrollCommutesStmt, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    have hb := lowerList_unrollLoops rs b h.2
    cases hc : c.hasIncDec with
    | false => exact while_congr a c hc hb
    | true =>
      have ha := h.1.resolve_left (by simp [hc])
      rw [lowerStmt_while_effectful a c b hc ha]
      exact while_effectful_congr a c hc hb
  | forLoop a i c u b =>
    exact for_congr a i u c (lowerList_unrollLoops rs b (by simpa [unrollCommutesStmt] using h))
  | doWhile a b c => exact doWhile_congr a c (lowerList_unrollLoops rs b (by simpa [unrollCommutesStmt] using h))
  | loop a c b => exact loop_congr a c (lowerList_unrollLoops rs b (by simpa [unrollCommutesStmt] using h))
  | _ => exact leaf_congr _ rfl

/-- **Lowering commutes with unrolling, up to the erasure.** On a body with
`unrollCommutes`, `lowerList` of the unrolled body is `lowerList` of the body
with the specifications of its output erased: as computations in `LowerM`, so
the abrupt lists, the flags, the elaborator's state and the errors agree. -/
theorem lowerList_unrollLoops (rs : Option (List String)) (ss : List RawStmt)
    (h : unrollCommutes ss = true) :
    lowerList rs (unrollLoops ss) = onList <$> lowerList rs ss := by
  cases ss with
  | nil => exact nil_congr
  | cons s ss =>
    simp only [unrollCommutes, Bool.and_eq_true] at h
    exact list_congr (lowerStmt_unrollStmt rs s h.1) (isJump_unrollStmt s) (lowerList_unrollLoops rs ss h.2)

end

/-- The same on `lowerLoops`, the entry the elaborator calls. -/
theorem lowerLoops_unrollLoops (rs : Option (List String)) (ss : List RawStmt)
    (h : unrollCommutes ss = true) :
    lowerLoops rs (unrollLoops ss) = eraseSpecs <$> lowerLoops rs ss := by
  simp [lowerLoops, lowerList_unrollLoops rs ss h]

/-- Both sides, erased, are one computation. -/
theorem eraseSpecs_lowerLoops_unrollLoops (rs : Option (List String)) (ss : List RawStmt)
    (h : unrollCommutes ss = true) :
    eraseSpecs <$> lowerLoops rs (unrollLoops ss) = eraseSpecs <$> lowerLoops rs ss := by
  simp [lowerLoops_unrollLoops rs ss h, unrollLoops_idem]

/-- **The effectful-condition case, on a body.** With `c` effectful the
unrolled `while a c b` lowers as the rewritten `while (true) { if (!c) break; b }`
does under any specification, up to the erasure; for an annotated `a` that is
not how `while a c b` itself lowers (`Examples/Site/Playground/LowerUnroll.lean`). -/
theorem lowerStmt_unroll_effectful (rs : Option (List String)) (a a' : RawLoopSpec) (c : RawExpr)
    (b : List RawStmt) (hc : c.hasIncDec = true) (hb : unrollCommutes b = true) :
    lowerStmt rs (unrollStmt (.whileLoop a c b)) = onStmt <$>
      lowerStmt rs (.whileLoop a' (.bool true) [.ite (.unop .not c) [.brk] [], .block b]) :=
  while_effectful_congr a' c hc (lowerList_unrollLoops rs b hb)

end Solidity.Site.Playground.LowerUnrollProof
