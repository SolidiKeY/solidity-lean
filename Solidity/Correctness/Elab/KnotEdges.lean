import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.MeasureV3
import Solidity.Correctness.Elab.CallValueCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-!
# Actual callback boundary of the elaborator knot

These equations concern the bodies of `knotF`, before any measure cut. They
assert neither stability of the knot nor a decrease for every recursive call.
-/
namespace Solidity.ElabAgree

open Semantics

private theorem byteBind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (run : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases run
  | ok a => exact ⟨a, rfl, run⟩

private theorem implicitByteCast_height [FreshNames] (C : Contract) (Γ : ECtx)
    (n : Option Nat) (original e out : RawExpr) (run : toBytesAt? C Γ n original e = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height e + 10 := by
  cases n with
  | none => cases run; omega
  | some n =>
    unfold toBytesAt? toBytesAt at run
    cases literal : original.bytesLit? with
    | some bs =>
      cases aligned : bytesAlign n bs with
      | error err => simp only [literal, aligned, bind, Except.bind] at run; cases run
      | ok k =>
        simp only [literal, aligned, bind, Except.bind, pure, Except.pure] at run
        cases run
        simp only [ElabCallHeight.height]
        omega
    | none =>
      simp only [literal, pure_bind] at run
      cases width : bytesOf? C Γ original with
      | none => simp only [width] at run; cases run; omega
      | some m =>
        simp only [width] at run
        split at run
        · cases run; omega
        · split at run
          · cases run; exact ElabV3.widenBytes_height m n e
          · cases run

private theorem bytesStmt_own_height [FreshNames] (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : bytesStmt C Γ s = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 := by
  unfold bytesStmt at run
  obtain ⟨mapped, step, finish⟩ := byteBind_ok run
  have beforeCast := ElabV3.mapExprsM_weighted_height 16 (by decide)
    (bytesPure C Γ) byteHeight s mapped step
  split at finish
  case h_5 => cases finish; omega
  all_goals
    obtain ⟨converted, cast, finish⟩ := byteBind_ok finish
    cases finish
    have castHeight := implicitByteCast_height C Γ _ _ _ converted cast
    simp only [RawStmt.exprs, ElabCallHeight.heights, Option.toList_some] at beforeCast ⊢
    omega

/-- At the actual byte and narrow preprocessing boundary before hoisting, the
recursive byte-expression bound suffices for the whole statement. Child blocks
remain unchanged, and the bound includes the outgoing direct callee's cost. -/
theorem bytesStmt_narrow_stmtHeight_of_byteHeight [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 := by
  have afterBytes := bytesStmt_own_height C Γb s mid bytes byteHeight
  have narrowHeight (a b : RawExpr) (run : narrowPure C unc Γn a = .ok b) :
      ElabCallHeight.height b ≤ 11 * ElabCallHeight.height a :=
    ElabNarrowBounds.narrowPure_height_le_fresh C unc Γn a b run
  have afterNarrow := ElabV3.mapExprsM_weighted_height 11 (by decide)
    (narrowPure C unc Γn) narrowHeight mid out narrow
  have own := ElabV2.exprs_le_stmtHeight s
  have blocks := (RawStmt.mapExprsM_blocks (narrowPure C unc Γn) mid out narrow).trans
    (RawStmt.bytesStmt_blocks C Γb s mid bytes)
  have bound : ElabV2.stmtHeight out ≤ (176 * ElabV2.stmtHeight s + 110) + 9 :=
    RawStmt.stmtHeight_le_of_blocks_eq blocks (by omega) (by omega)
  omega

/-- The measured byte-expression bound discharges the statement-height bound for the
default fresh-name instance. -/
theorem bytesStmt_narrow_stmtHeight (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_of_byteHeight C Γb Γn unc s mid out bytes narrow
    (ElabV3.bytesPure_weighted_height C Γb)

variable [FreshNames] (C : Contract)

omit [FreshNames] in
private theorem lift_ok {α : Type} (a : α) :
    ElabM.lift (pure a) = (pure a : ElabM α) := rfl

omit [FreshNames] in
private theorem liftM_ok {α : Type} (a : α) :
    (liftM (pure a : Except String α) : ElabM α) = pure a := rfl

attribute [local simp] lift_ok liftM_ok

omit [FreshNames] in
/-- Named-argument ordering leaves the three atomic inputs unchanged. -/
theorem orderNamed_leaves (fs : List (Name × FunDecl)) :
    (∀ n, RawExpr.orderNamed fs (.num n) = pure (.num n)) ∧
    (∀ x, RawExpr.orderNamed fs (.name x) = pure (.name x)) ∧
    (∀ b, RawExpr.orderNamed fs (.bool b) = pure (.bool b)) :=
by
  refine ⟨?_, ?_, ?_⟩ <;> intro a
  all_goals
    unfold RawExpr.orderNamed RawExpr.mapM
    cases h : RawExpr.mapMSlack + _ with
    | zero => simp [RawExpr.mapMSlack] at h
    | succ fuel => rfl

/-- Byte preprocessing cannot widen a numeric assignment's right-hand side. -/
theorem bytesStmt_assign_num (Γ : ECtx) (x : String) (n : Nat) :
    bytesStmt C Γ (.assign (.name x) (.num n)) =
      pure (.assign (.name x) (.num n)) := by
  have hb (w : Option Nat) : toBytesAt? C Γ w (.num n) (.num n) = pure (.num n) := by
    cases w <;> simp [toBytesAt?, toBytesAt, RawExpr.bytesLit?, (bytesOf?_other C Γ).1]
  simp [bytesStmt, RawStmt.mapExprsM, bytesPure_other, hb]

omit [FreshNames] in
private theorem map_block {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr)
    (ss : List RawStmt) : RawStmt.mapExprsM f (.block ss) = pure (.block ss) := rfl

omit [FreshNames] in
private theorem map_eval_nil {m : Type → Type} [Monad m] [LawfulMonad m] (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.eval []) = pure (.eval []) := by simp [RawStmt.mapExprsM]

omit [FreshNames] in
private theorem map_loop_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.loop {} (.bool true) []) =
      (do let c ← f (.bool true); pure (.loop {} c [])) := by
  simp [RawStmt.mapExprsM, RawLoopSpec.mapM]

private theorem bytes_block (Γ : ECtx) (ss : List RawStmt) :
    bytesStmt C Γ (.block ss) = pure (.block ss) := rfl

private theorem bytes_eval_nil (Γ : ECtx) :
    bytesStmt C Γ (.eval []) = pure (.eval []) := rfl

private theorem bytes_loop_nil (Γ : ECtx) :
    bytesStmt C Γ (.loop {} (.bool true) []) = pure (.loop {} (.bool true) []) := by
  simp [bytesStmt, map_loop_nil, bytesPure_other]

attribute [local simp] map_block map_eval_nil map_loop_nil bytes_block bytes_eval_nil bytes_loop_nil

private theorem stmtP_block (rc : ElabRec C) (ss : List RawStmt) (sc : ElabScope)
    (hh : rc.hoistStmt (.block ss) = pure ([], .block ss)) :
    Agree sc (elabStmtPWith C rc (.block ss)) (rc.elabStmt1 (.block ss)) := by
  intro st m
  simp [elabStmtPWith, RawStmt.mapExprsM, bytesStmt, RawStmt.exprs, hh]
  rfl

/-- A block enters its real children through the supplied statement callbacks,
with the branch's reader and local restoration discipline. -/
theorem knotF_block (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (ss : List RawStmt) (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.block ss)))
      (elabBranchWith C (fun s => k (.stmt s)) ss) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_block C _ ss sc (by rfl)

/-- Structural numeric leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_num
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (n : Nat) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.num n) =
      pure ([], .num n) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_num C _ n

/-- Structural name leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_name
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (x : String) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.name x) =
      pure ([], .name x) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_name C _ x

/-- Structural Boolean leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_bool
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (b : Bool) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.bool b) =
      pure ([], .bool b) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_bool C _ b

private theorem stmtP_eval (rc : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.eval []) = pure ([], .eval [])) :
    Agree sc (elabStmtPWith C rc (.eval [])) (rc.elabStmt1 (.eval [])) := by
  intro st m
  simp [elabStmtPWith, RawStmt.mapExprsM, bytesStmt, RawStmt.exprs, hh]
  rfl

/-- The empty evaluation leaf does not call any supplied callback. -/
theorem knotF_eval_nil (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) : Agree (α := SProg C) sc (knotF C k (.stmt (.eval []))) (pure []) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_eval C _ sc (by rfl)

omit [FreshNames] in
private theorem exprs_loop_nil :
    RawStmt.exprs (.loop {} (.bool true) []) = [.bool true] := rfl

private theorem stmtP_loop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.loop {} (.bool true) []) = pure ([], .loop {} (.bool true) []))
    (hh' : rd.hoistStmt (.loop {} (.bool true) []) = pure ([], .loop {} (.bool true) []))
    (h1 : Agree sc (rc.elabStmt1 (.loop {} (.bool true) []))
      (rd.elabStmt1 (.loop {} (.bool true) []))) :
    Agree sc (elabStmtPWith C rc (.loop {} (.bool true) []))
      (elabStmtPWith C rd (.loop {} (.bool true) [])) := by
  simp [elabStmtPWith, exprs_loop_nil,
    orderNamed_leaves, fnPure_other, narrowPure_other,
    narrowWholeUse?_other, hh, hh']
  agree_run
  all_goals exact h1

private theorem stmt1_loop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hc : ∀ Γ, Agree sc (rc.loopExpr Γ .bool (.bool true) "condition")
      (rd.loopExpr Γ .bool (.bool true) "condition"))
    (hb : ∀ Γ, Agree sc (rc.elabScope Γ []) (rd.elabScope Γ [])) :
    Agree sc (elabStmt1With C rc (.loop {} (.bool true) []))
      (elabStmt1With C rd (.loop {} (.bool true) [])) := by
  unfold elabStmt1With
  dsimp only
  agree_run
  all_goals first | exact hc _ | exact hb _

omit [FreshNames] in
/-- An empty branch has no statement callback, and leaves both states intact. -/
theorem elabBranchWith_nil (stmt : RawStmt → ElabM (SProg C)) :
    elabBranchWith C stmt [] = pure [] := rfl

/-- The empty true-loop leaf elaborates without consulting supplied callbacks. -/
theorem knotF_loop_nil (k k' : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.loop {} (.bool true) [])))
      (knotF C k' (.stmt (.loop {} (.bool true) []))) := by
  unfold knotF elabStmtPClosedWith
  apply stmtP_loop_agree C _ _ sc (by rfl) (by rfl)
  dsimp only [elabRecWithProducers, elabRecWithCallbacks]
  unfold elabStmt1ClosedWith
  apply stmt1_loop_agree C _ _ sc
  · intro Γ
    dsimp only [elabRecWithProducers, elabRecWithCallbacks]
    unfold loopExprWith
    simp only [hoistWithCallbacks_bool]
    exact agree_refl _ _
  · intro Γ
    dsimp only [elabRecWithProducers, elabRecWithCallbacks]
    unfold elabScopeWith
    simp only [elabBranchWith_nil]
    exact agree_refl _ _

private theorem hoistAssignWith_zero (H : RawExpr → ElabM (SProg C × RawExpr))
    (h0 : H (.num 0) = pure ([], .num 0))
    (hx : H (.name "x") = pure ([], .name "x")) :
    hoistAssignWith C H (.name "x") (.num 0) = pure ([], .assign (.name "x") (.num 0)) := by
  have ht : hoistTopWith C H (.num 0) = pure ([], .num 0) := by
    change H (.num 0) = _
    exact h0
  change (do
    let (P, l, r) ← (do
      let (P, r) ← hoistTopWith C H (.num 0)
      let (P, r) ← do
        let Γ ← nctx
        match synth C Γ (.name "x"), synth C Γ r with
        | .ok (.mpath (.ref _) (.loc _)), .ok (.path (.ref R) sp) =>
          match hm : (Ty.ref R).mapFree with
          | true => do
            let y ← captureRef C "mv" (.mem R) r
            pure (P ++ [SStmt.of Γ (.declMem R y (some (.copy sp hm)) rfl hm)], RawExpr.name (toString y))
          | false => throw "a copy into memory of a type that holds a mapping"
        | _, _ => pure (P, r)
      let (Pc, r) ← if (RawExpr.name "x").hasIncDec then captureExpr C r else pure ([], r)
      let (Q, l) ← H (.name "x")
      pure (P ++ Pc ++ Q, l, r))
    pure (P, RawStmt.assign l r)) = _
  simp only [ht, hx, pure_bind, RawExpr.hasIncDec, RawExpr.any, List.append_nil, List.nil_append]
  have hs (Γ : NCtx) : synth C Γ (.num 0) =
      .ok (.val .uint (.simple (.lit 0 (by decide)))) := by
    rw [synth]
    rfl
  simp [hs]
  funext sc st m
  rfl

omit [FreshNames] in
private theorem map_assign_zero {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.assign (.name "x") (.num 0)) =
      (do let l ← f (.name "x"); let r ← f (.num 0); pure (.assign l r)) := rfl

private theorem stmtP_assign_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.assign (.name "x") (.num 0)) = pure ([], .assign (.name "x") (.num 0)))
    (hh' : rd.hoistStmt (.assign (.name "x") (.num 0)) = pure ([], .assign (.name "x") (.num 0)))
    (h1 : Agree sc (rc.elabStmt1 (.assign (.name "x") (.num 0)))
      (rd.elabStmt1 (.assign (.name "x") (.num 0)))) :
    Agree sc (elabStmtPWith C rc (.assign (.name "x") (.num 0)))
      (elabStmtPWith C rd (.assign (.name "x") (.num 0))) := by
  simp [elabStmtPWith, map_assign_zero, orderNamed_leaves, fnPure_other,
    bytesStmt_assign_num, narrowPure_other, hh, hh']
  agree_run
  all_goals exact h1

/-- The actual `x = 0;` entry is independent of every supplied callback.
This includes a replacement at any statement entry, including a custom revert. -/
theorem knotF_assign_zero (k k' : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.assign (.name "x") (.num 0))))
      (knotF C k' (.stmt (.assign (.name "x") (.num 0)))) := by
  unfold knotF elabStmtPClosedWith
  apply stmtP_assign_agree C _ _ sc
  · change (do let _ ← nctx; hoistAssignWith C _ (.name "x") (.num 0)) = _
    rw [hoistAssignWith_zero C _ (hoistWithCallbacks_num C k 0) (hoistWithCallbacks_name C k "x")]
    rfl
  · change (do let _ ← nctx; hoistAssignWith C _ (.name "x") (.num 0)) = _
    rw [hoistAssignWith_zero C _ (hoistWithCallbacks_num C k' 0) (hoistWithCallbacks_name C k' "x")]
    rfl
  · dsimp only [elabRecWithProducers, elabRecWithCallbacks, elabStmt1ClosedWith]
    intro st m
    rfl


/-- The frozen initializer-only `for` lowers to its real block, with no state change. -/
theorem lower_for_init_eval :
    lowerLoops none [.forLoop {} [.eval []] none [] []] =
      pure [.block [.eval [], .loop {} (.bool true) []]] := by
  funext sc st m
  simp [lowerLoops, LowerKernel.fixed.1, LowerKernel.fixed.2.1, LowerKernel.fixed.2.2,
    LowerKernel.listStep, LowerKernel.stmtStep, LowerKernel.loopStep, LowerKernel.loopFinish]

omit [FreshNames] in
private theorem map_for_init_eval {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.forLoop {} [.eval []] none [] []) =
      pure (.forLoop {} [.eval []] none [] []) := by
  simp [RawStmt.mapExprsM, RawLoopSpec.mapM]

private theorem bytes_for_init_eval (Γ : ECtx) :
    bytesStmt C Γ (.forLoop {} [.eval []] none [] []) =
      pure (.forLoop {} [.eval []] none [] []) := by
  simp [bytesStmt, map_for_init_eval]

private theorem stmtP_for_init_eval (rc : ElabRec C) (sc : ElabScope) :
    Agree sc (elabStmtPWith C rc (.forLoop {} [.eval []] none [] []))
      (rc.elabStmtsP [.block [.eval [], .loop {} (.bool true) []]]) := by
  intro st m
  simp [elabStmtPWith, map_for_init_eval, bytes_for_init_eval,
    lower_for_init_eval]
  rfl

/-- The real lowering edge is retained: the source `for` calls its lowered block. -/
theorem knotF_for_init_eval (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.forLoop {} [.eval []] none [] [])))
      (elabStmtsPWith C (fun s => k (.stmt s)) [.block [.eval [], .loop {} (.bool true) []]]) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_for_init_eval C _ sc

private theorem hoistWith_assign_zero (rc : ElabRec C)
    (h0 : rc.hoist (.num 0) = pure ([], .num 0)) :
    hoistWith C rc (.assign (.name "x") (.num 0)) =
      (do let Q ← rc.elabStmtsP [.assign (.name "x") (.num 0)]; pure (Q, .num 0)) := by
  have hf : (liftM (RawExpr.assign (.name "x") (.num 0)).foldConst : ElabM RawExpr) =
      pure (.assign (.name "x") (.num 0)) := rfl
  have hc : captureExpr C (.num 0) = pure ([], .num 0) := rfl
  have ha : forceArg C (.num 0) = pure ([], .num 0) := rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  rw [h0]
  simp only [pure_bind, hc, ha, ite_self, List.nil_append]
  funext sc st m
  rfl

/-- The expression-to-statement direction is real: evaluating `x = 0` writes
`x = 0;` through the supplied statement entry, and returns the numeric value. -/
theorem knotF_hoist_assign_zero (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    (knotF C k (.hoist (.assign (.name "x") (.num 0))) : ElabM (SProg C × RawExpr)) =
      (do let Q ← k (.stmt (.assign (.name "x") (.num 0))); pure (Q, .num 0)) := by
  unfold knotF
  dsimp only
  rw [hoistWith_assign_zero C _ (hoistWithCallbacks_num C k 0)]
  change (do let Q ← elabStmtsPWith C (fun s => k (.stmt s)) [.assign (.name "x") (.num 0)]
             pure (Q, RawExpr.num 0)) = _
  simp [elabStmtsPWith]

end Solidity.ElabAgree
