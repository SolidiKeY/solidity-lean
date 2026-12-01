import Solidity.Syntax.Elab.Values

/-! A recursive frame runner retaining the callback and placement results.
Erasure recovers the legacy local frame expression, including failures. This
module does not assert that a frame occurred in any public caller. -/
namespace Solidity.ElabCallTrace

/-- The exact inputs used by a recursive frame, before its statement callback. -/
structure RecursiveFrameInput (C : Contract) (F : Ctx) where
  alias : String
  params : List Var
  rets : List Var
  raw : List RawStmt
  outer : ElabScope
  funs : List (Name × FunDecl)
  selfFrame : Bool
  locals : ECtx
  start : Nat
  afterLowerCounter : Nat
  placementNames : List Var
  depth : Nat
  below : Unit → Prog C F F

/-- Keep both final mutable states, even though the legacy frame discards memo. -/
structure RecursiveFrameOutput (C : Contract) (F : Ctx) where
  elaborated : SProg C
  afterLocals : ECtx × Nat
  afterMemo : CallMemo
  placed : Blk C F

variable {C : Contract} {F : Ctx}

/-- Push the actual recursive frame and reset the same scope flags as the
local frame expression. Outer scope fields not listed here are retained. -/
def RecursiveFrameInput.scope (input : RecursiveFrameInput C F) : ElabScope :=
  let rf : RecFrame :=
    { name := input.alias, params := input.params, rets := input.rets,
      depth := input.depth, below := ⟨C, F, input.below⟩ }
  { input.outer with
    funs := input.funs, top := false, selfFrame := input.selfFrame, unchecked := false,
    inlined := (input.start, input.afterLowerCounter) :: input.outer.inlined,
    recs := rf :: input.outer.recs }

/-- Run the supplied statement callback with the legacy frame's empty initial
memo, retaining its full result before performing the actual placement. -/
def runRecursiveFrame [FreshNames] (stmt : List RawStmt → ElabM (SProg C))
    (input : RecursiveFrameInput C F) : Except String (RecursiveFrameOutput C F) := do
  let ((parts, afterLocals), afterMemo) ←
    (((stmt input.raw).run input.scope).run
      (input.locals, input.afterLowerCounter)).run {}
  let placed ← SProg.chain input.placementNames F parts
  pure ⟨parts, afterLocals, afterMemo, placed⟩

/-- The legacy local frame returns the placed block and final fresh counter. -/
def RecursiveFrameOutput.erase (output : RecursiveFrameOutput C F) : Prog C F F × Nat :=
  (.cons (.block output.placed.2) .nil, output.afterLocals.2)

/-- Exact erasure for every callback and input, including callback or placement
failure. The same `FreshNames` instance is used on both sides. This compares
frame computations; it is not a caller-occurrence or public-producer theorem. -/
theorem runRecursiveFrame_erase [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C)) (input : RecursiveFrameInput C F) :
    (runRecursiveFrame stmt input).map RecursiveFrameOutput.erase =
      (do
        let (parts, (_, kEnd)) ←
          (stmt input.raw).runFrom input.scope (input.locals, input.afterLowerCounter)
        let ⟨_, block⟩ ← SProg.chain input.placementNames F parts
        pure (.cons (.block block) .nil, kEnd)) := by
  unfold runRecursiveFrame ElabM.runFrom StateT.run'
  simp only [StateT.run]
  cases hrun : (stmt input.raw).run input.scope
      (input.locals, input.afterLowerCounter) {} with
  | error err => rfl
  | ok output =>
    rcases output with ⟨⟨parts, locals, counter⟩, memo⟩
    dsimp only [Bind.bind, Except.bind, Functor.map, Except.map]
    cases hchain : SProg.chain input.placementNames F parts with
    | error err => rfl
    | ok placed => cases placed; rfl

/-- Success records the actual callback result and both final state layers,
followed by the exact placement. This is a frame equation, not caller occurrence. -/
theorem runRecursiveFrame_eq_ok_iff [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C)) (input : RecursiveFrameInput C F)
    (output : RecursiveFrameOutput C F) :
    runRecursiveFrame stmt input = .ok output ↔
      (((stmt input.raw).run input.scope).run
        (input.locals, input.afterLowerCounter)).run {} =
        .ok ((output.elaborated, output.afterLocals), output.afterMemo) ∧
      SProg.chain input.placementNames F output.elaborated = .ok output.placed := by
  rcases output with ⟨parts', locals', memo', placed'⟩
  unfold runRecursiveFrame
  simp only [StateT.run]
  cases hrun : (stmt input.raw).run input.scope
      (input.locals, input.afterLowerCounter) {} with
  | error err => simp only [Bind.bind, Except.bind, reduceCtorEq, false_and]
  | ok result =>
    rcases result with ⟨⟨parts, locals⟩, memo⟩
    cases hchain : SProg.chain input.placementNames F parts with
    | error err =>
      simp_all only [Bind.bind, Except.bind, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq,
        and_assoc, false_iff, not_and]
      intro hp _ _
      subst parts'
      simp only [hchain, reduceCtorEq, not_false_eq_true]
    | ok placed =>
      simp_all only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
        RecursiveFrameOutput.mk.injEq, Prod.mk.injEq, and_assoc, and_congr_right_iff]
      intro hp _ _
      subst parts'
      simp only [hchain, Except.ok.injEq]


/-- The legacy lazy unrolling thunk. Later failures keep the original panic
fallback; constructing this function does not execute those later frames. -/
def recursiveFrameThunk [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F) : Unit → Prog C F F :=
  fun _ => recUnroll Prog.recBase
    (fun n bt => match (runRecursiveFrame stmt (input n bt)).map RecursiveFrameOutput.erase with
      | .ok (Q, _) => Q
      | .error _ => .cons (.assert (.simple (.bool false))) .nil) recDepth

/-- Check the first recursive frame once, retaining its detailed output beside
the same lazy unrolling expression as the legacy caller. Only the caller counter is
updated; the frame's final locals and memo remain in the returned output. -/
def checkFirstRecursiveFrame [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F) :
    ElabM ((Unit → Prog C F F) × RecursiveFrameOutput C F) := do
  let output ← ElabM.lift
    (runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)))
  modify fun (Γc, _) => (Γc, output.afterLocals.2)
  pure (recursiveFrameThunk stmt input, output)

/-- Universal erasure includes the initial check's failure, caller-state update,
and unchanged lazy panic fallback; no successful-run assumption is needed. -/
theorem checkFirstRecursiveFrame_erase [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F) :
    Prod.fst <$> checkFirstRecursiveFrame stmt input =
      (do
        let frame n bt := (runRecursiveFrame stmt (input n bt)).map RecursiveFrameOutput.erase
        let (_, kEnd) ← ElabM.lift (frame (recDepth - 1) (fun _ => Prog.recBase))
        modify fun (Γc, _) => (Γc, kEnd)
        pure (fun _ => recUnroll Prog.recBase
          (fun n bt => match frame n bt with
            | .ok (Q, _) => Q
            | .error _ => .cons (.assert (.simple (.bool false))) .nil) recDepth)) := by
  funext sc locals memo
  unfold checkFirstRecursiveFrame recursiveFrameThunk
  cases h : runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) <;>
    simp only [Bind.bind, Pure.pure, ElabM.lift, StateT.lift, StateT.bind, StateT.pure, ReaderT.bind,
      ReaderT.pure, Functor.map, StateT.map, h,
      Except.map, Except.bind, RecursiveFrameOutput.erase] <;> rfl

/-- Success identifies the exact eager frame output and preserves the caller's
locals and memo. Frame-local memo is retained in `output`, not installed in the
caller. This still does not assert that a public caller invoked the helper. -/
theorem checkFirstRecursiveFrame_eq_ok_iff [FreshNames]
    (stmt : List RawStmt → ElabM (SProg C))
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo)
    (thunk : Unit → Prog C F F) (output : RecursiveFrameOutput C F)
    (afterLocals : ECtx × Nat) (afterMemo : CallMemo) :
    (((checkFirstRecursiveFrame stmt input).run sc).run locals).run memo =
        .ok (((thunk, output), afterLocals), afterMemo) ↔
      runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) = .ok output ∧
      afterLocals = (locals.1, output.afterLocals.2) ∧ afterMemo = memo ∧
      thunk = recursiveFrameThunk stmt input := by
  unfold checkFirstRecursiveFrame
  cases h : runRecursiveFrame stmt (input (recDepth - 1) (fun _ => Prog.recBase)) <;>
    simp only [ReaderT.run, StateT.run, Bind.bind, Pure.pure, ElabM.lift,
      StateT.lift, StateT.bind, StateT.pure, ReaderT.bind, ReaderT.pure,
      Except.bind, Except.pure]
  all_goals try dsimp [modify, modifyGet, MonadStateOf.modifyGet, monadLift,
    MonadLift.monadLift, StateT.modifyGet, Pure.pure, StateT.pure, Except.pure]
  all_goals simp_all only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq]
  all_goals grind only

end Solidity.ElabCallTrace
