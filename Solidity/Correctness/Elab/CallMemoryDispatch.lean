import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Stmt

/-! The callback-free prefix and the two actual statement sites of memory dispatch. -/
namespace Solidity.ElabAgree

open Semantics
variable (C : Contract) [FreshNames]

/-- Joint output of memory dispatch's preparation, before either callback. -/
structure MemoryDispatchInput where
  pre : List RawStmt
  dstTy : RawTy
  dst : String
  cands : List (String × Nat)
  tag : RawExpr
  actuals : List RawExpr

/-- The production preparation, including validation, refusals and fresh names. -/
def memoryDispatchPrefix (h : RawExpr) (ty : String) (args : List RawExpr) :
    ElabM MemoryDispatchInput := do
  let some (ps, [r], false) := fnParts? ty
    | throw "memory dispatch needs an internal signature with one memory return"
  let dstTy : RawTy ← if r == "bytesmemory" then pure (.named "bytes") else
    match fnRefElem? C r, fnRefStruct? C r with
    | some (e, false), _ => pure (.array (.named e))
    | none, some (st, false) => pure (.named st)
    | _, _ => throw s!"memory dispatch returns a {r}, not a memory reference"
  unless ps.length == args.length do
    throw s!"memory dispatch takes {ps.length} arguments, not {args.length}"
  if let some c := ps.find? fun c =>
      (fnRefElem? C c).isNone && (fnRefStruct? C c).isNone && (fnCompTy? C c).isNone then
    throw s!"memory dispatch: a function type with a {c} parameter is not modelled"
  let scope := (← read).funs
  let taken := fnTaken C
  let mut cands : List (String × Nat) := []
  for ((g, d), i) in C.funs.zipIdx do
    if fnInternal C g && FunDecl.sigTy? C d == some ty && fnReachable C g then
      if scope.any (·.1 == g) then cands := cands ++ [(g, i + 1)]
      else if taken.contains g then
        throw s!"memory dispatch may call {g}, which is not declared before this function"
  -- A zero-argument dispatch keeps its original capture of the tag first.
  let (pre, tag, as) ← if args.isEmpty then do
      let t := toString (← freshCapture "se")
      pure ([.decl (.named ty) t (some h)], RawExpr.name t, [])
    else dispatchCaptures C h ty ps args
  let dst := toString (← freshCapture "mv")
  pure ⟨pre, dstTy, dst, cands, tag, as⟩

/-- The actual second block, with the original reader's failure-data policy. -/
def MemoryDispatchInput.dispatch (d : MemoryDispatchInput) (sc : ElabScope) : RawStmt :=
  d.cands.foldr (fun (g, t) rest =>
    RawStmt.ite (.binop .eqB d.tag (.num t))
      [.assign (.name d.dst) (.call g d.actuals)] [rest])
    (if sc.selfFrame || sc.retainFailureData then
      .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat)) else .revert)

-- Keep comparisons at the exposed stages instead of reducing the parser,
-- type recognition, candidate analysis or argument elaboration during unification.
attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy?
  fnInternal FunDecl.sigTy? fnReachable fnTaken dispatchCaptures freshCapture
  fnMemoryDispatchWith memoryDispatchPrefix

omit [FreshNames] in
private theorem bind_right {α β : Type} (x : ElabM α) (f g : α → ElabM β)
    (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) :=
  congrArg (fun k => x >>= k) (funext h)

omit [FreshNames] in
private theorem read_twice {α : Type} (f : ElabScope → ElabScope → ElabM α) :
    (do let a ← read; let b ← read; f a b) = (do let a ← read; f a a) := rfl

-- This syntax is local to the equation proof's module.
local syntax "memory_bind_step" term:max term:max : tactic
open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| memory_bind_step $bindLemma:term $readLemma:term) => do
    let t ← getMainTarget
    let some (_, lhs, rhs) := t.eq? | throwError "expected equality"
    if lhs == rhs then
      (← getMainGoal).assign (← mkEqRefl lhs)
      replaceMainGoal []
      return
    if lhs.isAppOfArity ``Bind.bind 6 then
      let a := lhs.getAppArgs
      if a[4]!.isAppOf ``MonadReaderOf.read || a[4]!.isAppOf ``MonadReader.read then
        let f := a[5]!
        if f.isLambda && f.bindingBody!.isAppOfArity ``Bind.bind 6 &&
            f.bindingBody!.getAppArgs[4]! == a[4]! then
          evalTactic (← `(tactic| rw [($readLemma)]))
          return
    unless lhs.isAppOfArity ``Bind.bind 6 && rhs.isAppOfArity ``Bind.bind 6 &&
        lhs.getAppArgs[4]! == rhs.getAppArgs[4]! do
      throwError "not a shared bind"
    evalTactic (← `(tactic| apply $bindLemma; intro))
/-- Factoring only the callback-free prefix leaves the production body unchanged. -/
theorem fnMemoryDispatchWith_prefix (rc : PanicProducerRec C) (h : RawExpr)
    (ty : String) (args : List RawExpr) :
    fnMemoryDispatchWith C rc h ty args = (do
      let d ← memoryDispatchPrefix C h ty args
      let P ← rc.elabStmtsP (d.pre ++ [.declMemory d.dstTy d.dst none])
      let sc ← read
      let Q ← rc.elabStmtsP [d.dispatch sc]
      pure (P ++ Q, .name d.dst)) := by
  unfold fnMemoryDispatchWith memoryDispatchPrefix MemoryDispatchInput.dispatch
  split
  · rename_i ps r hp
    rw [hp]
    dsimp -zeta only
    extract_lets taken cands finish prepare
    let done : MemoryDispatchInput → ElabM (SProg C × RawExpr) := fun d => do
      let P ← rc.elabStmtsP (d.pre ++ [.declMemory d.dstTy d.dst none])
      let sc ← read
      let Q ← rc.elabStmtsP [d.dispatch sc]
      pure (P ++ Q, .name d.dst)
    have htyped : ∀ T, finish T = (prepare T >>= done) := by
      intro T
      dsimp only [finish, prepare, done, MemoryDispatchInput.dispatch]
      repeat' first
        | memory_bind_step bind_right read_twice
        | simp (config := { failIfUnchanged := true }) only [bind_assoc, pure_bind, *]
        | split
        | solve_by_elim
    change _ = (_ >>= done)
    repeat' first
      | simp (config := { zetaDelta := false, failIfUnchanged := true }) only
          [bind_assoc, pure_bind, *]
      | memory_bind_step bind_right read_twice
      | rfl
      | split
      | solve_by_elim
  · split
    · rename_i hn _ ps r hp
      exact False.elim (hn ps r hp)
    · rfl


end Solidity.ElabAgree
