import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
import Solidity.Correctness.Elab.KnotStable.HoistStructConditional
import Solidity.Correctness.Elab.KnotStable.HoistConditional

/-!
Allocation floors for user-call arms. The parent must discharge the local
callback obligations from its actual recursive callbacks. This module imports
the immutable Above framework as a joint-integration input.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics ElabAgree
open ElabAgree.HoistStructConditional
open ElabAgree.HoistConditional

/-- Keep the actual fresh name when composing a callback floor. -/
private theorem fresh_bind_above {α : Type} (n : Nat) (base : String)
    (f : Var → ElabM α) (hf : ∀ i, Above n (f (.fresh base i))) :
    Above n (freshCapture base >>= f) := by
  intro sc st m b st' m' hn h
  obtain ⟨x, st1, m1, hx, hr⟩ := (bind_ran _ _ _ _ _ _).1 h
  obtain ⟨rfl, rfl, rfl⟩ := freshCapture_ran hx
  exact hf st.2 sc (st.1, st.2 + 1) _ b st' m' (Nat.le_trans hn (Nat.le_succ _)) hr

variable (C : Contract) [FreshNames]

/-- A member capture needs only its generated declaration callback. -/
theorem fieldCapture_above (n : Nat) (p : List RawStmt → ElabM (SProg C))
    (name : Name) (member : (Name × Ty) × RawExpr)
    (r : MProd (SProg C) (List RawExpr))
    (hp : ∀ i, Above n (p [captureDecl name member
      (toString (Var.fresh (captureBase member.1.2) i))])) :
    Above n (fieldCapture C p name member r) := by
  unfold fieldCapture
  apply fresh_bind_above
  intro i
  exact above_bind (hp i) (fun _ => above_pure _ _)

/-- The field loop returns names in order, so its continuation needs floors
only for final writes through those captured names. -/
private theorem fields_then_above (n : Nat) (p : List RawStmt → ElabM (SProg C))
    (name : Name) (xs : List ((Name × Ty) × RawExpr))
    (P : SProg C) (initial : List RawExpr)
    (k : MProd (SProg C) (List RawExpr) → ElabM (SProg C × RawExpr))
    (hf : ∀ a ∈ xs, ∀ i, Above n (p [captureDecl name a
      (toString (Var.fresh (captureBase a.1.2) i))]))
    (hk : ∀ P (indices : List Nat), indices.length = xs.length → Above n
      (k ⟨P, initial ++ List.zipWith (fun member i =>
        .name (toString (Var.fresh (captureBase member.1.2) i))) xs indices⟩)) :
    Above n (forIn xs ⟨P, initial⟩ (fieldCapture C p name) >>= k) := by
  induction xs generalizing P initial with
  | nil => simpa only [List.forIn_nil, pure_bind, List.zipWith_nil_left, List.append_nil] using hk P [] rfl
  | cons a xs ih =>
    rw [List.forIn_cons]
    unfold fieldCapture
    simp only [bind_assoc]
    apply fresh_bind_above
    intro i
    apply above_bind (hf a (List.mem_cons_self ..) i)
    intro Q
    simp only [pure_bind]
    change Above n (forIn xs
      ⟨P ++ Q, initial ++ [RawExpr.name (toString (Var.fresh (captureBase a.1.2) i))]⟩
      (fieldCapture C p name) >>= k)
    apply ih (P ++ Q) (initial ++ [RawExpr.name (toString (Var.fresh (captureBase a.1.2) i))])
      (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    intro P indices hi
    simpa only [List.zipWith_cons_cons, List.append_assoc, List.singleton_append] using
      hk P (i :: indices) (congrArg Nat.succ hi)

/-- Both evaluation orders, with exact generated callback shapes. Refusals
before a callback require no successful-run assumption about that callback. -/
theorem structLiteral_above (n : Nat) (p : List RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr)
    (fields : ((C.structFields f).length == args.length) = true →
      C.evalOrder.binaryLeftToRight = true →
      ∀ name, C.structName? f = some name →
      ∀ member ∈ (C.structFields f).zip args, ∀ i, Above n (p [captureDecl name member
      (toString (Var.fresh (captureBase member.1.2) i))]))
    (legacy : ((C.structFields f).length == args.length) = true →
      C.evalOrder.binaryLeftToRight = false → ∀ i, Above n (p
        (finalStmts C f args (toString (Var.fresh "mv" i)))))
    (captured : ((C.structFields f).length == args.length) = true →
      C.evalOrder.binaryLeftToRight = true → ∀ name, C.structName? f = some name →
      ∀ (indices : List Nat), indices.length = ((C.structFields f).zip args).length → ∀ i,
        Above n (p (finalStmts C f (List.zipWith (fun member j =>
          .name (toString (Var.fresh (captureBase member.1.2) j)))
          ((C.structFields f).zip args) indices) (toString (Var.fresh "mv" i))))) :
    Above n (structLiteral C p f args) := by
  unfold structLiteral
  by_cases ha : ((C.structFields f).length == args.length) = true
  · simp only [ha, ↓reduceIte, pure_bind]
    by_cases ho : C.evalOrder.binaryLeftToRight = true
    · simp only [ho, ↓reduceIte]
      cases hs : C.structName? f with
      | none => exact above_throw _ _
      | some name =>
        apply fields_then_above C n p name _ [] [] _ (fields ha ho name hs)
        intro P values hv
        apply fresh_bind_above
        intro i
        exact above_bind (captured ha ho name hs values hv i) (fun _ => above_pure _ _)
    · simp only [ho]
      apply fresh_bind_above
      intro i
      exact above_bind (legacy ha (Bool.not_eq_true _ ▸ ho) i) (fun _ => above_pure _ _)
  · simp only [ha]
    exact above_throw _ _

/-- The actual production struct arm, at its caller scope, complete initial
state and memo. The existing exact arm equality retains the entire output;
only its counter projection is used for the floor conclusion. -/
theorem hoistWith_struct_above (n : Nat) (rc : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr)
    (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (selected : Conversion.select C sc f args = none)
    (hstruct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = true)
    (fields : ((C.structFields f).length == args.length) = true →
      C.evalOrder.binaryLeftToRight = true →
      ∀ name, C.structName? f = some name →
      ∀ member ∈ (C.structFields f).zip args, ∀ i, Above n (rc.elabStmtsP [captureDecl name member
      (toString (Var.fresh (captureBase member.1.2) i))]))
    (legacy : ((C.structFields f).length == args.length) = true →
      C.evalOrder.binaryLeftToRight = false → ∀ i, Above n (rc.elabStmtsP
        (finalStmts C f args (toString (Var.fresh "mv" i)))))
    (captured : ((C.structFields f).length == args.length) = true →
      C.evalOrder.binaryLeftToRight = true → ∀ name, C.structName? f = some name →
      ∀ (indices : List Nat), indices.length = ((C.structFields f).zip args).length → ∀ i,
        Above n (rc.elabStmtsP (finalStmts C f (List.zipWith (fun member j =>
          .name (toString (Var.fresh (captureBase member.1.2) j)))
          ((C.structFields f).zip args) indices) (toString (Var.fresh "mv" i)))))
    (st st' : ECtx × Nat) (m m' : CallMemo) (out : SProg C × RawExpr)
    (floor : n ≤ st.2)
    (ran : run (hoistWith C rc (.call f args)) sc st m = .ok ((out, st'), m')) :
    n ≤ st'.2 := by
  have eq := struct_entry_run rc sc f args generic bytes earlier selected hstruct
  change hoistWith C rc (.call f args) sc st m = _ at ran
  rw [eq] at ran
  exact structLiteral_above C n rc.elabStmtsP f args fields legacy captured
    sc st m out st' m' floor ran

/-- The actual production continuation after argument hoisting, extracted by
an existing fail-closed elaborator rather than a second evaluator. -/
abbrev userCallResult (rc : ElabRec C) (f : String) (P : SProg C)
    (args : List RawExpr) : ElabM (SProg C × RawExpr) :=
  production_call_result% C, rc, f, (P, args)

/-- Exact local scalar-return callback obligation. -/
abbrev ScalarReturnFloor (n : Nat) (rc : ElabRec C) (f : String) (args : List RawExpr) : Prop :=
  ∀ (sc : ElabScope) g (d : FunDecl) r p i,
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .prim p) →
      Above n (rc.elabCall f args (some (.fresh "se" i, p))
        ((lookupBy r d.widths).getD 256) true)

/-- Exact local storage-return callback obligation. -/
abbrev StorageReturnFloor (n : Nat) (rc : ElabRec C) (f : String) (args : List RawExpr) : Prop :=
  ∀ (sc : ElabScope) g (d : FunDecl) r R i,
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .ref R) →
      d.retStorage = true → Above n (rc.elabStorageCall f args R fun Γ v =>
        pure (.of ((v, .alias R) :: Γ) (.declStorage R (.fresh "sp" i)
          (some (.path (.alias .here))))))

/-- Exact local memory-return callback obligation. -/
abbrev MemoryReturnFloor (n : Nat) (rc : ElabRec C) (f : String) (args : List RawExpr) : Prop :=
  ∀ (sc : ElabScope) g (d : FunDecl) r R i,
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .ref R) →
      d.retStorage = false → Above n (rc.elabMemCall f args R fun Γ v hm =>
        pure (.of ((v, .mem R) :: Γ) (.declMem R (.fresh "mv" i)
          (some (.alias (.var .here hm))) rfl hm)))

local macro "user_floor_step" : tactic => `(tactic| (first
  | with_reducible exact above_pure _ _
  | with_reducible exact above_throw _ _
  | with_reducible exact nctx_above _
  | with_reducible exact ctx_above _
  | with_reducible exact declare_above _ _ _ _
  | with_reducible exact declareShape_above _ _ _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible apply fresh_bind_above
  | with_reducible apply above_read
  | with_reducible apply above_bind
  | (with_reducible intro _; try dsimp only)
  | split
  | dsimp only))

/-- The three result callbacks are induction obligations only at their actual
return kind. Storage and memory binders are the production binders. -/
theorem userCallResult_above (n : Nat) (rc : ElabRec C) (f : String)
    (P : SProg C) (args : List RawExpr)
    (scalar : ScalarReturnFloor C n rc f args)
    (storage : StorageReturnFloor C n rc f args)
    (memory : MemoryReturnFloor C n rc f args) :
    Above n (userCallResult C rc f P args) := by
  unfold userCallResult
  repeat (any_goals (first
    | (with_reducible apply scalar <;> assumption)
    | (with_reducible apply storage <;> assumption)
    | (with_reducible apply memory <;> first | assumption | simp_all only [Bool.not_eq_true])
    | user_floor_step))

open Lean Meta Elab Term in
private partial def userCallSuffixes (e : Expr) : MetaM (Array Expr) := do
  if e.isAppOfArity ``ite 5 then
    let guard := e.getAppArgs[1]!.find? fun q => q.isAppOfArity ``BEq.beq 4 &&
      q.getAppArgs[3]!.isConstOf ``callValueName
    if let some guard := guard then
      let f := guard.getAppArgs[2]!
      unless f.isFVar do throwError "user-call callee is not a binder"
      let some action := e.find? (fun q => q.isAppOfArity ``ElabRec.hoistCallArgs 4 &&
          q.getAppArgs[2]! == f) | throwError "user-call fallback missing"
      let args := action.getAppArgs[3]!
      unless args.isFVar do throwError "user-call arguments are not a binder"
      return #[← mkLambdaFVars #[f, args] e]
  match e with
  | .letE _ _ value body _ => userCallSuffixes (body.instantiate1 value)
  | .lam .. => lambdaTelescope e fun _ body => userCallSuffixes body
  | .app .. =>
    let mut found ← userCallSuffixes e.getAppFn
    for arg in e.getAppArgs do found := found ++ (← userCallSuffixes arg)
    return found
  | .mdata _ body => userCallSuffixes body
  | _ => return #[]

open Lean Meta Elab Term in
elab "production_user_call% " contract:term ", " callbacks:term ", "
    callee:term ", " arguments:term : term => do
  let applied ← instantiateMVars (← elabTerm (← `(hoistWith $contract $callbacks)) none)
  let some body := (← getConstInfo ``hoistWith).value? | throwError "hoistWith has no body"
  let found := (← userCallSuffixes (← instantiateLambda body applied.getAppArgs)).toList.eraseDups.toArray
  unless found.size == 1 do throwError "expected one user-call suffix, found {found.size}"
  let f ← elabTerm callee (some (mkConst ``String))
  let tail := found[0]!.beta #[f]
  let args ← elabTerm arguments (some (← inferType tail).bindingDomain!)
  let result := tail.beta #[args]
  discard <| Lean.Meta.check result
  return result

/-- The actual value/named/declared-call suffix, with no second evaluator. -/
def userCallSuffix (rc : ElabRec C) (f : String) (args : List RawExpr) :
    ElabM (SProg C × RawExpr) := production_user_call% C, rc, f, args

private def SameReader {α : Type} (sc : ElabScope) (x y : ElabM α) : Prop := x sc = y sc

/-- Exact routing preserves every success result, refusal and state component. -/
theorem hoistWith_userCallSuffix (rc : ElabRec C) (sc : ElabScope) (f : String)
    (args : List RawExpr) (generic : Conversion.dedicated f args = false)
    (bytes : (RawExpr.call f args).bytesLit? = none)
    (earlier : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (selected : Conversion.select C sc f args = none)
    (noStruct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = false) :
    hoistWith C rc (.call f args) sc = userCallSuffix C rc f args sc := by
  have entry := conversion_fallthrough_entry sc f args generic bytes earlier selected noStruct
  have hb := entry.builtins
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  have hc := congrArg Option.isSome entry.cast
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) = pure (.call f args) := rfl
  change SameReader sc (hoistWith C rc (.call f args)) (userCallSuffix C rc f args)
  generalize htarget : userCallSuffix C rc f args = target
  unfold hoistWith
  rw [hfold, pure_bind]
  dsimp +zetaDelta only
  split
  all_goals try (rename_i heq; cases heq; first | done | (simp [Conversion.dedicated] at generic; done))
  all_goals try (exfalso; rename_i h _ _ _; exact h f args rfl)
  rename_i heq
  cases heq
  rw [bytes]
  dsimp only
  rw [← userCallSuffix.eq_def]
  rw [pure_bind]
  change ((read : ElabM ElabScope) >>= _) sc = target sc
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc = F sc sc := rfl
  simp -zeta only [read_at, h1, h2, h3, h4, h5, h6, h7, entry.enums, hc,
    entry.struct, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind]
  exact congrFun htarget sc

/-- Declared-name routing retains argument hoisting and its complete state. -/
theorem userCallSuffix_declared (rc : ElabRec C) (sc : ElabScope) (f : String)
    (args : List RawExpr) (value : (f == callValueName) = false)
    (declared : sc.funs.all (·.1 != f) = false) :
    userCallSuffix C rc f args sc =
      (rc.hoistCallArgs f args >>= fun (P, args) => userCallResult C rc f P args) sc := by
  change SameReader sc (userCallSuffix C rc f args)
    (rc.hoistCallArgs f args >>= fun (P, args) => userCallResult C rc f P args)
  generalize htarget : (rc.hoistCallArgs f args >>= fun (P, args) =>
    userCallResult C rc f P args) = target
  unfold userCallSuffix
  rw [if_neg (by simp only [value, Bool.false_eq_true, not_false_eq_true])]
  rw [pure_bind]
  change ((read : ElabM ElabScope) >>= _) sc = target sc
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc = F sc sc := rfl
  rw [read_at]
  dsimp only

  rw [if_neg (by simp only [declared, Bool.false_eq_true, not_false_eq_true])]
  exact congrFun htarget sc

/-- The declared call's argument and return callbacks are separate induction
obligations; no conclusion about an arm is assumed. -/
theorem userCallSuffix_declared_above (n : Nat) (rc : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr) (value : (f == callValueName) = false)
    (declared : sc.funs.all (·.1 != f) = false)
    (arguments : Above n (rc.hoistCallArgs f args))
    (scalar : ∀ args, ScalarReturnFloor C n rc f args)
    (storage : ∀ args, StorageReturnFloor C n rc f args)
    (memory : ∀ args, MemoryReturnFloor C n rc f args)
    (st st' : ECtx × Nat) (m m' : CallMemo) (out : SProg C × RawExpr)
    (floor : n ≤ st.2)
    (ran : run (userCallSuffix C rc f args) sc st m = .ok ((out, st'), m')) :
    n ≤ st'.2 := by
  change userCallSuffix C rc f args sc st m = _ at ran
  rw [userCallSuffix_declared C rc sc f args value declared] at ran
  exact above_bind arguments (fun (P, args) =>
    userCallResult_above C n rc f P args (scalar args) (storage args) (memory args))
    sc st m out st' m' floor ran

/-- Named function values dispatch by their actual return type; the declared
fallback keeps its separate argument and return callback obligations. -/
theorem userCallSuffix_named_above (n : Nat) (rc : ElabRec C)
    (f : String) (args : List RawExpr) (value : (f == callValueName) = false)
    (fnMemory : ∀ Γ ty ps r ext,
      fnTyOf? C Γ f = some ty → fnParts? ty = some (ps, [r], ext) →
      fnMemRet C r = true → Above n (rc.fnMemoryDispatch (.name f) ty args))
    (fnScalar : ∀ Γ ty ps r ext p w i,
      fnTyOf? C Γ f = some ty → fnParts? ty = some (ps, [r], ext) →
      fnMemRet C r = false → fnCompTy? C r = some (p, w) →
      Above n (rc.elabCall f args (some (.fresh "se" i, p)) w true))
    (arguments : Above n (rc.hoistCallArgs f args))
    (scalar : ∀ args, ScalarReturnFloor C n rc f args)
    (storage : ∀ args, StorageReturnFloor C n rc f args)
    (memory : ∀ args, MemoryReturnFloor C n rc f args)
 : Above n (userCallSuffix C rc f args) := by
  unfold userCallSuffix
  rw [if_neg (by simp only [value, Bool.false_eq_true, not_false_eq_true])]
  rw [pure_bind]
  repeat (any_goals (first
    | with_reducible exact arguments
    | (with_reducible apply fnMemory <;> assumption)
    | (with_reducible apply fnScalar <;> first | assumption | simp_all only [Bool.not_eq_true])
    | (with_reducible apply scalar <;> assumption)
    | (with_reducible apply storage <;> assumption)
    | (with_reducible apply memory <;> first | assumption | simp_all only [Bool.not_eq_true])
    | user_floor_step))


end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
