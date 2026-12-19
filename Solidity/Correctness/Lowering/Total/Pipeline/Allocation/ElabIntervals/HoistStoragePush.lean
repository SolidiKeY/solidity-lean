import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistCallValue
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Floors for the storage-push early return of call-through-value elaboration:
`push` on a receiver whose hoisted value synthesizes to a storage array of
references. The receiver hoist and the generated `declStoragePush` statement are
local callback obligations; discharging them for the tied recursion, and every
other `callValueName` path, belong to other lanes. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics
open scoped CallValueTactics

-- `call_value_route` names this fact; the upstream copy is private to its file.
private theorem callValue_not_cast : (castTy? callValueName).isSome = false := by
  have hu : callValueName.startsWith "uint" = false := by
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      callValueName.data "uint".data]
    rfl
  have hi : callValueName.startsWith "int" = false := by
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      callValueName.data "int".data]
    rfl
  have he : ("" : String).isEmpty = true :=
    Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Str.isEmpty_mk []
  have heNat : ("" : String).toNat? = none := by
    simp only [String.toNat?, String.isNat, he, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  have hn : narrowTy? callValueName = none := by
    unfold narrowTy?
    rw [hu, hi, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    dsimp only
    rw [heNat]
  unfold castTy?
  rw [hn]
  split
  · contradiction
  · split <;> simp_all only [callValueName, String.reduceEq, Option.isSome_none]

private theorem run_bind_ok {α β : Type} {x : ElabM α} (f : α → ElabM β) {sc : ElabScope}
    {st st1 : ECtx × Nat} {m m1 : CallMemo} {a : α}
    (h : run x sc st m = .ok ((a, st1), m1)) :
    run (x >>= f) sc st m = run (f a) sc st1 m1 := by
  show (x sc st m).bind (fun q => f q.1.1 sc q.1.2 q.2) = _
  rw [show x sc st m = .ok ((a, st1), m1) from h]
  rfl

private theorem run_bind_err {α β : Type} {x : ElabM α} (f : α → ElabM β) {sc : ElabScope}
    {st : ECtx × Nat} {m : CallMemo} {e : String}
    (h : run x sc st m = .error e) : run (x >>= f) sc st m = .error e := by
  show (x sc st m).bind (fun q => f q.1.1 sc q.1.2 q.2) = _
  rw [show x sc st m = .error e from h]
  rfl

private theorem ctx_bind_run [FreshNames] {α : Type} (k : ECtx → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    run (ctx >>= k) sc st m = run (k st.1) sc st m := rfl

private theorem fresh_bind_run {α : Type} (base : String) (k : Var → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    run (freshCapture base >>= k) sc st m = run (k (.fresh base st.2)) sc (st.1, st.2 + 1) m := rfl

private theorem declareShape_pure_run {α : Type} (x : Name) (ws : List (String × Nat)) (r : α)
    (sc : ElabScope) (G : ECtx) (k : Nat) (m : CallMemo) :
    run (declareShape x ws >>= fun _ => pure r) sc (G, k) m =
      match G.setShape x ws with
      | .ok Γ => .ok ((r, (Γ, k)), m)
      | .error e => .error e := by
  unfold declareShape ElabM.lift
  simp only [run, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, StateT.lift, get,
    getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, ReaderT.pure,
    StateT.pure, Except.pure, Except.bind, monadLift, MonadLift.monadLift, liftM]
  cases G.setShape x ws <;> rfl

/-- The production suffix after a successful probe, from the receiver's state:
capture `sp`, elaborate the generated statement, record the shape, return. -/
theorem hoistWith_callValue_storagePush_run [FreshNames] (C : Contract) (rc : ElabRec C)
    (b : RawExpr) (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    {P : SProg C} {b' : RawExpr} {st1 : ECtx × Nat} {m1 : CallMemo}
    (hrecv : run (rc.hoist b) sc st m = .ok (((P, b'), st1), m1))
    {R : RefTy} {p : _} (hsyn : synth C st1.1.toNCtx b' = .ok (.path (.ref (.array (.ref R))) p)) :
    run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m =
      run (do
        let Q ← rc.elabStmtsP [.declStoragePush
          (rawTyW (placeShape C st1.1 (.index b' (.num 0))) (.ref R) "")
          (toString (Var.fresh "sp" st1.2)) b']
        declareShape (toString (Var.fresh "sp" st1.2)) (placeShape C st1.1 (.index b' (.num 0)))
        pure (P ++ Q, RawExpr.name (toString (Var.fresh "sp" st1.2))))
        sc (st1.1, st1.2 + 1) m1 := by
  -- `call_value_route` discharges the cast arm with this fact.
  have _hcast : (castTy? callValueName).isSome = false := callValue_not_cast
  call_value_route [.field b "push"]
  simp -zeta only [value, beq_self_eq_true, ↓reduceIte, List.isEmpty_nil]
  extract_lets tail continuation
  clear_value continuation
  rw [run_bind_ok _ hrecv, ctx_bind_run]
  dsimp only
  rw [hsyn]
  dsimp only
  rw [fresh_bind_run]

/-- A refused receiver hoist refuses the whole push with the same error. -/
theorem hoistWith_callValue_storagePush_receiver_error [FreshNames] (C : Contract)
    (rc : ElabRec C) (b : RawExpr) (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    {e : String} (hrecv : run (rc.hoist b) sc st m = .error e) :
    run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m = .error e := by
  call_value_route [.field b "push"]
  simp -zeta only [value, beq_self_eq_true, ↓reduceIte, List.isEmpty_nil]
  extract_lets tail continuation
  clear_value continuation
  exact run_bind_err _ hrecv

/-- After a successful probe, a refused generated statement refuses the push. -/
theorem hoistWith_callValue_storagePush_generated_error [FreshNames] (C : Contract)
    (rc : ElabRec C) (b : RawExpr) (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    {P : SProg C} {b' : RawExpr} {st1 : ECtx × Nat} {m1 : CallMemo}
    (hrecv : run (rc.hoist b) sc st m = .ok (((P, b'), st1), m1))
    {R : RefTy} {p : _} (hsyn : synth C st1.1.toNCtx b' = .ok (.path (.ref (.array (.ref R))) p))
    {e : String} (hgen : run (rc.elabStmtsP [.declStoragePush
      (rawTyW (placeShape C st1.1 (.index b' (.num 0))) (.ref R) "")
      (toString (Var.fresh "sp" st1.2)) b']) sc (st1.1, st1.2 + 1) m1 = .error e) :
    run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m = .error e := by
  rw [hoistWith_callValue_storagePush_run C rc b noEnum sc st m hstruct hrecv hsyn]
  exact run_bind_err _ hgen

/-- The exact early return: prefix `P ++ Q`, result `sp`, the generated
statement's memo and counter, and its locals with the receiver's shape attached;
a refused shape attachment refuses the push. -/
theorem hoistWith_callValue_storagePush_result [FreshNames] (C : Contract)
    (rc : ElabRec C) (b : RawExpr) (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false)
    {P : SProg C} {b' : RawExpr} {st1 : ECtx × Nat} {m1 : CallMemo}
    (hrecv : run (rc.hoist b) sc st m = .ok (((P, b'), st1), m1))
    {R : RefTy} {p : _} (hsyn : synth C st1.1.toNCtx b' = .ok (.path (.ref (.array (.ref R))) p))
    {Q : SProg C} {st2 : ECtx × Nat} {m2 : CallMemo}
    (hgen : run (rc.elabStmtsP [.declStoragePush
      (rawTyW (placeShape C st1.1 (.index b' (.num 0))) (.ref R) "")
      (toString (Var.fresh "sp" st1.2)) b']) sc (st1.1, st1.2 + 1) m1 = .ok ((Q, st2), m2)) :
    run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m =
      match st2.1.setShape (toString (Var.fresh "sp" st1.2))
          (placeShape C st1.1 (.index b' (.num 0))) with
      | .ok Γ => .ok (((P ++ Q, .name (toString (Var.fresh "sp" st1.2))), (Γ, st2.2)), m2)
      | .error e => .error e := by
  rw [hoistWith_callValue_storagePush_run C rc b noEnum sc st m hstruct hrecv hsyn,
    run_bind_ok _ hgen]
  exact declareShape_pure_run _ _ _ sc st2.1 st2.2 m2

/-- **Storage-push early-return floor.** From the receiver's floor and the
generated statement's floor, the successful probe path keeps every floor.
Only the matching storage-reference array success is covered; misses are
`hoistWith_callValue_probeMiss_floor`. -/
theorem hoistWith_callValue_storagePush_floor [FreshNames] (C : Contract) (n : Nat)
    (rc : ElabRec C) (b : RawExpr)
    (receiver : Above n (rc.hoist b))
    (generated : ∀ T k b'', Above n
      (rc.elabStmtsP [.declStoragePush T (toString (Var.fresh "sp" k)) b'']))
    (noEnum : lookupBy callValueName C.enums = none)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (hstruct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false) (hn : n ≤ st.2)
    {P : SProg C} {b' : RawExpr} {st1 : ECtx × Nat} {m1 : CallMemo}
    (hrecv : run (rc.hoist b) sc st m = .ok (((P, b'), st1), m1))
    {R : RefTy} {p : _} (hsyn : synth C st1.1.toNCtx b' = .ok (.path (.ref (.array (.ref R))) p)) :
    ∀ out st' m', run (hoistWith C rc (.call callValueName [.field b "push"])) sc st m =
      .ok ((out, st'), m') → n ≤ st'.2 := by
  intro out st' m' hr
  rw [hoistWith_callValue_storagePush_run C rc b noEnum sc st m hstruct hrecv hsyn] at hr
  have hn1 : n ≤ st1.2 + 1 :=
    Nat.le_trans (receiver sc st m (P, b') st1 m1 hn hrecv) (Nat.le_succ _)
  refine above_bind (generated _ _ _) (fun Q => above_bind (declareShape_above n _ _)
    (fun _ => above_pure _ _)) sc (st1.1, st1.2 + 1) m1 out st' m' hn1 hr

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
