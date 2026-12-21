import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution
import Solidity.Source.ExpressionTyping

/-! Exact push, pop, delete and tuple statement executions (w3l-straight-push-tuple-execution).

Decoder- and relation-free result equations; operands enter only as named
results. Intrinsic side, as `Syntax/Elab/Arms.lean` lowers: `TRun.push`,
`pushOpAssign`, `pushIncDec`, `assignLocalPush` (after `declLocal p none` for
`T y = b.push()`), `declStorage`/`rebind` of `ARhs.push`, `pop`, storage
`delete` (memory `deleteMem` not covered). A tuple (`elabTupleWith`) is a
statement sequence (`seq_*`); its captures, declarations, local writes and
temporary drop are `StraightExecution`'s `declCaptured_run`, `assignLocal_run`
and `captured_run`. Reference-target captures, call/ternary right-hand sides
and `reverseWrites` are not covered. Push exhaustion: `IntrinsicExhaustionSites`;
no divergence: `TRun.push_nd`.

Source side: `delete_run`, `declTuple_run`. Source has no tuple assignment
(`source_tuple_lval_paren`, `source_tuple_lval_none`) and no array `push`/`pop`
(only `extCall` types a member call so named: read, not proved), so those
constructors have no Source execution to simulate. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightPushTuple

open Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

variable {C : Contract} {Γ : Ctx}

/-! ## Intrinsic: `b.push()` and `b.push(a)` -/

/-- The appended value: none for `b.push()`, the stripped source for `b.push(a)`. -/
def pushArg {E : Ty} (v : Option (Src C Γ E)) (σ : State C Γ) : TRes (Option (SVal E)) :=
  match v with
  | none => pure none
  | some r => do pure (some (← r.valueT σ).strip)

/-- Receiver first, then the value, then capacity, then the append. -/
theorem push_eq {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) (σ : State C Γ) :
    TRun.push b v σ = (do
      let ref ← b.resolveT σ
      let x ← pushArg v σ
      if σ.storage.full ref then .error .exhausted else
      let st ← TRes.ofOpt (σ.storage.push ref fun slot => some (x.getD slot))
      pure ⟨σ.withStorage st, List.prefix_refl _⟩) := by
  cases v <;> simp only [TRun.push, pushArg, bind_assoc, pure_bind]

theorem push_receiver_error {E : Ty} {b : SPath C Γ (.array E)} {σ : State C Γ} {e : THalt}
    (hb : b.resolveT σ = .error e) (v : Option (Src C Γ E)) : TRun.push b v σ = .error e := by
  rw [push_eq, hb]; rfl

theorem push_value_error {E : Ty} {b : SPath C Γ (.array E)} {r : Src C Γ E} {σ : State C Γ}
    {ref : SRef C (.ref (.array E))} {e : THalt}
    (hb : b.resolveT σ = .ok ref) (hr : r.valueT σ = .error e) :
    TRun.push b (some r) σ = .error e := by
  rw [push_eq, hb, ok_bind, pushArg, hr]; rfl

theorem push_full {E : Ty} {b : SPath C Γ (.array E)} {v : Option (Src C Γ E)} {σ : State C Γ}
    {ref : SRef C (.ref (.array E))} {x : Option (SVal E)}
    (hb : b.resolveT σ = .ok ref) (hx : pushArg v σ = .ok x) (hf : σ.storage.full ref = true) :
    TRun.push b v σ = .error .exhausted := by
  rw [push_eq, hb, ok_bind, hx, ok_bind, hf]; rfl

theorem push_ok {E : Ty} {b : SPath C Γ (.array E)} {v : Option (Src C Γ E)} {σ : State C Γ}
    {ref : SRef C (.ref (.array E))} {x : Option (SVal E)} {st : Storage C}
    (hb : b.resolveT σ = .ok ref) (hx : pushArg v σ = .ok x) (hf : σ.storage.full ref = false)
    (hs : σ.storage.push ref (fun slot => some (x.getD slot)) = some st) :
    TRun.push b v σ = .ok ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  rw [push_eq, hb, ok_bind, hx, ok_bind, hf]; simp only [Bool.false_eq_true, if_false, hs]; rfl

theorem push_store_none {E : Ty} {b : SPath C Γ (.array E)} {v : Option (Src C Γ E)}
    {σ : State C Γ} {ref : SRef C (.ref (.array E))} {x : Option (SVal E)}
    (hb : b.resolveT σ = .ok ref) (hx : pushArg v σ = .ok x) (hf : σ.storage.full ref = false)
    (hs : σ.storage.push ref (fun slot => some (x.getD slot)) = none) :
    TRun.push b v σ = .error .revert := by
  rw [push_eq, hb, ok_bind, hx, ok_bind, hf]; simp only [Bool.false_eq_true, if_false, hs]; rfl

/-! ## Intrinsic: `b.push() op= r` and `++b.push()` -/

/-- The right-hand side is read before the receiver: its failure wins. -/
theorem pushOpAssign_rhs_error {p : PrimTy} (op : BinOp) (b : SPath C Γ (.array (.prim p)))
    {rhs : Val C Γ p} {σ : State C Γ} {e : THalt} (hr : rhs.evalT σ = .error e) :
    TRun.pushOpAssign op b rhs σ = .error e := by
  simp only [TRun.pushOpAssign, hr, error_bind]

theorem pushOpAssign_receiver_error {p : PrimTy} (op : BinOp) {b : SPath C Γ (.array (.prim p))}
    {rhs : Val C Γ p} {σ : State C Γ} {value : p.Denote} {e : THalt}
    (hr : rhs.evalT σ = .ok value) (hb : b.resolveT σ = .error e) :
    TRun.pushOpAssign op b rhs σ = .error e := by
  simp only [TRun.pushOpAssign, hr, hb, ok_bind, error_bind]

theorem pushOpAssign_full {p : PrimTy} (op : BinOp) {b : SPath C Γ (.array (.prim p))}
    {rhs : Val C Γ p} {σ : State C Γ} {value : p.Denote} {ref : SRef C (.ref (.array (.prim p)))}
    (hr : rhs.evalT σ = .ok value) (hb : b.resolveT σ = .ok ref) (hf : σ.storage.full ref = true) :
    TRun.pushOpAssign op b rhs σ = .error .exhausted := by
  simp only [TRun.pushOpAssign, hr, hb, ok_bind, hf, if_true]

/-- After the append, the checked compound store on the fresh slot: its overflow
(`opStoreT`'s checked arithmetic) is the statement's failure. -/
theorem pushOpAssign_place {p : PrimTy} (op : BinOp) {b : SPath C Γ (.array (.prim p))}
    {rhs : Val C Γ p} {σ : State C Γ} {value : p.Denote} {ref : SRef C (.ref (.array (.prim p)))}
    {st : Storage C} {index : PrimTy.uint.Denote}
    (hr : rhs.evalT σ = .ok value) (hb : b.resolveT σ = .ok ref) (hf : σ.storage.full ref = false)
    (hp : σ.storage.pushPlace ref = some (st, index)) :
    TRun.pushOpAssign op b rhs σ = opStoreT (σ.withStorage st) op (ref.index (.arr .dyn) index) value := by
  simp only [TRun.pushOpAssign, hr, hb, ok_bind, hf, Bool.false_eq_true, if_false, hp, TRes.ofOpt]

theorem pushOpAssign_place_none {p : PrimTy} (op : BinOp) {b : SPath C Γ (.array (.prim p))}
    {rhs : Val C Γ p} {σ : State C Γ} {value : p.Denote} {ref : SRef C (.ref (.array (.prim p)))}
    (hr : rhs.evalT σ = .ok value) (hb : b.resolveT σ = .ok ref) (hf : σ.storage.full ref = false)
    (hp : σ.storage.pushPlace ref = none) :
    TRun.pushOpAssign op b rhs σ = .error .revert := by
  simp only [TRun.pushOpAssign, hr, hb, ok_bind, hf, Bool.false_eq_true, if_false, hp, TRes.ofOpt]
  rfl

theorem pushIncDec_receiver_error {p : PrimTy} (op : IncDec) {b : SPath C Γ (.array (.prim p))}
    {σ : State C Γ} {e : THalt} (hb : b.resolveT σ = .error e) :
    TRun.pushIncDec op b σ = .error e := by
  simp only [TRun.pushIncDec, hb, error_bind]

theorem pushIncDec_full {p : PrimTy} (op : IncDec) {b : SPath C Γ (.array (.prim p))}
    {σ : State C Γ} {ref : SRef C (.ref (.array (.prim p)))}
    (hb : b.resolveT σ = .ok ref) (hf : σ.storage.full ref = true) :
    TRun.pushIncDec op b σ = .error .exhausted := by
  simp only [TRun.pushIncDec, hb, ok_bind, hf, if_true]

/-- The fresh slot bumped; the prefix or postfix value discarded. -/
theorem pushIncDec_place {p : PrimTy} (op : IncDec) {b : SPath C Γ (.array (.prim p))}
    {σ : State C Γ} {ref : SRef C (.ref (.array (.prim p)))} {st : Storage C}
    {index : PrimTy.uint.Denote}
    (hb : b.resolveT σ = .ok ref) (hf : σ.storage.full ref = false)
    (hp : σ.storage.pushPlace ref = some (st, index)) :
    TRun.pushIncDec op b σ =
      (bumpStoreT (σ.withStorage st) op (ref.index (.arr .dyn) index)).map (·.1) := by
  simp only [TRun.pushIncDec, hb, ok_bind, hf, Bool.false_eq_true, if_false, hp, TRes.ofOpt]
  cases bumpStoreT (σ.withStorage st) op (ref.index (.arr .dyn) index) <;> rfl

/-! ## Intrinsic: pushes bound to a declaration or a target -/

/-- `T y = b.push()` / `y = b.push()` at a value local: the plain push, then the
element type's default in `y` (the cleared slot's value). -/
theorem assignLocalPush_eq {p : PrimTy} (i : Idx Γ (.val p)) (b : SPath C Γ (.array (.prim p)))
    (σ : State C Γ) :
    TRun.assignLocalPush i b σ =
      (TRun.push b none σ).map fun o => ⟨o.st.setLocal i (PrimTy.dflt p), o.ext⟩ := by
  simp only [TRun.assignLocalPush]
  cases TRun.push b none σ <;> rfl

/-- `ARhs.push`, the storage-pointer push: receiver, capacity, the appended place. -/
theorem arhsPush_receiver_error {R : RefTy} {b : SPath C Γ (.array (.ref R))}
    (hd : (Ty.ref R).defaultOkS = true) {σ : State C Γ} {e : THalt} (hb : b.resolveT σ = .error e) :
    (ARhs.push b hd).evalT σ = .error e := by
  simp only [ARhs.evalT, hb, error_bind]

theorem arhsPush_full {R : RefTy} {b : SPath C Γ (.array (.ref R))}
    (hd : (Ty.ref R).defaultOkS = true) {σ : State C Γ} {ref : SRef C (.ref (.array (.ref R)))}
    (hb : b.resolveT σ = .ok ref) (hf : σ.storage.full ref = true) :
    (ARhs.push b hd).evalT σ = .error .exhausted := by
  simp only [ARhs.evalT, hb, ok_bind, hf, if_true]

theorem arhsPush_place {R : RefTy} {b : SPath C Γ (.array (.ref R))}
    (hd : (Ty.ref R).defaultOkS = true) {σ : State C Γ} {ref : SRef C (.ref (.array (.ref R)))}
    {st : Storage C} {index : PrimTy.uint.Denote}
    (hb : b.resolveT σ = .ok ref) (hf : σ.storage.full ref = false)
    (hp : σ.storage.pushPlace ref = some (st, index)) :
    (ARhs.push b hd).evalT σ = .ok (st, ref.index (.arr .dyn) index) := by
  simp only [ARhs.evalT, hb, ok_bind, hf, Bool.false_eq_true, if_false, hp, TRes.ofOpt]
  rfl

/-- `T storage x = b.push()`: the alias pushed, bound to the appended place. -/
theorem declStorage_some_eq (R : RefTy) (r : ARhs C Γ R) (σ : State C Γ) :
    TRun.declStorage R (some r) σ =
      (r.evalT σ).map fun p => ⟨(σ.withStorage p.1).push (t := .alias R) (some p.2),
        List.prefix_refl _⟩ := by
  simp only [TRun.declStorage]
  cases r.evalT σ <;> rfl

/-- `x = b.push()` at a storage alias: the alias rebound to the appended place. -/
theorem rebind_eq {R : RefTy} (i : Idx Γ (.alias R)) (r : ARhs C Γ R) (σ : State C Γ) :
    TRun.rebind i r σ =
      (r.evalT σ).map fun p => ⟨(σ.withStorage p.1).setLocal i (some p.2), List.prefix_refl _⟩ := by
  simp only [TRun.rebind]
  cases r.evalT σ <;> rfl

/-! ## Intrinsic: `b.pop()` and `delete` -/

theorem pop_eq {E : Ty} (b : SPath C Γ (.array E)) (σ : State C Γ) :
    TRun.pop b σ = (do
      let ref ← b.resolveT σ
      let st ← TRes.ofOpt (σ.storage.pop E.isMapping ref)
      pure ⟨σ.withStorage st, List.prefix_refl _⟩) := rfl

/-- `b.pop()` on an empty array reverts with no data (solc: `Panic(0x31)`;
`docs/semantic-gaps.md`, "Revert data"). -/
theorem pop_empty {E : Ty} {b : SPath C Γ (.array E)} {σ : State C Γ}
    {ref : SRef C (.ref (.array E))} (hb : b.resolveT σ = .ok ref)
    (he : σ.storage.pop E.isMapping ref = none) : TRun.pop b σ = .error .revert := by
  rw [pop_eq, hb, ok_bind, he]; rfl

theorem pop_ok {E : Ty} {b : SPath C Γ (.array E)} {σ : State C Γ}
    {ref : SRef C (.ref (.array E))} {st : Storage C} (hb : b.resolveT σ = .ok ref)
    (hs : σ.storage.pop E.isMapping ref = some st) :
    TRun.pop b σ = .ok ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  rw [pop_eq, hb, ok_bind, hs]; rfl

theorem delete_eq {T : Ty} (l : Loc C Γ T) (σ : State C Γ) :
    TRun.delete l σ = (do
      let ref ← l.resolveT σ
      let st ← TRes.ofOpt (σ.storage.delete ref)
      pure ⟨σ.withStorage st, List.prefix_refl _⟩) := rfl

/-- `delete l` on storage: the value at `l` reset in place to its default. -/
theorem delete_ok {T : Ty} {l : Loc C Γ T} {σ : State C Γ} {ref : SRef C T} {v : SVal T}
    {st : Storage C} (hl : l.resolveT σ = .ok ref) (hv : σ.storage.find ref = some v)
    (hs : σ.storage.save ref v.defaultOf = some st) :
    TRun.delete l σ = .ok ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  rw [delete_eq, hl, ok_bind]
  simp only [Storage.delete, hv, Option.bind_eq_bind, Option.bind_some, hs, TRes.ofOpt]
  rfl

theorem delete_location_error {T : Ty} {l : Loc C Γ T} {σ : State C Γ} {e : THalt}
    (hl : l.resolveT σ = .error e) : TRun.delete l σ = .error e := by
  rw [delete_eq, hl]; rfl

/-! ## Intrinsic: tuple sequences -/

/-- A sequence stops at its first statement's failure. -/
theorem seq_error {Γ₁ Γ₂ : Ctx} {s : TStep C Γ Γ₁} (P : TStep C Γ₁ Γ₂) {σ : State C Γ}
    {e : THalt} (h : s σ = .error e) : TRun.seq s P σ = .error e := by
  simp only [TRun.seq, h]

/-- A sequence goes on from its first statement's state. -/
theorem seq_ok {Γ₁ Γ₂ : Ctx} {s : TStep C Γ Γ₁} (P : TStep C Γ₁ Γ₂) {σ : State C Γ}
    {o : Out C σ.H Γ₁} (h : s σ = .ok o) :
    TRun.seq s P σ = (P o.st).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩ := by
  simp only [TRun.seq, h]

/-! ## Source: `delete` and tuple declarations

Over the recursive interpreter's steps (`ExpressionStep.run`, `StatementStep.old`),
as `StraightExecution`: each operand's result is a named hypothesis on its open
callback, so `w3l-sim-straight` composes them with its own child simulations. A
statement `delete l;` is `.expr (.delete l)`: `StraightExecution.expr_run` with
`delete_run` as the expression's result. -/

section Source
open Solidity.Source Solidity.Source.AssumptionV2
open StraightExecution (sub_bind_run withLibraryCalldata_run)
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ : RCtx}

/-- The reset after `delete l`'s location, as `ExpressionStep.run` runs it. -/
def deleteFrom (F : Fr) (n : Nat) {τ : STy} (s1 : AssumptionV2.State E Γ)
    (rl : Except (AssumptionV2.Halt E) (Source.Loc E.layout Γ τ)) :
    Result E Γ (RVal E.layout (.tuple [])) :=
  match rl with
  | .error w => (.error w, s1)
  | .ok loc => match (deleteLoc F n loc : EM E Γ Unit).run s1 with
    | (.ok _, s2) => (.ok RVal.unit, s2)
    | (.error w, s2) => (.error (.source w), s2)

/-- `delete l`: the location (named result `hloc`), then `deleteLoc`, the unit value. -/
theorem delete_run (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (calls : ExpressionCalls E)
    (path : List Nat) {τ : STy} (lv : RLVal E Γ τ) (s0 : AssumptionV2.State E Γ) {rl s1}
    (hloc : (calls.location (path ++ [0]) lv).run s0 = (rl, s1)) :
    (ExpressionStep.run G F n known calls path (.delete lv)).run s0 = deleteFrom F n s1 rl := by
  simp only [ExpressionStep.run]; rw [withLibraryCalldata_run]
  split
  · rename_i h; exact absurd h.2 (by decide)
  · rw [AM.run_bind, hloc]
    cases rl with
    | error w => rfl
    | ok loc =>
      simp only [deleteFrom]; rw [AM.run_bind]
      simp only [AM.lift, ExceptT.run, ExceptT.mk, AM.inject]
      rcases (deleteLoc F n loc : EM E Γ Unit) s1 with ⟨_ | _, _⟩ <;> rfl

/-- A storage reference resets its subtree, a storage word clears its cell, any
other place is written with the type's zero. -/
theorem deleteLoc_stor (F : Fr) (n : Nat) {τ : STy} (p : Source.SPath) :
    deleteLoc (E := E) (Γ := Γ) F n (τ := τ) (.stor p) =
      if τ.byRef then deleteStor F n τ p else setCell F p none := rfl

theorem deleteLoc_local (F : Fr) (n : Nat) {τ : STy} (i : Source.Idx Γ τ) :
    deleteLoc (E := E) F n (.local i) = (do writeLoc F n (.local i) (← zeroVal n τ)) := rfl

/-- The rest of `(T a, , U c) = e;` from the tuple's result `r`, locals `l1`, globals `st1`:
the components split, then each kept one converted and bound (`pushVals`). -/
def tupleFrom (F : Fr) (n : Nat) {σs : List STy} (slots : List (Option STy))
    (outer : Locals E.layout []) (r : Except (AssumptionV2.Halt E) (RVal E.layout (.tuple σs)))
    (l1 : Locals E.layout Γ) (st1 : St E) :
    Except (AssumptionV2.Halt E) (Source.Out E.layout Γ (pushTys slots Γ)) × AssumptionV2.State E [] :=
  match r with
  | .error w => (.error w, (outer, st1))
  | .ok rv => match (AM.lift (EM.lift rv.untuple) : AM E Γ _).run (l1, st1) with
    | (.error w, (_, st2)) => (.error w, (outer, st2))
    | (.ok vs, (l2, st2)) => match (AM.lift (pushVals F n slots vs l2) : AM E Γ _).run (l2, st2) with
      | (.ok l3, (_, st3)) => (.ok (.normal l3), (outer, st3))
      | (.error w, (_, st3)) => (.error w, (outer, st3))

/-- A tuple declaration: the tuple's named result (`hexpr`), then the binding. -/
theorem declTuple_run (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (ops : StatementCalls E) (path : List Nat) (calls : List Decl) {σs : List STy}
    (slots : List (Option STy)) (e : RExpr E Γ (.tuple σs))
    (h : slotsFit E.isBase E.mapFree slots σs = true) (l : Locals E.layout Γ)
    (outer : Locals E.layout []) (st : St E) {r l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (r, (l1, st1))) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls
        (.declTuple slots e h) l).run (outer, st) = tupleFrom F n slots outer r l1 st1 := by
  simp only [StatementStep.old]
  rw [sub_bind_run, AM.run_bind, hexpr]
  cases r with
  | error w => rfl
  | ok rv =>
    simp only [tupleFrom]
    rcases hu : (AM.lift (EM.lift rv.untuple) : AM E Γ _).run (l1, st1) with ⟨_ | vs, l2, st2⟩
    · rfl
    · dsimp only; rw [sub_bind_run]
      rcases (AM.lift (pushVals F n slots vs l2) : AM E Γ _).run (l2, st2) with ⟨_ | _, _, _⟩ <;> rfl

theorem pushVals_omitted {Γ' : RCtx} (F : Fr) (n : Nat) (ss : List (Option STy)) {σ : STy}
    {σs : List STy} (x : RVal E.layout σ) (vs : RVals E.layout σs) {Γ : RCtx}
    (l : Locals E.layout Γ) :
    pushVals (Γ' := Γ') F n (none :: ss) (.cons x vs) l = pushVals F n ss vs l := rfl

theorem pushVals_kept {Γ' : RCtx} (F : Fr) (n : Nat) (τ : STy) (ss : List (Option STy)) {σ : STy}
    {σs : List STy} (x : RVal E.layout σ) (vs : RVals E.layout σs) {Γ : RCtx}
    (l : Locals E.layout Γ) :
    pushVals (Γ' := Γ') F n (some τ :: ss) (.cons x vs) l = (do
      let v ← getV (← convRV F n τ x)
      pushVals F n ss vs (.cons v l)) := rfl

/-- Source has no tuple assignment: a tuple with a second slot is no assignable place. -/
theorem source_tuple_lval_paren {Γ : Source.Ctx} {e : Syn .expr} {x : Syn (.opt .expr)}
    {xs : Syn (.list (.opt .expr))} {τ : STy} (h : LVal Γ (.tuple (.some e) (.cons x xs)) τ) :
    False := nomatch h

/-- A tuple whose first slot is omitted is no assignable place either. -/
theorem source_tuple_lval_none {Γ : Source.Ctx} {xs : Syn (.list (.opt .expr))} {τ : STy}
    (h : LVal Γ (.tuple .none xs) τ) : False := nomatch h

end Source

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightPushTuple
