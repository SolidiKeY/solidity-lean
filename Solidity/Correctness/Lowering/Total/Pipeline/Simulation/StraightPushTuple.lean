import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
import Solidity.Source.Eval
import Solidity.Source.ExpressionTyping

/-! Exact push, pop, delete and tuple statement executions (w3l-straight-push-tuple-execution).

Decoder- and relation-independent result equations for the push, delete and
tuple constructors of `RawStmt` that `w3l-straight-execution` does not name.
Operand expressions enter only as named evaluation hypotheses; no decoder,
relation or agreement between the two sides is assumed.

Intrinsic side (`Semantics/Run.lean`, as `Syntax/Elab/Arms.lean` lowers them):
`b.push(a)` is `TRun.push`, `b.push() op= r` is `TRun.pushOpAssign`,
`++b.push()` is `TRun.pushIncDec`, `T storage x = b.push()` and `x = b.push()`
(alias target) are `TRun.declStorage`/`TRun.rebind` of `ARhs.push`,
`T y = b.push()` and `y = b.push()` (value target) are `TRun.assignLocalPush`,
`b.pop()` is `TRun.pop`, and `delete l` is `TRun.delete` (storage) or an
`assignLocal` of the default (a value local).  A tuple lowers (`elabTupleWith`)
to a sequence: a capture per present component, `eval` of an impure omitted
one, then one assignment per target; the captures are dropped where the
enclosing block ends (`TRun.block`).  The exhaustion characterisations are
`IntrinsicExhaustionSites`'; here the remaining results are equations.

Source side (`Source/Eval.lean`): the Source language has `delete` and tuple
declarations, but neither an array `push`/`pop` nor a tuple assignment
(`source_no_push_builtin`, `source_tuple_lval_paren`).  For those constructors
there is no Source execution to compare with: this is the named gap
`SourceGap` reported to `w3l-sim-straight`, not a disagreement. -/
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

/-- A push never diverges: its exhaustion is the capacity refusal, never a divergence. -/
theorem push_noDiv {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) (σ : State C Γ) :
    TRun.push b v σ ≠ .error .diverge := by
  rw [push_eq]
  refine TRes.NoDiv.bind (SPath.resolveT_ends σ b).1 fun ref => ?_
  refine TRes.NoDiv.bind ?_ fun x => ?_
  · cases v with
    | none => intro h; cases h
    | some r => exact TRes.NoDiv.bind (Src.valueT_ends σ r).1 fun _ h => by cases h
  · split
    · intro h; cases h
    · exact TRes.NoDiv.bind (TRes.Ends.ofOpt _).1 fun _ h => by cases h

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

/-- `b.pop()` on an empty array reverts (no data): see `pop_empty_counterexample`. -/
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

/-- A capture `T se = e`: the component evaluated, then pushed as a local. -/
theorem declLocal_some {p : PrimTy} (e : Val C Γ p) (σ : State C Γ) :
    TRun.declLocal p (some e) σ =
      (e.evalT σ).map fun v => ⟨σ.push (t := .val p) v, List.prefix_refl _⟩ := by
  simp only [TRun.declLocal]
  cases e.evalT σ <;> rfl

/-- A declared component without initialiser (`tupleDecl`'s `T x;`): the default. -/
theorem declLocal_none (p : PrimTy) (σ : State C Γ) :
    TRun.declLocal p (none : Option (Val C Γ p)) σ =
      .ok ⟨σ.push (t := .val p) (PrimTy.dflt p), List.prefix_refl _⟩ := rfl

/-- An assignment from a capture: the component written to its target. -/
theorem assignLocal_eq {p : PrimTy} (i : Idx Γ (.val p)) (r : Val C Γ p) (σ : State C Γ) :
    TRun.assignLocal i r σ = (r.evalT σ).map fun v => ⟨σ.setLocal i v, List.prefix_refl _⟩ := by
  simp only [TRun.assignLocal]
  cases r.evalT σ <;> rfl

/-- The enclosing block drops the capture temporaries, on success only. -/
theorem block_eq {Γ₁ : Ctx} (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ) :
    TRun.block h body σ = (body σ).map fun o => ⟨o.st.drop h, o.ext⟩ := rfl

/-! ## Source: `delete` and tuple declarations -/

section Source

open Solidity.Source

variable {E : Env}

/-- An expression statement: the expression evaluated in its locals, then dropped. -/
theorem execS_expr_eq (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E)) {R : List STy}
    {M : Bool} {k : SCtx} {Γ : RCtx} {τ : STy} (e : RExpr E Γ τ) (l : Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    execS G F (n + 1) nps ph (RStmt.expr (R := R) (M := M) (k := k) e) l plan known = (do
      let (_, l') ← EM.sub l (evalE G F n e plan known)
      pure (.normal l')) := by
  simp only [execS]

/-- `delete l`: the location evaluated, then reset (`deleteLoc`); the unit value. -/
theorem evalE_delete_eq (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {τ : STy} (l : RLVal E Γ τ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalE G F (n + 1) (RExpr.delete l) plan known = withLibraryCalldata known (.tuple []) (do
      deleteLoc F n (← evalLoc G F n l plan known)
      return RVal.unit) := by
  simp only [evalE]

/-- A storage reference resets the subtree; a storage word clears its cell;
any other location is written with the type's zero. -/
theorem deleteLoc_stor {Γ : RCtx} (F : Fr) (n : Nat) {τ : STy} (p : Source.SPath) :
    deleteLoc (E := E) (Γ := Γ) F n (τ := τ) (.stor p) =
      if τ.byRef then deleteStor F n τ p else setCell F p none := rfl

/-- `(T a, , U c) = e`: the tuple evaluated, then each kept component converted
and bound in order, an omitted one dropped (`pushVals`). -/
theorem execS_declTuple_eq (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    {R : List STy} {M : Bool} {k : SCtx} {Γ : RCtx} {σs : List STy} (slots : List (Option STy))
    (e : RExpr E Γ (.tuple σs)) (h : slotsFit E.isBase E.mapFree slots σs = true)
    (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    execS G F (n + 1) nps ph (RStmt.declTuple (R := R) (M := M) (k := k) slots e h) l plan known =
      (do
        let (vs, l') ← EM.sub l (do EM.lift (← evalE G F n e plan known).untuple)
        let (l'', _) ← EM.sub l' (pushVals F n slots vs l')
        pure (.normal l'')) := by
  simp only [execS]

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

/-- A tuple whose evaluation fails binds nothing: the failure, the outer locals,
the evaluation's storage. -/
theorem sub_error {Γ Γ' : RCtx} {α : Type} {l' : Locals E.layout Γ'} {m : EM E Γ' α}
    {l : Locals E.layout Γ} {s s' : St E} {l'' : Locals E.layout Γ'} {why : Halt}
    (hm : m.run (l', s) = (.error why, (l'', s'))) :
    (EM.sub l' m).run (l, s) = (.error why, (l, s')) := by
  simp only [EM.sub, ExceptT.run, ExceptT.mk] at hm ⊢
  rw [hm]

theorem sub_ok {Γ Γ' : RCtx} {α : Type} {l' : Locals E.layout Γ'} {m : EM E Γ' α}
    {l : Locals E.layout Γ} {s s' : St E} {l'' : Locals E.layout Γ'} {a : α}
    (hm : m.run (l', s) = (.ok a, (l'', s'))) :
    (EM.sub l' m).run (l, s) = (.ok (a, l''), (l, s')) := by
  simp only [EM.sub, ExceptT.run, ExceptT.mk] at hm ⊢
  rw [hm]

/-- The Source language has no array `push`/`pop`: neither is a builtin, and no
`Typed` rule other than `extCall` (a contract receiver) concludes a member call
named `push` or `pop` (`Source/ExpressionTyping.lean`). -/
theorem source_no_push_builtin : Builtin.ofName "push" = none ∧ Builtin.ofName "pop" = none := by
  decide

/-- The Source language has no tuple assignment: a tuple target is a parenthesis. -/
theorem source_tuple_lval_paren {Γ : Source.Ctx} {e x : Syn .expr} {xs : Syn (.list (.opt .expr))}
    {τ : STy} (h : LVal Γ (.tuple (.some e) (.cons (.some x) xs)) τ) : False := nomatch h

end Source

/-- The constructors of this step without a Source execution (`source_no_push_builtin`,
`source_tuple_lval_paren`): their simulation has no source side to agree with. -/
inductive SourceGap where
  | pushOpAssign | pushIncDec | assignPush | declStoragePush | declPush | pop | tupleAssign
  deriving DecidableEq, Repr

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightPushTuple
