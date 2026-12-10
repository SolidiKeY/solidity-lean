import Solidity.Source.ModelWidthV2.Evaluation

/-! Controls for the unfrozen carrier/typing prototype. These do not prove
producer success, arithmetic evaluation, or accepted-input completeness. -/
namespace Solidity.Examples.Source.ModelWidthV2

open Solidity.Source.ModelWidthV2

/-- The caller carrier admits 255 even at metadata width seven. There is no
new requirement that an existing caller value fit its metadata width. -/
def wideCaller (E : Solidity.Source.Env) : Value E.layout uint7 :=
  .int 255 (by decide)

/-- Zero and greater-than-256 metadata are representable without premises. -/
example : (Solidity.Source.ModelWidthV2.Ty.integer ⟨false, 0⟩).erase = uint7.erase ∧
    (Solidity.Source.ModelWidthV2.Ty.integer ⟨false, 257⟩).erase = uint7.erase := ⟨rfl, rfl⟩

/-- Erasure sharing does not authorize relabelling the intrinsic local. -/
theorem cannot_relabel_seven_as_eight :
    ¬ Nonempty (Solidity.Source.ModelWidthV2.Idx [uint7] (.integer ⟨false, 8⟩)) := by
  rintro ⟨i⟩
  cases i with
  | there i => cases i

/-- The local stays at slot one, behind an unrelated Boolean caller. -/
def callerIndex : Solidity.Source.ModelWidthV2.Idx [.source .bool, uint7] uint7 := .there .here

example : callerIndex.erase =
    (Solidity.Source.Idx.there .here :
      Solidity.Source.Idx [ .bool, .int Solidity.Source.IntTy.u256 ]
        (.int Solidity.Source.IntTy.u256)) := rfl

/-- A model assignment is intrinsically typed at that exact slot. -/
def callerAssignment (E : Solidity.Source.Env) :
    Expr E [.source .bool, uint7] uint7 :=
  .assign callerIndex (.integer (wideCaller E))

/-- Actual Source local lookup observes the unchanged wide caller value. -/
example (E : Solidity.Source.Env) :
    (Solidity.Source.Locals.cons (.bool true)
      (.cons (wideCaller E) .nil)).get callerIndex.erase = wideCaller E := rfl

/-- Updating the transported integer slot leaves the Boolean prefix intact. -/
example (E : Solidity.Source.Env) (v : Value E.layout uint7) :
    ((Solidity.Source.Locals.cons (.bool true)
      (.cons (wideCaller E) .nil)).set callerIndex.erase v).get .here =
      Solidity.Source.Val.bool true := rfl

/-- A real Source typing derivation can feed the explicit integer embedding.
This establishes a typing endpoint, not evaluation compatibility. -/
def legacyTypedOperand {C : Solidity.Source.Ctx} {e : Solidity.Source.Syn .expr}
    {t : Solidity.Source.IntTy} (d : Solidity.Source.Typed C e (.int t)) :
    Expr C.env (C.tys.map Solidity.Source.ModelWidthV2.Ty.source) (.integer (Integer.ofSource t)) :=
  .fromSourceInteger (liftTyped d)

/-- Duplicate names are not collapsed by carrier erasure. -/
example :
    (eraseLocals [("x", uint7), ("x", .source .bool)]).map Prod.fst =
      ["x", "x"] := eraseLocals_names _

example : (eraseLocals [("x", uint7), ("x", .source .bool)]).length = 2 :=
  eraseLocals_length _

example (t : Solidity.Source.IntTy) :
    (Integer.ofSource t).signed = t.signed ∧
    (Integer.ofSource t).bits = t.bits :=
  ⟨Integer.ofSource_signed t, Integer.ofSource_bits t⟩

/-- A mixed context selects only the intrinsically typed integer slot. -/
def selectCaller : Embedding [uint7] [.source .bool, uint7] :=
  .skip (.keep .nil)

/-- An effectful failing computation retains both its local write and the
entire replacement post-state. The skipped Boolean slot survives unchanged. -/
example (E : Solidity.Source.Env) (s s' : Solidity.Source.St E)
    (old : Value E.layout uint7) (b : Bool) :
    (selectCaller.lift (do
      Solidity.Source.EM.setLocals (.cons (wideCaller E) .nil)
      Solidity.Source.EM.setSt s'
      Solidity.Source.EM.halt (α := Unit) (.revert []))).run
        (.cons (.bool b) (.cons old .nil), s) =
      (.error (.revert []), (.cons (.bool b) (.cons (wideCaller E) .nil), s')) := rfl

example {Γ Δ : Solidity.Source.ModelWidthV2.Ctx} (E : Solidity.Source.Env) (e : Embedding Γ Δ)
    (outer : Solidity.Source.Locals E.layout (eraseCtx Δ))
    (a b : Solidity.Source.Locals E.layout (eraseCtx Γ)) :
    e.project (e.writeback outer a) = a ∧
    e.writeback outer (e.project outer) = outer ∧
    e.writeback (e.writeback outer a) b = e.writeback outer b :=
  ⟨e.project_writeback outer a, e.writeback_project outer, e.writeback_writeback outer a b⟩

example {Γ Δ : Solidity.Source.ModelWidthV2.Ctx} {τ : Solidity.Source.ModelWidthV2.Ty} (E : Solidity.Source.Env) (e : Embedding Γ Δ)
    (outer : Solidity.Source.Locals E.layout (eraseCtx Δ))
    (inner : Solidity.Source.Locals E.layout (eraseCtx Γ)) (i : Solidity.Source.ModelWidthV2.Idx Γ τ)
    (v : Value E.layout τ) :
    (e.project outer).get i.erase = outer.get (e.index i).erase ∧
    e.writeback outer (inner.set i.erase v) =
      (e.writeback outer inner).set (e.index i).erase v :=
  ⟨e.project_get outer i, e.writeback_set outer inner i v⟩

example {Γ Δ : Solidity.Source.ModelWidthV2.Ctx} {τ : Solidity.Source.ModelWidthV2.Ty} (e : Embedding Γ Δ) (i j : Solidity.Source.ModelWidthV2.Idx Γ τ)
    (h : e.index i = e.index j) : i = j := e.index_injective h

example (E : Solidity.Source.Env) (b : Bool) (x y : Value E.layout uint7) :
    (selectCaller.writeback (.cons (.bool b) (.cons x .nil)) (.cons y .nil)).get .here =
      Solidity.Source.Val.bool b :=
  selectCaller.writeback_skipped .here .here _ _

example {Γ Δ : Solidity.Source.ModelWidthV2.Ctx} (E : Solidity.Source.Env) (e : Embedding Γ Δ)
    (m : Solidity.Source.EM E (eraseCtx Γ) Unit)
    (outer : Solidity.Source.Locals E.layout (eraseCtx Δ))
    (inner : Solidity.Source.Locals E.layout (eraseCtx Γ))
    (s s' : Solidity.Source.St E) (halt : Solidity.Source.Halt)
    (h : m.run (e.project outer, s) = (.error halt, (inner, s'))) :
    (e.lift m).run (outer, s) = (.error halt, (e.writeback outer inner, s')) :=
  e.lift_result m outer s s' (.error halt) inner h

/-- Legacy conversion preserves the value, and cannot fail due to widening. -/
example (E : Solidity.Source.Env) (t : Solidity.Source.IntTy)
    (v : Solidity.Source.Val E.layout (.int t)) :
    Solidity.Source.convVal (.int (Integer.ofSource t).carrier) v =
      .ok (legacyInteger v) ∧ (legacyInteger v).key = v.key :=
  ⟨legacyInteger_conv v, legacyInteger_key v⟩

/-- Widening a failed computation preserves its replacement post-state. -/
example (E : Solidity.Source.Env) (s s' : Solidity.Source.St E)
    (halt : Solidity.Source.Halt) :
    (widenAction (t := Solidity.Source.IntTy.u8) (do
      Solidity.Source.EM.setSt s'
      Solidity.Source.EM.halt halt)).run (Solidity.Source.Locals.nil, s) =
      (.error halt, (Solidity.Source.Locals.nil, s')) := by
  rw [widenAction_run]
  rfl

/-- The legacy adapter adds no timeout horizon or evaluation step. -/
example {E : Solidity.Source.Env} {Γ : Solidity.Source.RCtx} {t : Solidity.Source.IntTy}
    (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr) (e : Solidity.Source.RExpr E Γ (.int t))
    (initial : Solidity.Source.Locals E.layout Γ × Solidity.Source.St E) :
    (evalSourceInteger G F 0 e).run initial = (.error .timeout, initial) := by
  rw [evalSourceInteger_run]
  rfl

#print axioms legacyInteger_conv
#print axioms widenAction_run
#print axioms Embedding.lift_result
#print axioms Embedding.writeback_skipped
#print axioms cannot_relabel_seven_as_eight
#print axioms Solidity.Source.ModelWidthV2.uint7_carrier

/-- Actual model callers round-trip for every metadata width, not just byte widths. -/
example (D : Solidity.Source.Layout) (t : Integer) (v : t.prim.Denote) :
    toModel (D := D) t (ofModel (D := D) t v) = v :=
  toModel_ofModel t v

example (D : Solidity.Source.Layout) (t : Integer) (v : Value D (.integer t)) :
    ofModel t (toModel t v) = v := ofModel_toModel t v

example (t : Integer) :
    .int t.carrier = Solidity.Source.Agreement.sourceTy t.prim := carrier_eq_sourceTy t

/-- The actual uint model value200 is retained even at metadata width0 or7. -/
example (D : Solidity.Source.Layout) (bits : Nat) :
    (ofModel (D := D) ⟨false, bits⟩ ⟨200, by decide⟩).key = some 200 := rfl

/-- Signed values outside narrow metadata also retain their full model value. -/
example (D : Solidity.Source.Layout) (bits : Nat) :
    (ofModel (D := D) ⟨true, bits⟩ ⟨-129, by decide⟩).key = some (-129) := rfl

example (D : Solidity.Source.Layout) (t : Solidity.Source.IntTy)
    (v : Solidity.Source.Val D (.int t)) :
    Solidity.PrimTy.num? (toModel (Integer.ofSource t) (legacyInteger v)) = v.key :=
  legacyInteger_model v

#print axioms ofModel_toModel
#print axioms toModel_ofModel
#print axioms toModel_observe

/-- Actual new syntax: the right operand fails by native division by zero. -/
def nativeDivZero (E : Solidity.Source.Env) :
    Solidity.Source.ModelWidthV2.Expr E [uint7] uint7 :=
  .binary .div (.integer (.int 1 (by decide))) (.integer (.int 0 (by decide)))

def nativeOrder (E : Solidity.Source.Env) :
    Solidity.Source.ModelWidthV2.Expr E [uint7] uint7 :=
  .binary .add (.assign .here (.integer (.int 200 (by decide)))) (nativeDivZero E)

/-- Legacy order reaches the failing right child before the left assignment. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } F 10 (nativeOrder E)).run
      (.cons v .nil, s) =
      (.error (.revert (Solidity.Source.panicData .divZero)), (.cons v .nil, s)) := by
  rfl

/-- viaIR retains the left assignment even though the right child fails. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } F 10 (nativeOrder E)).run
      (.cons v .nil, s) =
      (.error (.revert (Solidity.Source.panicData .divZero)),
        (.cons (.int 200 (by decide)) .nil, s)) := by rfl

/-- Both logical families short-circuit before a failing comparison. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier G F 4 (.logical .and (.boolean false)
      (.compare .eq (nativeDivZero E) (nativeDivZero E)))).run (.cons v .nil, s) =
      (.ok (.val (.bool false)), (.cons v .nil, s)) := by rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier G F 4 (.logical .or (.boolean true)
      (.compare .eq (nativeDivZero E) (nativeDivZero E)))).run (.cons v .nil, s) =
      (.ok (.val (.bool true)), (.cons v .nil, s)) := by rfl

/-- The extra pair step times out even though both operands are literals. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier G F 1 (nativeDivZero E)).run (.cons v .nil, s) =
      (.error .timeout, (.cons v .nil, s)) := by rfl

#print axioms liftTyped_evalCarrier
#print axioms evalCarrier_widen_run
#print axioms evalCarrier_assign_integer_run

/-- Native-carrier overflow is still the frozen Source arithmetic panic. -/
def nativeOverflow (E : Solidity.Source.Env) :
    Solidity.Source.ModelWidthV2.Expr E [uint7] uint7 :=
  .binary .add (.integer (.int ((2 ^ 256 - 1 : Nat) : Int) (by decide))) (.integer (.int 1 (by decide)))

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } { F with checked := true } 3
      (nativeOverflow E)).run (.cons v .nil, s) =
      (.error (.revert (Solidity.Source.panicData .arithmetic)), (.cons v .nil, s)) := by rfl

/-- The same native operation wraps under Source unchecked evaluation. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } { F with checked := false } 3
      (nativeOverflow E)).run (.cons v .nil, s) =
      (.ok (.val (.int 0 (by decide))), (.cons v .nil, s)) := by rfl

/-- Comparisons have Boolean results; amounts retain their own intrinsic type. -/
def nativeOne (E : Solidity.Source.Env) :
    Solidity.Source.ModelWidthV2.Expr E [uint7] uint7 := .integer (.int 1 (by decide))

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } F 3
      (.compare .eq (nativeOne E) (nativeOne E))).run (.cons v .nil, s) =
      (.ok (.val (.bool true)), (.cons v .nil, s)) := by rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } F 3
      (.shift .shl (nativeOne E) (nativeOne E) rfl)).run (.cons v .nil, s) =
      (.ok (.val (.int 2 (by decide))), (.cons v .nil, s)) := by rfl

/-- Power uses the frozen Source endpoint, without a new exponent bound. -/
def nativePower (E : Solidity.Source.Env) :
    Solidity.Source.ModelWidthV2.Expr E [uint7] uint7 :=
  .power (.integer (.int 2 (by decide)))
    (show Solidity.Source.ModelWidthV2.Expr E [uint7] uint7 from
      .integer (.int 3 (by decide))) rfl

/-- The nontrivial native power computes two cubed. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } { F with checked := true } 3
      (nativePower E)).run (.cons v .nil, s) =
      (.ok (.val (.int 8 (by decide))), (.cons v .nil, s)) := by rfl

/-- Bitwise unary operations are distinct from logical operations. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (s : Solidity.Source.St E) :
    (evalCarrier G F 2 (.unary .bitNot (nativeOne E))).run (.cons v .nil, s) =
      (.ok (.val (.int ((2 ^ 256 - 2 : Nat) : Int) (by decide))), (.cons v .nil, s)) := by rfl

/-- Duplicate names and repeated shape entries are retained, for every width. -/
def shapedRows (unsignedBits signedBits : Nat) : List ScalarRow :=
  [⟨"x", .uint, unsignedBits, [("element", 7), ("element", 0)]⟩,
   ⟨"x", .int, signedBits, []⟩, ⟨"flag", .bool, 0, [("", 257)]⟩]

example (u s : Nat) :
    (scalarDeclarations (shapedRows u s)).map Prod.fst = ["x", "x", "flag"] :=
  scalarDeclarations_names _

example (u s : Nat) :
    (scalarDeclarations (shapedRows u s)).map (fun r => r.2.2.2) =
      [[("element", 7), ("element", 0)], [], [("", 257)]] :=
  scalarDeclarations_shapes _

example (rows : List ScalarRow) :
    (scalarDeclarations rows).map (fun r => ScalarRow.mk r.1 r.2.1 r.2.2.1 r.2.2.2) = rows :=
  scalarDeclarations_reconstruct rows

/-- Actual model values survive every metadata width, including zero and seven. -/
def shapedValues (C : Solidity.Contract) (H : Solidity.HTy) (u s : Nat) :
    Solidity.TEnv C H (scalarModelCtx (shapedRows u s)) :=
  (⟨200, by decide⟩, ⟨-129, by decide⟩, true, ())

example (D : Solidity.Source.Layout) (C : Solidity.Contract) (H : Solidity.HTy) (u s : Nat) :
    scalarToModel (D := D) (shapedRows u s) (scalarOfModel _ (shapedValues C H u s)) =
      shapedValues C H u s := scalarToModel_ofModel _ _

example (D : Solidity.Source.Layout) (C : Solidity.Contract) (H : Solidity.HTy)
    (rows : List ScalarRow) (vs : Solidity.Source.Locals D (eraseCtx (scalarCtx rows))) :
    scalarOfModel rows (scalarToModel (C := C) (H := H) rows vs) = vs :=
  scalarOfModel_toModel rows vs

/-- Lookup and update commute at a position, without searching by name. -/
example (D : Solidity.Source.Layout) (C : Solidity.Contract) (H : Solidity.HTy)
    (rows : List ScalarRow) (r : ScalarRow) (i : ScalarIdx rows r)
    (vs : Solidity.Source.Locals D (eraseCtx (scalarCtx rows))) :
    Solidity.TEnv.get i.model (scalarToModel (C := C) (H := H) rows vs) =
      r.toModel (vs.get i.source.erase) := scalarToModel_get i vs

example (D : Solidity.Source.Layout) (C : Solidity.Contract) (H : Solidity.HTy)
    (rows : List ScalarRow) (r : ScalarRow) (i : ScalarIdx rows r)
    (v : Value D r.ty) (vs : Solidity.Source.Locals D (eraseCtx (scalarCtx rows))) :
    scalarToModel (C := C) (H := H) rows (vs.set i.source.erase v) =
      Solidity.TEnv.set i.model (r.toModel v) (scalarToModel rows vs) := scalarToModel_set i v vs

#print axioms scalarToModel_ofModel
#print axioms scalarOfModel_toModel
#print axioms scalarToModel_get
#print axioms scalarToModel_set

/-- Scalar transport retains the actual error and preceding assignment effect. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (C : Solidity.Contract) (H : Solidity.HTy)
    (v : Solidity.PrimTy.uint.Denote) (state : Solidity.Source.St E) :
    evalScalarCarrier (C := C) (H := H) [⟨"x", .uint, 7, [("tag", 0)]⟩]
      { G with pipeline := .viaIR } F 5 (nativeOrder E) none true ((v, ()), state) =
      (.error (.revert (Solidity.Source.panicData .divZero)),
        ((⟨200, by decide⟩, ()), state)) := by rfl

example (rows : List ScalarRow) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (C : Solidity.Contract) (H : Solidity.HTy) (fuel : Nat)
    (e : Solidity.Source.ModelWidthV2.Expr E (scalarCtx rows) τ)
    (plan : Solidity.Source.FailureExecution.RuntimePlan) (known : Bool)
    (locals : Solidity.Source.Locals E.layout (eraseCtx (scalarCtx rows)))
    (state : Solidity.Source.St E) :
    evalScalarCarrier rows G F fuel e plan known
      (scalarToModel (C := C) (H := H) rows locals, state) =
      let (result, (post, state')) := (evalCarrier G F fuel e plan known).run (locals, state)
      (result, (scalarToModel (C := C) (H := H) rows post, state')) :=
  evalScalarCarrier_fromSource rows G F fuel e plan known locals state

#print axioms evalScalarCarrier_fromSource

/-- A check placed after a write retains the write on rejection; rollback is
not performed by the expression/check operation. -/
def postWriteGuard (policy : GuardPolicy) (G : Solidity.Source.Glob E)
    (F : Solidity.Source.Fr) : GuardM E (eraseCtx [uint7]) Unit := do
  let _ ← liftGuard (evalCarrier G F 3
    (.assign .here (.integer (.int 200 (by decide)))))
  evalGuard policy G F 3
    (.compare .le (.local .here) (.integer (.int 127 (by decide)))) none true

example (policy : GuardPolicy) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (postWriteGuard policy { G with pipeline := .viaIR } F).run (.cons v .nil, state) =
      (.error (.rejected policy), (.cons (.int 200 (by decide)) .nil, state)) := by rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalGuard (Γ := [uint7]) .assume G F 0 (.boolean false) none true).run (.cons v .nil, state) =
      (.error (.source .timeout), (.cons v .nil, state)) := by rfl

example : (GuardFailure.rejected .assume) ≠ .source .timeout := by
  intro h; cases h

example : observeGuard (.error (.rejected .assume)) = .ok (.error .exhausted) := rfl
example : observeGuard (.error (.rejected .assert)) = .ok (.error .panic) := rfl
example : observeGuard (.error (.rejected .require)) = .ok (.error .revert) := rfl
example : observeGuard (.error (.rejected .panicData)) =
    .ok (.error (.ofData (Solidity.Source.panicData .arithmetic))) := by
  rw [guard_arithmetic_bytes]; rfl

example (policy : GuardPolicy) (condition : Solidity.Val C Γ .bool)
    (state : Solidity.State C Γ) :
    (policy.target condition).runR state =
      match condition.evalT state with
      | .error why => .error why
      | .ok true => .ok ⟨state, List.prefix_refl _⟩
      | .ok false => .error policy.rejection := policy.target_run condition state

example (policy : GuardPolicy) (condition : Solidity.Source.EM E Γ Bool)
    (initial : Solidity.Source.Locals E.layout Γ × Solidity.Source.St E) :
    observeGuard ((checkGuard policy condition).run initial).1 =
      match (condition.run initial).1 with
      | .error why => .error why
      | .ok b => .ok (if b then .ok () else .error policy.rejection) :=
  observeGuard_checkGuard policy condition initial

example (action : Solidity.Source.EM E Γ α)
    (initial : Solidity.Source.Locals E.layout Γ × Solidity.Source.St E) :
    forgetGuard ((liftGuard action).run initial) = some (action.run initial) :=
  forgetGuard_liftGuard action initial

#print axioms GuardPolicy.target_run
#print axioms observeGuard_checkGuard
#print axioms guard_arithmetic_bytes
#print axioms forgetGuard_liftGuard

/-- The actual local guard agrees with the actual model statement for all fuel,
policies, width metadata and shapes; timeout remains a separate observation. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (rows : List ScalarRow) (name : String) (bits : Nat) (shape : List (String × Nat))
    (i : ScalarIdx rows ⟨name, .bool, bits, shape⟩) (policy : GuardPolicy) (fuel : Nat)
    (plan : Solidity.Source.FailureExecution.RuntimePlan) (known : Bool)
    (model : Solidity.State C (scalarModelCtx rows)) (state : Solidity.Source.St E) :
    observeGuard ((evalGuard policy G F fuel (.local i.source) plan known).run
      (scalarOfModel rows model.env, state)).1 =
      match fuel with
      | 0 => .error .timeout
      | _ + 1 => .ok (((policy.target (.simple (.local i.model))).runR model).map (fun _ => ())) :=
  evalGuard_local_model i policy G F fuel plan known model state

#print axioms evalGuard_local_run
#print axioms evalGuard_local_model

/-- Numeric comparisons agree for all carrier values, not just narrow inputs. -/
example (D : Solidity.Source.Layout) (op : Comparison) (t : Integer)
    (a b : Value D (.integer t)) :
    ∃ value : Bool, Solidity.Source.cmpVal op.toSource a b = .ok value ∧
      op.evalModel t (toModel t a) (toModel t b) = some value := comparison_agrees op t a b

example (bits : Nat) : Comparison.le.evalModel ⟨false, bits⟩
    ⟨200, by decide⟩ ⟨127, by decide⟩ = some false := rfl

example (bits : Nat) : Comparison.ne.evalModel ⟨true, bits⟩
    ⟨-129, by decide⟩ ⟨200, by decide⟩ = some true := rfl

/-- A failing comparison child preserves the pipeline's actual earlier effects. -/
def effectfulComparison (E : Solidity.Source.Env) :
    Solidity.Source.ModelWidthV2.Expr E [uint7] (.source .bool) :=
  .compare .le (.assign .here (.integer (.int 200 (by decide)))) (nativeDivZero E)

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } F 10 (effectfulComparison E)).run
      (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)), (.cons v .nil, state)) := by rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } F 10 (effectfulComparison E)).run
      (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)),
        (.cons (.int 200 (by decide)) .nil, state)) := by rfl

/-- Actual model expression evaluation retains its own operand errors. -/
example (op : Comparison) (t : Integer) (a b : Solidity.Val C Γ t.prim)
    (state : Solidity.State C Γ) :
    (op.modelExpr t a b).evalT state = (do
      let x ← a.evalT state
      let y ← b.evalT state
      Solidity.TRes.ofOpt (op.evalModel t x y)) := op.modelExpr_run t a b state

/-- Complete bridge control includes zero fuel and every child failure. -/
example (op : Comparison) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr) (fuel : Nat)
    (a b : Solidity.Source.ModelWidthV2.Expr E Γ (.integer t))
    (plan : Solidity.Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Solidity.Source.Locals E.layout (eraseCtx Γ) × Solidity.Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.compare op a b) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why =>
        (evalCarrier G F fuel (.compare op a b) plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) =>
        ∃ value : Bool, op.evalModel t (toModel t x) (toModel t y) = some value ∧
          (evalCarrier G F fuel (.compare op a b) plan known).run initial =
            (.ok (.val (.bool value)), post) :=
  evalCarrier_compare_model op G F fuel a b plan known initial

#print axioms comparison_agrees
#print axioms evalCarrier_compare_run
#print axioms evalCarrier_compare_model
#print axioms Comparison.modelExpr_run

/-- Width zero uses the model's Nat-subtraction bounds, with no carrier restriction. -/
example (D : Solidity.Source.Layout) :
    Integer.fits (D := D) ⟨false, 0⟩ (.int 0 (by decide)) = true ∧
    Integer.fits (D := D) ⟨false, 0⟩ (.int 1 (by decide)) = false ∧
    Integer.fits (D := D) ⟨true, 0⟩ (.int (-1) (by decide)) = true ∧
    Integer.fits (D := D) ⟨true, 0⟩ (.int 0 (by decide)) = true ∧
    Integer.fits (D := D) ⟨true, 0⟩ (.int (-2) (by decide)) = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The guard is after this explicit write: rejection retains the written 200. -/
example (policy : GuardPolicy) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalWidthGuard policy G F 3
      (.assign .here (.integer (.int 200 (by decide))) :
        Solidity.Source.ModelWidthV2.Expr E [uint7] uint7) none true).run
      (.cons v .nil, state) =
      (.error (.rejected policy), (.cons (.int 200 (by decide)) .nil, state)) := rfl

/-- No guard is emitted at full width or above, even with zero expression fuel.
This says nothing about omitting the operation preceding the guard phase. -/
example (bits : Nat) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (state : Solidity.Source.St E) :
    (evalWidthGuard (Γ := []) .assume G F 0
      (.integer (.int 200 (by change (0 : Int) ≤ 200 ∧ 200 ≤ ((2^256 - 1 : Nat) : Int); decide)) :
        Solidity.Source.ModelWidthV2.Expr E [] (.integer ⟨false, 256 + bits⟩)) none true).run
      (.nil, state) = (.ok (), (.nil, state)) := by
  rw [evalWidthGuard_run, if_pos (Nat.le_add_right 256 bits)]

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalWidthGuard .assume G F 0 (nativeDivZero E) none true).run
      (.cons v .nil, state) = (.error (.source .timeout), (.cons v .nil, state)) := rfl

example (D : Solidity.Source.Layout) (t : Solidity.Source.IntTy)
    (v : Solidity.Source.Val D (.int t)) :
    (Integer.ofSource t).fits (legacyInteger v) = true := legacyInteger_fits v

#print axioms Integer.fits_unsigned
#print axioms legacyInteger_fits
#print axioms evalWidthGuard_run

/-- A post-write guard rejects without undoing the intrinsic-slot write. -/
example (policy : GuardPolicy) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalAssignGuard (Γ := [uint7]) policy G F 3 1 .here
      (.integer (.int 200 (by decide))) none true).run (.cons v .nil, state) =
      (.error (.rejected policy), (.cons (.int 200 (by decide)) .nil, state)) := rfl

/-- Insufficient guard fuel also retains the already completed assignment. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalAssignGuard (Γ := [uint7]) .assume G F 3 0 .here
      (.integer (.int 200 (by decide))) none true).run (.cons v .nil, state) =
      (.error (.source .timeout), (.cons (.int 200 (by decide)) .nil, state)) := rfl

/-- RHS failure stops before the outer write and retains earlier child effects. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalAssignGuard .assume { G with pipeline := .viaIR } F 11 1 .here
      (nativeOrder E) none true).run (.cons v .nil, state) =
      (.error (.source (.revert (Solidity.Source.panicData .divZero))),
        (.cons (.int 200 (by decide)) .nil, state)) := rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalAssignGuard .assume { G with pipeline := .legacy } F 11 1 .here
      (nativeOrder E) none true).run (.cons v .nil, state) =
      (.error (.source (.revert (Solidity.Source.panicData .divZero))),
        (.cons v .nil, state)) := rfl

/-- Full-width bypass skips only the guard, not the actual assignment. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout (.integer ⟨false, 256⟩)) (state : Solidity.Source.St E) :
    (evalAssignGuard (Γ := [.integer ⟨false, 256⟩]) .assume G F 3 0 .here
      (.integer (.int 200 (by decide))) none true).run (.cons v .nil, state) =
      (.ok (), (.cons (.int 200 (by decide)) .nil, state)) := rfl

#print axioms evalWidthGuard_local_run
#print axioms evalAssignGuard_sequence_run
#print axioms evalAssignGuard_run

/-- Actual model checked addition admits values outside metadata bounds. -/
example (bits : Nat) : CheckedArithmetic.add.evalModel ⟨false, bits⟩
    ⟨200, by decide⟩ ⟨1, by decide⟩ = some ⟨201, by decide⟩ := rfl

/-- Model failure and Source's exact panic payload remain distinct observations. -/
example : CheckedArithmetic.div.evalModel ⟨true, 7⟩
    ⟨-((2^255 : Nat) : Int), by decide⟩ ⟨-1, by decide⟩ = none := rfl

example (D : Solidity.Source.Layout) :
    Solidity.Source.binVal true IntegerOp.div.toSource
      (.int (-((2^255 : Nat) : Int)) (by decide) : Value D (.integer ⟨true, 7⟩))
      (.int (-1) (by decide)) =
      .error (.revert (Solidity.Source.panicData .arithmetic)) := rfl

example (D : Solidity.Source.Layout) :
    Solidity.Source.binVal true IntegerOp.div.toSource
      (.int 200 (by decide) : Value D uint7) (.int 0 (by decide)) =
      .error (.revert (Solidity.Source.panicData .divZero)) := rfl

example (D : Solidity.Source.Layout) (op : CheckedArithmetic) (t : Integer)
    (a b : Value D (.integer t)) :
    Solidity.Source.binVal true op.toInteger.toSource a b =
      match op.evalModel t (toModel t a) (toModel t b) with
      | some v => .ok (ofModel t v)
      | none => .error (op.failure b) := checkedArithmetic_agrees op t a b

example {E : Solidity.Source.Env} {Γ : Solidity.Source.ModelWidthV2.Ctx} {t : Integer}
    (op : CheckedArithmetic) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr) (fuel : Nat)
    (a b : Solidity.Source.ModelWidthV2.Expr E Γ (.integer t)) (plan : Solidity.Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Solidity.Source.Locals E.layout (eraseCtx Γ) × Solidity.Source.St E) :
    (evalCarrier G { F with checked := true } fuel (.binary op.toInteger a b) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (carrierPair G.pipeline n
          (fun k => evalCarrier G { F with checked := true } k a plan known)
          (fun k => evalCarrier G { F with checked := true } k b plan known)).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val x, .val y) =>
          (match op.evalModel t (toModel t x) (toModel t y) with
            | some v => .ok (.val (ofModel t v))
            | none => .error (op.failure y), post) :=
  evalCarrier_checkedArithmetic_model op G F fuel a b plan known initial

#print axioms intRes_model
#print axioms checkedArithmetic_agrees
#print axioms evalCarrier_binary_run
#print axioms evalCarrier_checkedArithmetic_model

/-- Native wrapping is at256, not the metadata width: uint7 underflow is
represented by the full carrier while narrow wrapping remains downstream. -/
example : WrappingArithmetic.sub.evalModel ⟨0, by decide⟩ ⟨1, by decide⟩ =
    some ⟨((2^256 - 1 : Nat) : Int), by decide⟩ := rfl

example : WrappingArithmetic.mul.evalModel
    ⟨((2^256 - 1 : Nat) : Int), by decide⟩ ⟨2, by decide⟩ =
    some ⟨((2^256 - 2 : Nat) : Int), by decide⟩ := rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) (τ := uint7) { G with pipeline := .viaIR }
      { F with checked := false } 3
      (.binary .sub (.integer (.int 0 (by decide))) (.integer (.int 1 (by decide))))).run
      (.cons v .nil, state) =
      (.ok (.val (.int ((2^256 - 1 : Nat) : Int) (by decide))), (.cons v .nil, state)) := rfl

example (D : Solidity.Source.Layout) (op : WrappingArithmetic) (bits : Nat)
    (a b : Value D (.integer ⟨false, bits⟩)) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      op.evalModel (toModel ⟨false, bits⟩ a) (toModel ⟨false, bits⟩ b) = some v ∧
      Solidity.Source.binVal false op.toInteger.toSource a b =
        .ok (ofModel ⟨false, bits⟩ v) := unsignedWrapping_agrees op bits a b

example {E : Solidity.Source.Env} {Γ : Solidity.Source.ModelWidthV2.Ctx} (bits : Nat)
    (op : WrappingArithmetic) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr) (fuel : Nat)
    (a b : Solidity.Source.ModelWidthV2.Expr E Γ (.integer ⟨false, bits⟩)) (plan : Solidity.Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Solidity.Source.Locals E.layout (eraseCtx Γ) × Solidity.Source.St E) :
    match fuel with
    | 0 => (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
        plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G { F with checked := false } k a plan known)
        (fun k => evalCarrier G { F with checked := false } k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
          plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) =>
        ∃ v : Solidity.PrimTy.uint.Denote,
          op.evalModel (toModel ⟨false, bits⟩ x) (toModel ⟨false, bits⟩ y) = some v ∧
          (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
            plan known).run initial = (.ok (.val (ofModel ⟨false, bits⟩ v)), post) :=
  evalCarrier_unsignedWrapping_model bits op G F fuel a b plan known initial

#print axioms intRes_unsigned_wrapping
#print axioms unsignedWrapping_agrees
#print axioms evalCarrier_unsignedWrapping_model

/-- Sign conversion is full-carrier two's complement at every metadata width. -/
example (D : Solidity.Source.Layout) (bits : Nat) :
    (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩
      ⟨((2^256 - 1 : Nat) : Int), by decide⟩)).key = some (-1) := by
  rw [carrierSignValue_key]
  change some ((Integer.carrier ⟨true, 0⟩).wrap ((2^256 - 1 : Nat) : Int)) = some (-1)
  decide

example (D : Solidity.Source.Layout) (bits : Nat) :
    (carrierSignValue false (ofModel (D := D) ⟨true, bits⟩
      ⟨-1, by decide⟩)).key = some ((2^256 - 1 : Nat) : Int) := by
  rw [carrierSignValue_key]
  change some ((Integer.carrier ⟨false, 0⟩).wrap (-1)) = some ((2^256 - 1 : Nat) : Int)
  decide

example (D : Solidity.Source.Layout) (bits : Nat) :
    (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩
      ⟨((2^255 : Nat) : Int), by decide⟩)).key = some (-((2^255 : Nat) : Int)) := by
  rw [carrierSignValue_key]
  change some ((Integer.carrier ⟨true, 0⟩).wrap ((2^255 : Nat) : Int)) = some (-((2^255 : Nat) : Int))
  decide

/-- A failing cast child is evaluated once; its earlier writes survive failure. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } F 11 (.carrierSign true (nativeOrder E))).run
      (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)),
        (.cons (.int 200 (by decide)) .nil, state)) := rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } F 11 (.carrierSign true (nativeOrder E))).run
      (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)), (.cons v .nil, state)) := rfl

example {E : Solidity.Source.Env} {Γ : Solidity.Source.ModelWidthV2.Ctx} {t : Integer}
    (signed : Bool) (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr) (fuel : Nat)
    (a : Solidity.Source.ModelWidthV2.Expr E Γ (.integer t)) (plan : Solidity.Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Solidity.Source.Locals E.layout (eraseCtx Γ) × Solidity.Source.St E) :
    (evalCarrier G F fuel (.carrierSign signed a) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (evalCarrier G F n a plan known).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val v) => (.ok (.val (carrierSignValue signed v)), post) :=
  evalCarrier_sign_run signed G F fuel a plan known initial

example {D : Solidity.Source.Layout} {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (bits : Nat) (a : Solidity.Val C Γ .uint) (state : Solidity.State C Γ) :
    (Solidity.Val.unop .toInt rfl rfl a).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok v => .ok (toModel ⟨true, bits⟩
          (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ v))) :=
  carrierSign_toInt_modelRun (D := D) bits a state

example {D : Solidity.Source.Layout} {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (bits : Nat) (a : Solidity.Val C Γ .int) (state : Solidity.State C Γ) :
    (Solidity.Val.unop .toUint rfl rfl a).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok v => .ok (toModel ⟨false, bits⟩
          (carrierSignValue false (ofModel (D := D) ⟨true, bits⟩ v))) :=
  carrierSign_toUint_modelRun (D := D) bits a state

#print axioms carrierSignValue_explicit
#print axioms carrierSign_toInt
#print axioms carrierSign_toUint
#print axioms evalCarrier_sign_run
#print axioms carrierSign_toInt_modelRun
#print axioms carrierSign_toUint_modelRun

/-- Negative callers use the full signed carrier, irrespective of metadata. -/
example : WrappingArithmetic.add.evalSigned ⟨-1, by decide⟩ ⟨2, by decide⟩ =
    some ⟨1, by decide⟩ := rfl

example : WrappingArithmetic.sub.evalSigned
    ⟨-((2^255 : Nat) : Int), by decide⟩ ⟨1, by decide⟩ =
    some ⟨((2^255 - 1 : Nat) : Int), by decide⟩ := rfl

example : WrappingArithmetic.add.evalSigned
    ⟨((2^255 - 1 : Nat) : Int), by decide⟩ ⟨1, by decide⟩ =
    some ⟨-((2^255 : Nat) : Int), by decide⟩ := rfl

example : WrappingArithmetic.mul.evalSigned
    ⟨-((2^255 : Nat) : Int), by decide⟩ ⟨-1, by decide⟩ =
    some ⟨-((2^255 : Nat) : Int), by decide⟩ := rfl

example (D : Solidity.Source.Layout) (op : WrappingArithmetic) (bits : Nat)
    (a b : Value D (.integer ⟨true, bits⟩)) :
    ∃ v : Solidity.PrimTy.int.Denote,
      op.evalSigned (toModel ⟨true, bits⟩ a) (toModel ⟨true, bits⟩ b) = some v ∧
      Solidity.Source.binVal false op.toInteger.toSource a b =
        .ok (ofModel ⟨true, bits⟩ v) := signedWrapping_agrees op bits a b

#print axioms signedWrappingComposition_agrees
#print axioms signedWrapping_source
#print axioms signedWrapping_agrees
#print axioms evalCarrier_signedWrapping_model

/-- A left-hand write survives short-circuit success; the failing right is skipped. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } F 20
      (.logical .or
        (.compare .eq (.assign .here (.integer (.int 200 (by decide))))
          (.integer (.int 200 (by decide))))
        (.compare .eq (nativeDivZero E) (nativeDivZero E)))).run
      (.cons v .nil, state) =
      (.ok (.val (.bool true)), (.cons (.int 200 (by decide)) .nil, state)) := rfl

/-- When the right child is selected, its error retains the left-hand write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } F 20
      (.logical .and
        (.compare .eq (.assign .here (.integer (.int 200 (by decide))))
          (.integer (.int 200 (by decide))))
        (.compare .eq (nativeDivZero E) (nativeDivZero E)))).run
      (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)),
        (.cons (.int 200 (by decide)) .nil, state)) := rfl

/-- Logical constructors use no pair tick: two units suffice for literals. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) G F 2
      (.logical .and (.boolean true) (.boolean false))).run (.cons v .nil, state) =
      (.ok (.val (.bool false)), (.cons v .nil, state)) := rfl

example {C : Solidity.Contract} {Γ : Solidity.Ctx} (op : Logical)
    (a b : Solidity.Val C Γ .bool) (state : Solidity.State C Γ) :
    (op.modelExpr a b).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok value => if op.short value then .ok value else b.evalT state :=
  op.modelExpr_run a b state

#print axioms evalCarrier_logical_run
#print axioms Logical.modelExpr_run

example : Solidity.UnOp.evalT .neg (p := .int) rfl (⟨-200, by decide⟩ : Solidity.PrimTy.int.Denote) =
    some ⟨200, by decide⟩ := rfl

example : Solidity.UnOp.evalT .neg (p := .int) rfl
    (⟨-((2^255 : Nat) : Int), by decide⟩ : Solidity.PrimTy.int.Denote) = none := rfl

/-- The arithmetic error retains the actual child's write of the signed minimum. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout (.integer ⟨true, 7⟩)) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [.integer ⟨true, 7⟩]) G { F with checked := true } 8
      (.unary .neg (.assign .here (.integer (.int (-((2^255 : Nat) : Int)) (by decide)))))).run
      (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .arithmetic)),
        (.cons (.int (-((2^255 : Nat) : Int)) (by decide)) .nil, state)) := rfl

example (D : Solidity.Source.Layout) (bits : Nat) (v : Value D (.integer ⟨true, bits⟩)) :
    Solidity.Source.unaryVal true .neg v =
      match Solidity.UnOp.evalT .neg rfl (toModel ⟨true, bits⟩ v) with
      | some w => .ok (ofModel ⟨true, bits⟩ w)
      | none => .error (.revert (Solidity.Source.panicData .arithmetic)) :=
  checkedSignedNegation_agrees bits v

#print axioms checkedSignedNegation_agrees
#print axioms evalCarrier_unary_run
#print axioms evalCarrier_checkedSignedNegation_model

#print axioms checkedUnsignedNegation_agrees
/-- Native word negation keeps unrestricted metadata, including zero and wide widths. -/
example : uncheckedNegationModel ⟨false, 7⟩ ⟨1, by decide⟩ =
    some ⟨((2^256 - 1 : Nat) : Int), by decide⟩ := rfl

example : uncheckedNegationModel ⟨true, 0⟩ ⟨-200, by decide⟩ = some ⟨200, by decide⟩ := rfl

example : uncheckedNegationModel ⟨true, 257⟩ ⟨-((2^255 : Nat) : Int), by decide⟩ =
    some ⟨-((2^255 : Nat) : Int), by decide⟩ := rfl

/-- The child write remains after successful unsigned word negation. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) G { F with checked := false } 8
      (.unary .neg (.assign .here (.integer (.int 1 (by decide)))))).run (.cons v .nil, state) =
      (.ok (.val (.int ((2^256 - 1 : Nat) : Int) (by decide))),
        (.cons (.int 1 (by decide)) .nil, state)) := rfl

/-- Unary evaluation does not change the child's pipeline-dependent failure effects. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } { F with checked := false } 20
      (.unary .neg (nativeOrder E))).run (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)), (.cons v .nil, state)) := rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } { F with checked := false } 20
      (.unary .neg (nativeOrder E))).run (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)),
        (.cons (.int 200 (by decide)) .nil, state)) := rfl

example {D : Solidity.Source.Layout} (t : Integer) (v : Value D (.integer t)) :
    ∃ w : t.prim.Denote, uncheckedNegationModel t (toModel t v) = some w ∧
      Solidity.Source.unaryVal false .neg v = .ok (ofModel t w) := uncheckedNegation_agrees t v

#print axioms uncheckedNegation_agrees
#print axioms evalCarrier_uncheckedNegation_model

/-- Checked negation retains the successful RHS write on arithmetic failure. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) G { F with checked := true } 8
      (.unary .neg (.assign .here (.integer (.int 200 (by decide)))))).run (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .arithmetic)),
        (.cons (.int 200 (by decide)) .nil, state)) := rfl

/-- Negating zero succeeds and retains the actual RHS write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) G { F with checked := true } 8
      (.unary .neg (.assign .here (.integer (.int 0 (by decide)))))).run (.cons v .nil, state) =
      (.ok (.val (.int 0 (by decide))), (.cons (.int 0 (by decide)) .nil, state)) := rfl

#print axioms evalCarrier_checkedUnsignedNegation_model

/-- Bit-not uses the full carrier even for uint7 metadata and retains the RHS write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) G F 8
      (.unary .bitNot (.assign .here (.integer (.int 200 (by decide)))))).run (.cons v .nil, state) =
      (.ok (.val (.int ((2^256 - 201 : Nat) : Int) (by decide))),
        (.cons (.int 200 (by decide)) .nil, state)) := rfl

/-- The model complement bridge permits width zero and every intrinsic caller value. -/
example {D : Solidity.Source.Layout} (checked : Bool)
    (v : Value D (.integer ⟨false, 0⟩)) :
    ∃ w : Solidity.PrimTy.uint.Denote,
      Solidity.UnOp.evalT .bnot rfl (toModel ⟨false, 0⟩ v) = some w ∧
      Solidity.Source.unaryVal checked .bitNot v = .ok (ofModel ⟨false, 0⟩ w) :=
  unsignedComplement_agrees 0 checked v

#print axioms unsignedComplement_agrees
#print axioms evalCarrier_unsignedComplement_model

/-- Actual model signed complement maps the carrier minimum to its maximum. -/
example : signedComplementModel ⟨-((2^255 : Nat) : Int), by decide⟩ =
    some ⟨((2^255-1 : Nat) : Int), by decide⟩ := rfl

/-- Signed metadata zero does not exclude an initial carrier outside [-1,0]. -/
example {D : Solidity.Source.Layout} (checked : Bool) :
    Solidity.Source.unaryVal checked .bitNot
      (.int (-200) (by decide) : Value D (.integer ⟨true, 0⟩)) =
      .ok (.int 199 (by decide)) := rfl

/-- Signed bit-not retains the actual RHS write under either ambient checkedness. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout (.integer ⟨true, 7⟩)) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [.integer ⟨true, 7⟩]) G F 8
      (.unary .bitNot (.assign .here (.integer (.int 200 (by decide)))))).run (.cons v .nil, state) =
      (.ok (.val (.int (-201) (by decide))), (.cons (.int 200 (by decide)) .nil, state)) := rfl

#print axioms signedComplement_agrees
#print axioms evalCarrier_signedComplement_model

/-- Actual model bitwise results on full words, including values above uint7 range. -/
example : Bitwise.and.evalModel ⟨200, by decide⟩ ⟨128, by decide⟩ = some ⟨128, by decide⟩ := rfl
example : Bitwise.or.evalModel ⟨200, by decide⟩ ⟨128, by decide⟩ = some ⟨200, by decide⟩ := rfl
example : Bitwise.xor.evalModel ⟨200, by decide⟩ ⟨128, by decide⟩ = some ⟨72, by decide⟩ := rfl

/-- Bitwise children retain the actual pipeline-dependent failure effects. -/
def bitwiseOrder (E : Solidity.Source.Env) : Expr E [uint7] uint7 :=
  .binary .bitXor (.assign .here (.integer (.int 200 (by decide))))
    (.binary .div (.integer (.int 1 (by decide))) (.integer (.int 0 (by decide))))

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .legacy } F 20 (bitwiseOrder E)).run (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)), (.cons v .nil, state)) := rfl

example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier { G with pipeline := .viaIR } F 20 (bitwiseOrder E)).run (.cons v .nil, state) =
      (.error (.revert (Solidity.Source.panicData .divZero)),
        (.cons (.int 200 (by decide)) .nil, state)) := rfl

#print axioms unsignedBitwise_agrees
#print axioms evalCarrier_unsignedBitwise_model

/-- A uint7 annotation does not mask a full-carrier shift or its RHS write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) { G with pipeline := pipeline } F 12
      (.shift .shl (.assign .here (.integer (.int 200 (by decide))))
        (.integer (.int 1 (by decide)) : Expr E [uint7] uint7) rfl)).run (.cons v .nil, state) =
      (.ok (.val (.int 400 (by decide))), (.cons (.int 200 (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

/-- The extra pair tick prevents either child from running at fuel one. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (a b : Expr E Γ uint7) (initial : Solidity.Source.Locals E.layout (eraseCtx Γ) × Solidity.Source.St E) :
    (evalCarrier G F 1 (.power a b rfl)).run initial = (.error .timeout, initial) := rfl

#print axioms evalCarrier_shift_run
#print axioms evalCarrier_power_run

/-- Actual model left shift retains all256 carrier bits, not metadata bits. -/
example : unsignedShiftLeftModel ⟨200, by decide⟩ ⟨1, by decide⟩ =
    some ⟨400, by decide⟩ := rfl

/-- The actual operator's large-amount branch returns zero. -/
example : unsignedShiftLeftModel ⟨200, by decide⟩ ⟨256, by decide⟩ =
    some ⟨0, by decide⟩ := rfl

/-- Zero metadata imposes no extra input restriction on this carrier law. -/
example {D : Solidity.Source.Layout} (checked : Bool)
    (a : Value D (.integer ⟨false, 0⟩)) (k : Solidity.PrimTy.uint.Denote) :
    ∃ v, unsignedShiftLeftModel (toModel ⟨false, 0⟩ a) k = some v ∧
      Solidity.Source.shiftVal checked .shl k.val.toNat a =
        .ok (ofModel ⟨false, 0⟩ v) := unsignedShiftLeft_agrees 0 checked a k

#print axioms unsignedShiftLeft_agrees

/-- A large shift amount can itself write an out-of-metadata value; zero result
must retain that write under either actual pipeline. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) { G with pipeline := pipeline } F 12
      (.shift .shl (.integer (.int 200 (by decide)) : Expr E [uint7] uint7)
        (.assign .here (.integer (.int 256 (by decide)))) rfl)).run (.cons v .nil, state) =
      (.ok (.val (.int 0 (by decide))), (.cons (.int 256 (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

#print axioms unsignedCarrier_amount
#print axioms evalCarrier_unsignedShiftLeft_model

/-- A Source count outside the uint carrier range is represented without loss
of left-shift behavior, rather than wrapped modulo256 bits. -/
example : leftShiftAmount (2^256 + 1) = ⟨256, by decide⟩ := rfl
example : unsignedShiftLeftModel ⟨200, by decide⟩ (leftShiftAmount (2^256 + 1)) =
    some ⟨0, by decide⟩ := rfl

/-- Small counts remain exact. -/
example : leftShiftAmount 1 = ⟨1, by decide⟩ := rfl

#print axioms unsignedShiftLeft_count
#print axioms unsignedShiftLeft_nat_agrees

/-- Actual legacy constant evaluation admits a count beyond the uint carrier;
the resulting left shift is zero in both pipelines. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := []) { G with pipeline := pipeline } F 10
      (.shift .shl (.integer (.int 200 (by decide)) : Expr E [] uint7)
        (.legacy (E := E) (Γ := []) (.const (Solidity.Source.Q.ofInt ((2^256 + 1 : Nat) : Int)))) (by decide))).run
      (.nil, state) = (.ok (.val (.int 0 (by decide))), (.nil, state)) := by
  cases pipeline <;> rfl

#print axioms evalCarrier_unsignedShiftLeft_nat_model

/-- Actual unsigned right shift divides the full carrier, independent of metadata. -/
example : unsignedShiftRightModel ⟨200, by decide⟩ ⟨1, by decide⟩ =
    some ⟨100, by decide⟩ := rfl

/-- The actual operator returns zero at the carrier-width threshold. -/
example : unsignedShiftRightModel ⟨200, by decide⟩ ⟨256, by decide⟩ =
    some ⟨0, by decide⟩ := rfl

/-- Zero metadata does not restrict the carrier or amount. -/
example {D : Solidity.Source.Layout} (checked : Bool)
    (a : Value D (.integer ⟨false, 0⟩)) (k : Solidity.PrimTy.uint.Denote) :
    ∃ v, unsignedShiftRightModel (toModel ⟨false, 0⟩ a) k = some v ∧
      Solidity.Source.shiftVal checked .shr k.val.toNat a =
        .ok (ofModel ⟨false, 0⟩ v) := unsignedShiftRight_agrees 0 checked a k

#print axioms unsignedShiftRight_agrees

/-- Decoder-compatible arithmetic spelling keeps the unsigned carrier and write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7]) { G with pipeline := pipeline } F 12
      (.shift .sar (.assign .here (.integer (.int 200 (by decide))))
        (.integer (.int 1 (by decide)) : Expr E [uint7] uint7) rfl)).run (.cons v .nil, state) =
      (.ok (.val (.int 100 (by decide))), (.cons (.int 200 (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

#print axioms unsignedShiftRight_spelling
#print axioms unsignedShiftRight_sar_agrees
#print axioms evalCarrier_unsignedShiftRight_sar_model

/-- A count beyond the uint carrier range is saturated for unsigned right shift,
not reduced modulo the carrier range. -/
example : rightShiftAmount (2^256 + 1) = ⟨256, by decide⟩ := rfl
example : unsignedShiftRightModel ⟨200, by decide⟩ (rightShiftAmount (2^256 + 1)) =
    some ⟨0, by decide⟩ := rfl

/-- Actual constant amount evaluation preserves the arithmetic spelling and
returns zero for the huge count under either pipeline. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := []) { G with pipeline := pipeline } F 10
      (.shift .sar (.integer (.int 200 (by decide)) : Expr E [] uint7)
        (.legacy (E := E) (Γ := []) (.const (Solidity.Source.Q.ofInt ((2^256 + 1 : Nat) : Int)))) (by decide))).run
      (.nil, state) = (.ok (.val (.int 0 (by decide))), (.nil, state)) := by
  cases pipeline <;> rfl

#print axioms unsignedShiftRight_sar_count
#print axioms unsignedShiftRight_sar_nat_agrees
#print axioms evalCarrier_unsignedShiftRight_sar_nat_model

/-- Signed carrier right shift rounds a negative odd value downward. -/
example : signedShiftRightModel ⟨-201, by decide⟩ 1 = some ⟨-101, by decide⟩ := rfl

/-- Huge natural counts preserve sign fill rather than becoming negative counts. -/
example : signedShiftRightModel ⟨-201, by decide⟩ (2^256 + 1) = some ⟨-1, by decide⟩ := rfl

/-- Zero metadata admits every signed carrier and every natural count. -/
example {D : Solidity.Source.Layout} (checked : Bool)
    (a : Value D (.integer ⟨true, 0⟩)) (k : Nat) :
    ∃ v, signedShiftRightModel (toModel ⟨true, 0⟩ a) k = some v ∧
      Solidity.Source.shiftVal checked .sar k a = .ok (ofModel ⟨true, 0⟩ v) :=
  signedShiftRight_nat_agrees 0 checked a k

#print axioms signedShiftRight_nat_agrees

/-- Actual signed Source evaluation retains an out-of-metadata-range write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout (.integer ⟨true, 7⟩))
    (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [.integer ⟨true, 7⟩]) { G with pipeline := pipeline } F 12
      (.shift .sar (.assign .here (.integer (.int (-201) (by decide))))
        (.integer (.int 1 (by decide)) : Expr E [.integer ⟨true, 7⟩] uint7) rfl)).run (.cons v .nil, state) =
      (.ok (.val (.int (-101) (by decide))), (.cons (.int (-201) (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

/-- Actual huge constant amount execution preserves negative sign fill. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := []) { G with pipeline := pipeline } F 10
      (.shift .sar (.integer (.int (-201) (by decide)) : Expr E [] (.integer ⟨true, 7⟩))
        (.legacy (E := E) (Γ := []) (.const (Solidity.Source.Q.ofInt ((2^256 + 1 : Nat) : Int)))) (by decide))).run
      (.nil, state) = (.ok (.val (.int (-1) (by decide))), (.nil, state)) := by
  cases pipeline <;> rfl

#print axioms evalCarrier_signedShiftRight_nat_model

/-- Actual model sign casts retain the sign bit after unsigned left shift. -/
example : signedShiftLeftModel ⟨(0x4000000000000000000000000000000000000000000000000000000000000000 : Int), by decide⟩ 1 =
    some ⟨-(0x8000000000000000000000000000000000000000000000000000000000000000 : Int), by decide⟩ := rfl

/-- Huge counts saturate instead of being reduced modulo the carrier range. -/
example : signedShiftLeftModel ⟨-201, by decide⟩ (2^256 + 1) = some ⟨0, by decide⟩ := rfl

/-- Actual signed Source left shift preserves an out-of-metadata-range write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout (.integer ⟨true, 7⟩))
    (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [.integer ⟨true, 7⟩]) { G with pipeline := pipeline } F 12
      (.shift .shl (.assign .here (.integer (.int (-201) (by decide))))
        (.integer (.int 1 (by decide)) : Expr E [.integer ⟨true, 7⟩] uint7) rfl)).run (.cons v .nil, state) =
      (.ok (.val (.int (-402) (by decide))), (.cons (.int (-201) (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

/-- Actual huge constant execution returns zero under either pipeline. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := []) { G with pipeline := pipeline } F 10
      (.shift .shl (.integer (.int (-201) (by decide)) : Expr E [] (.integer ⟨true, 7⟩))
        (.legacy (E := E) (Γ := []) (.const (Solidity.Source.Q.ofInt ((2^256 + 1 : Nat) : Int)))) (by decide))).run
      (.nil, state) = (.ok (.val (.int 0 (by decide))), (.nil, state)) := by
  cases pipeline <;> rfl

#print axioms signedShiftLeft_nat_agrees
#print axioms evalCarrier_signedShiftLeft_nat_model

/-- Logical right shift differs from arithmetic sign fill on negative carriers. -/
example : signedLogicalShiftRightModel ⟨-1, by decide⟩ 1 =
    some ⟨(0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : Int), by decide⟩ := rfl

/-- Count zero preserves the signed interpretation, including negative values. -/
example : signedLogicalShiftRightModel ⟨-201, by decide⟩ 0 = some ⟨-201, by decide⟩ := rfl

/-- Huge logical counts yield zero, not arithmetic negative sign fill. -/
example : signedLogicalShiftRightModel ⟨-201, by decide⟩ (2^256 + 1) = some ⟨0, by decide⟩ := rfl

example (D : Solidity.Source.Layout) (checked : Bool)
    (a : Value D (.integer ⟨true, 0⟩)) (k : Nat) :
    ∃ v, signedLogicalShiftRightModel (toModel ⟨true, 0⟩ a) k = some v ∧
      Solidity.Source.shiftVal checked .shr k a = .ok (ofModel ⟨true, 0⟩ v) :=
  signedLogicalShiftRight_nat_agrees 0 checked a k

#print axioms signedLogicalShiftRight_nat_agrees

/-- Actual logical signed shift retains an out-of-metadata-range child write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout (.integer ⟨true, 7⟩))
    (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [.integer ⟨true, 7⟩]) { G with pipeline := pipeline } F 12
      (.shift .shr (.assign .here (.integer (.int (-201) (by decide))))
        (.integer (.int 0 (by decide)) : Expr E [.integer ⟨true, 7⟩] uint7) rfl)).run (.cons v .nil, state) =
      (.ok (.val (.int (-201) (by decide))), (.cons (.int (-201) (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

/-- Actual huge constant execution zero-fills instead of arithmetic sign-filling. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := []) { G with pipeline := pipeline } F 10
      (.shift .shr (.integer (.int (-201) (by decide)) : Expr E [] (.integer ⟨true, 7⟩))
        (.legacy (E := E) (Γ := []) (.const (Solidity.Source.Q.ofInt ((2^256 + 1 : Nat) : Int)))) (by decide))).run
      (.nil, state) = (.ok (.val (.int 0 (by decide))), (.nil, state)) := by
  cases pipeline <;> rfl

#print axioms evalCarrier_signedLogicalShiftRight_nat_model

/-- A legacy constant can be evaluated inside a mixed model context without
exposing its model-width slot to legacy indices. The other child retains its write. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout (.integer ⟨true, 7⟩))
    (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [.integer ⟨true, 7⟩]) { G with pipeline := pipeline } F 12
      (.shift .shr (.assign .here (.integer (.int (-201) (by decide))))
        (.embed (.skip .nil) (.legacy (E := E) (Γ := [])
          (.const (Solidity.Source.Q.ofInt ((2^256 + 1 : Nat) : Int))))) (by decide))).run
      (.cons v .nil, state) =
        (.ok (.val (.int 0 (by decide))), (.cons (.int (-201) (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

/-- Positional embedding writes the selected duplicate-typed slot only. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (first second : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7, uint7]) G F 8
      (.embed (.skip (.keep .nil))
        (.assign .here (.integer (.int 200 (by decide)))))).run
      (.cons first (.cons second .nil), state) =
        (.ok (.val (.int 200 (by decide))), (.cons first (.cons (.int 200 (by decide)) .nil), state)) := rfl

/-- Failure still writes back the selected slot while preserving the skipped slot. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (first second : Value E.layout uint7) (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [uint7, uint7]) G { F with checked := true } 10
      (.embed (.skip (.keep .nil))
        (.unary .neg (.assign .here (.integer (.int 200 (by decide))))))).run
      (.cons first (.cons second .nil), state) =
        (.error (.revert (Solidity.Source.panicData .arithmetic)),
          (.cons first (.cons (.int 200 (by decide)) .nil), state)) := rfl

#print axioms evalCarrier_embed_run

#print axioms liftTyped_embed_evalCarrier


-- Word transport controls do not assert model operator or whole-run coverage.
example : (Solidity.Source.Int.bitXor (-201) 200 % (2^0 : Nat)).toNat =
    ((-201 : Int) % (2^0 : Nat)).toNat ^^^ ((200 : Int) % (2^0 : Nat)).toNat := by
  exact Solidity.Source.ModelWidthV2.Bitwise.xor_word 0 (-201) 200
#print axioms Solidity.Source.ModelWidthV2.signedXor_word

-- Opposite-sign operands remain unrestricted by metadata, including uint7-sized annotations.
example (bits : Nat) :
    (Solidity.Source.ModelWidthV2.Integer.carrier ⟨true, bits⟩).wrap
      (Solidity.Source.Int.bitXor
        ((Solidity.Source.ModelWidthV2.Integer.carrier ⟨false, bits⟩).wrap (-201))
        ((Solidity.Source.ModelWidthV2.Integer.carrier ⟨false, bits⟩).wrap 200)) = -1 := by
  rw [Solidity.Source.ModelWidthV2.signedXor_word]
  change (Solidity.Source.ModelWidthV2.Integer.carrier ⟨true, bits⟩).wrap (-1) = -1
  apply Solidity.Source.ModelWidthV2.carrier_wrap_of_range ⟨true, bits⟩ (-1)
  constructor
  · change -((2^255 : Nat) : Int) ≤ -1
    have h := Nat.two_pow_pos 255
    omega
  · change (-1 : Int) ≤ ((2^255 - 1 : Nat) : Int)
    omega

/-- The actual signed model composition preserves opposite-sign XOR. -/
example : signedXorModel ⟨-201, by decide⟩ ⟨200, by decide⟩ = some ⟨-1, by decide⟩ := rfl

/-- Negative operands use their full carrier words, including cancellation. -/
example : signedXorModel ⟨-1, by decide⟩ ⟨-1, by decide⟩ = some ⟨0, by decide⟩ := rfl

/-- Zero metadata imposes no operand-fit restriction on the operator bridge. -/
example (D : Solidity.Source.Layout) (checked : Bool)
    (a b : Value D (.integer ⟨true, 0⟩)) :
    ∃ v, signedXorModel (toModel ⟨true, 0⟩ a) (toModel ⟨true, 0⟩ b) = some v ∧
      Solidity.Source.binVal checked .bitXor a b = .ok (ofModel ⟨true, 0⟩ v) :=
  signedXor_agrees 0 checked a b

#print axioms signedXor_agrees

/-- Signed XOR retains an out-of-metadata write under either child order. -/
example (G : Solidity.Source.Glob E) (F : Solidity.Source.Fr)
    (pipeline : Solidity.Roadmap.Pipeline) (v : Value E.layout (.integer ⟨true, 7⟩))
    (state : Solidity.Source.St E) :
    (evalCarrier (Γ := [.integer ⟨true, 7⟩]) { G with pipeline := pipeline } F 12
      (.binary .bitXor (.assign .here (.integer (.int (-201) (by decide))))
        (.integer (.int 200 (by decide))))).run (.cons v .nil, state) =
      (.ok (.val (.int (-1) (by decide))), (.cons (.int (-201) (by decide)) .nil, state)) := by
  cases pipeline <;> rfl

#print axioms evalCarrier_signedXor_model

end Solidity.Examples.Source.ModelWidthV2
