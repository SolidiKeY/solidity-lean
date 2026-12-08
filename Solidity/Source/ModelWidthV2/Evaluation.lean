import Solidity.Source.ModelWidthV2.Typing
import Solidity.Source.Eval
import Solidity.Source.Agreement.Primitive
import Solidity.Source.Hoare

/-!
Provisional state transport and native-carrier evaluation for model-width review.
This preserves actual Source computations and their complete failure post-state.
Metadata-width checks, model mode dispatch and consumer adoption remain separate.
-/
namespace Solidity.Source.ModelWidthV2

/-- An order-preserving selection of exactly typed slots. Erased type equality
cannot be used to select a model-width slot as a legacy slot. -/
inductive Embedding : Ctx → Ctx → Type where
  | nil : Embedding [] []
  | keep {Γ Δ : Ctx} {τ : Ty} : Embedding Γ Δ → Embedding (τ :: Γ) (τ :: Δ)
  | skip {Γ Δ : Ctx} {τ : Ty} : Embedding Γ Δ → Embedding Γ (τ :: Δ)

namespace Embedding

variable {Γ Δ : Ctx} {τ : Ty} {D : Source.Layout}

def index : {Γ Δ : Ctx} → {τ : Ty} → Embedding Γ Δ → Idx Γ τ → Idx Δ τ
  | _, _, _, .keep _, .here => .here
  | _, _, _, .keep e, .there i => .there (e.index i)
  | _, _, _, .skip e, i => .there (e.index i)

def project : {Γ Δ : Ctx} → Embedding Γ Δ → Source.Locals D (eraseCtx Δ) →
    Source.Locals D (eraseCtx Γ)
  | _, _, .nil, .nil => .nil
  | _, _, .keep e, .cons v rest => .cons v (e.project rest)
  | _, _, .skip e, .cons _ rest => e.project rest

def writeback : {Γ Δ : Ctx} → Embedding Γ Δ → Source.Locals D (eraseCtx Δ) →
    Source.Locals D (eraseCtx Γ) → Source.Locals D (eraseCtx Δ)
  | _, _, .nil, .nil, .nil => .nil
  | _, _, .keep e, .cons _ rest, .cons v inner => .cons v (e.writeback rest inner)
  | _, _, .skip e, .cons v rest, inner => .cons v (e.writeback rest inner)

theorem project_get (e : Embedding Γ Δ) (outer : Source.Locals D (eraseCtx Δ))
    (i : Idx Γ τ) :
    (e.project outer).get i.erase = outer.get (e.index i).erase := by
  induction e with
  | nil => cases i
  | keep e ih => cases outer; cases i <;> simp only [project, index, Idx.erase, Source.Locals.get, ih]
  | skip e ih => cases outer; simp only [project, index, Idx.erase, Source.Locals.get, ih]

theorem project_writeback (e : Embedding Γ Δ)
    (outer : Source.Locals D (eraseCtx Δ)) (inner : Source.Locals D (eraseCtx Γ)) :
    e.project (e.writeback outer inner) = inner := by
  induction e with
  | nil => cases outer; cases inner; rfl
  | keep e ih => cases outer; cases inner; simp only [writeback, project, ih]
  | skip e ih => cases outer; simp only [writeback, project, ih]

theorem writeback_project (e : Embedding Γ Δ) (outer : Source.Locals D (eraseCtx Δ)) :
    e.writeback outer (e.project outer) = outer := by
  induction e with
  | nil => cases outer; rfl
  | keep e ih => cases outer; simp only [writeback, project, ih]
  | skip e ih => cases outer; simp only [writeback, project, ih]

theorem writeback_writeback (e : Embedding Γ Δ)
    (outer : Source.Locals D (eraseCtx Δ))
    (a b : Source.Locals D (eraseCtx Γ)) :
    e.writeback (e.writeback outer a) b = e.writeback outer b := by
  induction e with
  | nil => cases outer; cases a; cases b; rfl
  | keep e ih => cases outer; cases a; cases b; simp only [writeback, ih]
  | skip e ih => cases outer; simp only [writeback, ih]

theorem writeback_set (e : Embedding Γ Δ)
    (outer : Source.Locals D (eraseCtx Δ)) (inner : Source.Locals D (eraseCtx Γ))
    (i : Idx Γ τ) (v : Value D τ) :
    e.writeback outer (inner.set i.erase v) =
      (e.writeback outer inner).set (e.index i).erase v := by
  induction e with
  | nil => cases i
  | keep e ih => cases outer; cases inner; cases i <;>
      simp only [writeback, index, Idx.erase, Source.Locals.set, ih]
  | skip e ih => cases outer; simp only [writeback, index, Idx.erase, Source.Locals.set, ih]

/-- The selected indices are positional and cannot alias each other. -/
theorem index_injective (e : Embedding Γ Δ) {i j : Idx Γ τ}
    (h : e.index i = e.index j) : i = j := by
  induction e with
  | nil => cases i
  | keep e ih =>
    cases i with
    | here => cases j with
      | here => rfl
      | there j => cases h
    | there i => cases j with
      | here => cases h
      | there j => exact congrArg Idx.there (ih (Idx.there.inj h))
  | skip e ih => exact ih (Idx.there.inj h)

/-- A position omitted by the exact-type selection. -/
inductive Skipped : {Γ Δ : Ctx} → Embedding Γ Δ → Idx Δ τ → Prop where
  | keep {Γ Δ : Ctx} {e : Embedding Γ Δ} {i : Idx Δ τ} {σ : Ty} :
      Skipped e i → Skipped (e.keep (τ := σ)) (.there i)
  | here {Γ Δ : Ctx} {e : Embedding Γ Δ} : Skipped (e.skip (τ := τ)) .here
  | there {Γ Δ : Ctx} {e : Embedding Γ Δ} {i : Idx Δ τ} {σ : Ty} :
      Skipped e i → Skipped (e.skip (τ := σ)) (.there i)

theorem writeback_skipped (e : Embedding Γ Δ) (i : Idx Δ τ) (h : Skipped e i)
    (outer : Source.Locals D (eraseCtx Δ)) (inner : Source.Locals D (eraseCtx Γ)) :
    (e.writeback outer inner).get i.erase = outer.get i.erase := by
  induction h with
  | keep h ih => cases outer; cases inner; exact ih _ _
  | here => cases outer; rfl
  | there h ih => cases outer; exact ih _ _

/-- Retain the inner post-state even on failure. Unlike EM.sub, this writes
back selected locals. Stored skipped values are preserved; their reachable
heap/storage contents are not claimed unchanged. -/
def lift {E : Source.Env} {α : Type} (e : Embedding Γ Δ)
    (m : Source.EM E (eraseCtx Γ) α) : Source.EM E (eraseCtx Δ) α :=
  ExceptT.mk fun (outer, s) =>
    let (result, (inner, s')) := m.run (e.project outer, s)
    (result, (e.writeback outer inner, s'))

theorem lift_run {E : Source.Env} {α : Type} (e : Embedding Γ Δ)
    (m : Source.EM E (eraseCtx Γ) α)
    (outer : Source.Locals E.layout (eraseCtx Δ)) (s : Source.St E) :
    (e.lift m).run (outer, s) =
      let (result, (inner, s')) := m.run (e.project outer, s)
      (result, (e.writeback outer inner, s')) := rfl

/-- Both success and every Source failure retain the complete run pair. -/
theorem lift_result {E : Source.Env} {α : Type} (e : Embedding Γ Δ)
    (m : Source.EM E (eraseCtx Γ) α)
    (outer : Source.Locals E.layout (eraseCtx Δ)) (s s' : Source.St E)
    (result : Except Source.Halt α) (inner : Source.Locals E.layout (eraseCtx Γ))
    (h : m.run (e.project outer, s) = (result, (inner, s'))) :
    (e.lift m).run (outer, s) = (result, (e.writeback outer inner, s')) := by
  rw [lift_run, h]

end Embedding
/-- Existing Source integer values widen from their own intrinsic bounds.
This does not restrict model caller values or provide inverse narrowing. -/
theorem legacyInteger_implicit (t : Source.IntTy) :
    t.implicit (Integer.ofSource t).carrier = true := by
  simp only [Source.IntTy.implicit, Integer.ofSource, Integer.carrier,
    beq_self_eq_true, Bool.true_and, decide_eq_true t.valid.2.2, Bool.true_or]

theorem legacyInteger_range (t : Source.IntTy) (x : Int)
    (h : t.lo ≤ x ∧ x ≤ t.hi) :
    (Integer.ofSource t).carrier.lo ≤ x ∧ x ≤ (Integer.ofSource t).carrier.hi := by
  have bounds := Source.implicit_int_range (legacyInteger_implicit t)
  exact ⟨Int.le_trans bounds.1 h.1, Int.le_trans h.2 bounds.2⟩

def legacyInteger {D : Source.Layout} {t : Source.IntTy}
    (v : Source.Val D (.int t)) : Value D (.integer (Integer.ofSource t)) := by
  cases v with
  | int x h => exact .int x (legacyInteger_range t x h)
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

theorem legacyInteger_conv {D : Source.Layout} {t : Source.IntTy}
    (v : Source.Val D (.int t)) :
    Source.convVal (.int (Integer.ofSource t).carrier) v = .ok (legacyInteger v) := by
  cases v with
  | int x h =>
    simp only [Source.convVal, Source.mkInt, dif_pos (legacyInteger_range t x h)]
    rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

theorem legacyInteger_key {D : Source.Layout} {t : Source.IntTy}
    (v : Source.Val D (.int t)) : (legacyInteger v).key = v.key := by
  cases v with
  | int x h => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Widen only a returned legacy value; retain every error and the full post-state. -/
def widenAction {E : Source.Env} {Γ : Source.RCtx} {t : Source.IntTy}
    (m : Source.EM E Γ (Source.Val E.layout (.int t))) :
    Source.EM E Γ (Value E.layout (.integer (Integer.ofSource t))) :=
  ExceptT.mk fun initial =>
    let (result, post) := m.run initial
    (result.map legacyInteger, post)

theorem widenAction_run {E : Source.Env} {Γ : Source.RCtx} {t : Source.IntTy}
    (m : Source.EM E Γ (Source.Val E.layout (.int t)))
    (initial : Source.Locals E.layout Γ × Source.St E) :
    (widenAction m).run initial =
      let (result, post) := m.run initial
      (result.map legacyInteger, post) := by
  rfl

def legacyRValue {D : Source.Layout} {t : Source.IntTy} :
    Source.RVal D (.int t) → Source.RVal D (.int (Integer.ofSource t).carrier)
  | .val v => .val (legacyInteger v)

/-- Actual legacy integer evaluation, widened at unchanged fuel. This covers
all existing integer-result Source expressions, not model-width arithmetic. -/
def evalSourceInteger {E : Source.Env} {Γ : Source.RCtx} {t : Source.IntTy}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Source.RExpr E Γ (.int t))
    (plan : Source.FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    Source.EM E Γ (Source.RVal E.layout (.int (Integer.ofSource t).carrier)) :=
  ExceptT.mk fun initial =>
    let (result, post) := (Source.evalE G F fuel e plan calldataKnown).run initial
    (result.map legacyRValue, post)

theorem evalSourceInteger_run {E : Source.Env} {Γ : Source.RCtx} {t : Source.IntTy}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Source.RExpr E Γ (.int t))
    (plan : Source.FailureExecution.RuntimePlan) (calldataKnown : Bool)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    (evalSourceInteger G F fuel e plan calldataKnown).run initial =
      let (result, post) := (Source.evalE G F fuel e plan calldataKnown).run initial
      (result.map legacyRValue, post) := rfl

/-- Actual model primitive type; metadata width does not restrict its values. -/
def Integer.prim (t : Integer) : Solidity.PrimTy :=
  if t.signed then .int else .uint

theorem carrier_eq_sourceTy (t : Integer) :
    .int t.carrier = Source.Agreement.sourceTy t.prim := by
  cases t with | mk signed bits => cases signed <;> rfl

theorem carrier_range_iff (t : Integer) (n : Int) :
    t.prim.inRange n = true ↔ t.carrier.lo ≤ n ∧ n ≤ t.carrier.hi := by
  cases t with
  | mk signed bits =>
    cases signed
    · exact Source.Agreement.uint_range n
    · exact Source.Agreement.int_range n

/-- Total carrier-to-model transport, independent of the metadata width. -/
def toModel {D : Source.Layout} (t : Integer)
    (v : Value D (.integer t)) : t.prim.Denote := by
  cases v with
  | int n h =>
    have range := (carrier_range_iff t n).mpr h
    cases t with
    | mk signed bits => cases signed <;> exact ⟨n, range⟩
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Total model-to-carrier transport reuses the existing primitive embedding. -/
def ofModel {D : Source.Layout} (t : Integer) (v : t.prim.Denote) :
    Value D (.integer t) := by
  cases t with
  | mk signed bits =>
    cases signed
    · exact Source.Agreement.ofModel D .uint v
    · exact Source.Agreement.ofModel D .int v

theorem ofModel_toModel {D : Source.Layout} (t : Integer)
    (v : Value D (.integer t)) : ofModel t (toModel t v) = v := by
  cases v with
  | int n h => cases t with
    | mk signed bits => cases signed <;> rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

theorem toModel_ofModel {D : Source.Layout} (t : Integer) (v : t.prim.Denote) :
    toModel (D := D) t (ofModel (D := D) t v) = v := by
  cases t with
  | mk signed bits => cases signed <;> cases v <;> rfl

theorem toModel_observe {D : Source.Layout} (t : Integer)
    (v : Value D (.integer t)) : Solidity.PrimTy.num? (toModel t v) = v.key := by
  cases v with
  | int n h => cases t with
    | mk signed bits => cases signed <;> rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Legacy widening has the same model observation, without inverse narrowing. -/
theorem legacyInteger_model {D : Source.Layout} {t : Source.IntTy}
    (v : Source.Val D (.int t)) :
    Solidity.PrimTy.num? (toModel (Integer.ofSource t) (legacyInteger v)) = v.key := by
  rw [toModel_observe, legacyInteger_key]

/-- A wholly legacy context erases without changing its positions or types. -/
theorem eraseCtx_source (Γ : Source.RCtx) : eraseCtx (Γ.map Ty.source) = Γ := by
  induction Γ with
  | nil => rfl
  | cons τ Γ ih => exact congrArg (List.cons τ) ih

/-- Administrative context equality transports the complete execution. -/
def transportAction {E : Source.Env} {Γ Δ : Source.RCtx} {α : Type}
    (h : Γ = Δ) (m : Source.EM E Γ α) : Source.EM E Δ α := h ▸ m

theorem transportAction_run {E : Source.Env} {Γ Δ : Source.RCtx} {α : Type}
    (h : Γ = Δ) (m : Source.EM E Γ α) (locals : Source.Locals E.layout Γ)
    (state : Source.St E) :
    (transportAction h m).run (h ▸ locals, state) =
      let (result, (post, state')) := m.run (locals, state)
      (result, (h ▸ post, state')) := by cases h; rfl

def mapCarrierResult {E : Source.Env} {Γ : Source.RCtx} {α β : Type}
    (f : α → β) (m : Source.EM E Γ α) : Source.EM E Γ β :=
  ExceptT.mk fun initial =>
    let (result, post) := m.run initial
    (result.map f, post)

/-- The extra pair horizon and child order match the native Source pair step. -/
def carrierPair {E : Source.Env} {Γ : Source.RCtx} {α β : Type}
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat)
    (left : Nat → Source.EM E Γ α) (right : Nat → Source.EM E Γ β) :
    Source.EM E Γ (α × β) :=
  match fuel with
  | 0 => Source.EM.halt .timeout
  | n + 1 => match pipeline with
    | .legacy => do let y ← right n; let x ← left n; pure (x, y)
    | .viaIR => do let x ← left n; let y ← right n; pure (x, y)

/-- Ordinary constructors retain Source's horizon and calldata wrapper. -/
def carrierStep {E : Source.Env} {Γ : Source.RCtx} (τ : Source.STy)
    (known : Bool) (fuel : Nat)
    (run : Nat → Source.EM E Γ (Source.RVal E.layout τ)) :
    Source.EM E Γ (Source.RVal E.layout τ) :=
  match fuel with
  | 0 => Source.EM.halt .timeout
  | n + 1 => Source.withLibraryCalldata known τ (run n)

/-- Executable native-carrier interpretation. Width metadata remains intrinsic,
but this function does not implement metadata checks or ignoring-mode dispatch.
Legacy delegation and widening are administrative, at the exact supplied fuel.
`F.checked` here has only its frozen Source meaning. -/
def evalCarrier {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    {Γ : Ctx} {τ : Ty} (e : Expr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan := none) (known : Bool := true) :
    Source.EM E (eraseCtx Γ) (Source.RVal E.layout τ.erase) :=
  match e with
  | .legacy e => transportAction (eraseCtx_source _).symm (Source.evalE G F fuel e plan known)
  | .fromSourceInteger a => mapCarrierResult legacyRValue (evalCarrier G F fuel a plan known)
  | .local i => carrierStep _ known fuel fun _ => do
      return .val ((← Source.EM.locals).get i.erase)
  | .integer v => carrierStep _ known fuel fun _ => pure (.val v)
  | .boolean b => carrierStep _ known fuel fun _ => pure (.val (.bool b))
  | .binary op a b => carrierStep _ known fuel fun n => do
      let (x, y) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (← Source.EM.lift (Source.binVal F.checked op.toSource
        (← Source.getV x) (← Source.getV y)))
  | .compare op a b => carrierStep _ known fuel fun n => do
      let (x, y) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (.bool (← Source.EM.lift (Source.cmpVal op.toSource
        (← Source.getV x) (← Source.getV y))))
  | .logical op a b => carrierStep _ known fuel fun n => do
      let x ← Source.getV (← evalCarrier G F n a plan known)
      match x.key with
      | some k =>
        if (op = .and && k = 0) || (op = .or && k = 1) then return .val x
        else return .val (← Source.getV (← evalCarrier G F n b plan known))
      | none => Source.EM.halt (.stuck "logical operand")
  | .shift op a b _ => carrierStep _ known fuel fun n => do
      let (x, k) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (← Source.EM.lift (Source.shiftVal F.checked op.toSource
        (← Source.EM.lift k.amount) (← Source.getV x)))
  | .power a b _ => carrierStep _ known fuel fun n => do
      let (x, k) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (← Source.EM.lift (Source.shiftVal F.checked .exp
        (← Source.EM.lift k.amount) (← Source.getV x)))
  | .unary op a => carrierStep _ known fuel fun n => do
      let x ← Source.getV (← evalCarrier G F n a plan known)
      return .val (← Source.EM.lift (Source.unaryVal F.checked op.toSource x))
  | .carrierSign signed a => carrierStep _ known fuel fun n => do
      let x ← Source.getV (← evalCarrier G F n a plan known)
      return .val (← Source.EM.lift (Source.convExplicitVal _ x))
  | .assign i rhs => carrierStep _ known fuel fun n => do
      let value ← evalCarrier G F n rhs plan known
      let loc ← Source.evalLoc G F n (.local i.erase) plan known
      let x ← Source.getV value
      Source.writeLoc F n loc x
      return .val x
termination_by structural e

/-- Actual legacy typing reaches the existing evaluator with exact complete
run-pair transport, including failures and all state fields. -/
theorem liftTyped_evalCarrier {C : Source.Ctx} {term : Source.Syn .expr} {τ : Source.STy}
    (d : Source.Typed C term τ) (G : Source.Glob C.env) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (locals : Source.Locals C.env.layout C.tys) (state : Source.St C.env) :
    (evalCarrier G F fuel (liftTyped d) plan known).run
      ((eraseCtx_source C.tys).symm ▸ locals, state) =
      let (result, (post, state')) := (Source.evalE G F fuel d.toR plan known).run (locals, state)
      (result, ((eraseCtx_source C.tys).symm ▸ post, state')) :=
  transportAction_run _ _ _ _

/-- Widening adds no recursive fuel step and preserves every error/post-state. -/
theorem evalCarrier_widen_run {E : Source.Env} {Γ : Ctx} {t : Source.IntTy}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (a : Expr E Γ (.source (.int t)))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.fromSourceInteger a) plan known).run initial =
      let (result, post) := (evalCarrier G F fuel a plan known).run initial
      (result.map legacyRValue, post) := rfl

/-- Local integer assignment preserves the RHS failure state, or writes its
returned value at the exact intrinsic slot. No success premise or rollback. -/
theorem evalCarrier_assign_integer_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (i : Idx Γ (.integer t))
    (rhs : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F (n + 2) (.assign i rhs) plan known).run initial =
      let (result, (locals, state)) := (evalCarrier G F (n + 1) rhs plan known).run initial
      match result with
      | .error h => (.error h, (locals, state))
      | .ok (.val v) => (.ok (.val v), (locals.set i.erase v, state)) := by
  cases known <;>
    simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
      Source.STy.containsCalldata, Bool.false_eq_true, if_false, Source.evalLoc]
  all_goals
    generalize h : (evalCarrier G F (n + 1) rhs plan _).run initial = result
    rcases result with ⟨result, locals, state⟩
    cases result with
    | error halt => rw [Source.Hoare.run_bind, h]
    | ok value => cases value with
      | val v => rw [Source.Hoare.run_bind, h]; rfl

/-- Neutral scalar caller metadata. Shape and names are retained verbatim;
this is not a conversion of non-scalar elaborator locals. -/
structure ScalarRow where
  name : String
  prim : Solidity.PrimTy
  bits : Nat
  shape : List (String × Nat)

def ScalarRow.ty (r : ScalarRow) : Ty :=
  match r.prim with
  | .bool => .source .bool
  | .uint => .integer ⟨false, r.bits⟩
  | .int => .integer ⟨true, r.bits⟩

def scalarCtx (rows : List ScalarRow) : Ctx := rows.map ScalarRow.ty

def scalarModelCtx (rows : List ScalarRow) : Solidity.Ctx :=
  rows.map fun r => .val r.prim

/-- Metadata travels with each positional row, including duplicate names. -/
def scalarDeclarations (rows : List ScalarRow) :
    List (String × Solidity.PrimTy × Nat × List (String × Nat)) :=
  rows.map fun r => (r.name, r.prim, r.bits, r.shape)

theorem scalarDeclarations_names (rows : List ScalarRow) :
    (scalarDeclarations rows).map Prod.fst = rows.map ScalarRow.name := by
  simp only [scalarDeclarations, List.map_map]
  rfl

theorem scalarDeclarations_shapes (rows : List ScalarRow) :
    (scalarDeclarations rows).map (fun r => r.2.2.2) = rows.map ScalarRow.shape := by
  simp only [scalarDeclarations, List.map_map]
  rfl

/-- Reconstruct every row; no name uniqueness, shape or width premise. -/
theorem scalarDeclarations_reconstruct (rows : List ScalarRow) :
    (scalarDeclarations rows).map (fun r => ScalarRow.mk r.1 r.2.1 r.2.2.1 r.2.2.2) =
      rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases r
    simpa only [scalarDeclarations, List.map_cons] using congrArg (List.cons _) ih

def ScalarRow.toModel {D : Source.Layout} (r : ScalarRow)
    (v : Value D r.ty) : r.prim.Denote := by
  cases r with
  | mk name prim bits shape =>
    cases prim with
    | uint => exact ModelWidthV2.toModel ⟨false, bits⟩ v
    | int => exact ModelWidthV2.toModel ⟨true, bits⟩ v
    | bool => cases v with
      | bool b => exact b
      | memRef h _ => cases h
      | storRef h _ => cases h
      | cdRef h _ _ => cases h

def ScalarRow.ofModel {D : Source.Layout} (r : ScalarRow)
    (v : r.prim.Denote) : Value D r.ty := by
  cases r with
  | mk name prim bits shape =>
    cases prim with
    | uint => exact ModelWidthV2.ofModel ⟨false, bits⟩ v
    | int => exact ModelWidthV2.ofModel ⟨true, bits⟩ v
    | bool => exact .bool v

theorem ScalarRow.toModel_ofModel {D : Source.Layout} (r : ScalarRow)
    (v : r.prim.Denote) : r.toModel (D := D) (r.ofModel v) = v := by
  cases r with
  | mk name prim bits shape =>
    cases prim with
    | bool => rfl
    | uint => exact ModelWidthV2.toModel_ofModel (D := D) ⟨false, bits⟩ v
    | int => exact ModelWidthV2.toModel_ofModel (D := D) ⟨true, bits⟩ v

theorem ScalarRow.ofModel_toModel {D : Source.Layout} (r : ScalarRow)
    (v : Value D r.ty) : r.ofModel (r.toModel v) = v := by
  cases r with
  | mk name prim bits shape =>
    cases prim with
    | uint => exact ModelWidthV2.ofModel_toModel ⟨false, bits⟩ v
    | int => exact ModelWidthV2.ofModel_toModel ⟨true, bits⟩ v
    | bool => cases v with
      | bool b => rfl
      | memRef h _ => cases h
      | storRef h _ => cases h
      | cdRef h _ _ => cases h

/-- Actual model environments, not a surrogate list of numeric observations. -/
def scalarToModel {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy} :
    (rows : List ScalarRow) → Source.Locals D (eraseCtx (scalarCtx rows)) →
      Solidity.TEnv C H (scalarModelCtx rows)
  | [], .nil => ()
  | r :: rs, .cons v vs => (r.toModel v, scalarToModel rs vs)

def scalarOfModel {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy} :
    (rows : List ScalarRow) → Solidity.TEnv C H (scalarModelCtx rows) →
      Source.Locals D (eraseCtx (scalarCtx rows))
  | [], _ => .nil
  | r :: rs, vs => .cons (r.ofModel vs.1) (scalarOfModel rs vs.2)

theorem scalarToModel_ofModel {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy}
    (rows : List ScalarRow) (vs : Solidity.TEnv C H (scalarModelCtx rows)) :
    scalarToModel (D := D) rows (scalarOfModel rows vs) = vs := by
  induction rows with
  | nil => cases vs; rfl
  | cons r rs ih =>
    simp only [scalarToModel, scalarOfModel, ScalarRow.toModel_ofModel, ih]
    cases vs; rfl

theorem scalarOfModel_toModel {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy}
    (rows : List ScalarRow) (vs : Source.Locals D (eraseCtx (scalarCtx rows))) :
    scalarOfModel rows (scalarToModel (C := C) (H := H) rows vs) = vs := by
  induction rows with
  | nil => cases vs; rfl
  | cons r rs ih =>
    cases vs with
    | cons v vs =>
      simp only [scalarToModel, scalarOfModel, ScalarRow.ofModel_toModel, ih]

/-- A position retains the complete caller row, not just its erased value type. -/
inductive ScalarIdx : List ScalarRow → ScalarRow → Type where
  | here {r rs} : ScalarIdx (r :: rs) r
  | there {r s rs} : ScalarIdx rs r → ScalarIdx (s :: rs) r

def ScalarIdx.source {rows r} : ScalarIdx rows r → Idx (scalarCtx rows) r.ty
  | .here => .here
  | .there i => .there i.source

def ScalarIdx.model {rows r} : ScalarIdx rows r → Solidity.Idx (scalarModelCtx rows) (.val r.prim)
  | .here => .here
  | .there i => .there i.model

/-- Actual model lookup commutes with transport at the exact position. -/
theorem scalarToModel_get {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy}
    {rows : List ScalarRow} {r : ScalarRow} (i : ScalarIdx rows r)
    (vs : Source.Locals D (eraseCtx (scalarCtx rows))) :
    Solidity.TEnv.get i.model (scalarToModel (C := C) (H := H) rows vs) =
      r.toModel (vs.get i.source.erase) := by
  induction i with
  | here => cases vs; rfl
  | there i ih => cases vs with | cons v vs => exact ih vs

/-- Actual model update commutes with the intrinsic Source slot update. -/
theorem scalarToModel_set {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy}
    {rows : List ScalarRow} {r : ScalarRow} (i : ScalarIdx rows r)
    (v : Value D r.ty) (vs : Source.Locals D (eraseCtx (scalarCtx rows))) :
    scalarToModel (C := C) (H := H) rows (vs.set i.source.erase v) =
      Solidity.TEnv.set i.model (r.toModel v) (scalarToModel rows vs) := by
  induction i with
  | here => cases vs; rfl
  | there i ih =>
    cases vs with
    | cons w ws => exact congrArg (Prod.mk _) (ih v ws)

/-- Run actual carrier evaluation with model scalar locals. The remaining state
is still the complete Source state, not a claimed model-state correspondence. -/
def evalScalarCarrier {E : Source.Env} {C : Solidity.Contract} {H : Solidity.HTy}
    (rows : List ScalarRow) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    {τ : Ty} (e : Expr E (scalarCtx rows) τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Solidity.TEnv C H (scalarModelCtx rows) × Source.St E) :=
  let (result, (post, state)) :=
    (evalCarrier G F fuel e plan known).run (scalarOfModel rows initial.1, initial.2)
  (result, (scalarToModel (C := C) (H := H) rows post, state))

/-- Total complete-run transport, including every error and the actual final
Source state. No successful evaluation or metadata-range premise. -/
theorem evalScalarCarrier_fromSource {E : Source.Env} {C : Solidity.Contract}
    {H : Solidity.HTy} (rows : List ScalarRow) (G : Source.Glob E) (F : Source.Fr)
    (fuel : Nat) {τ : Ty} (e : Expr E (scalarCtx rows) τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (locals : Source.Locals E.layout (eraseCtx (scalarCtx rows))) (state : Source.St E) :
    evalScalarCarrier rows G F fuel e plan known
      (scalarToModel (C := C) (H := H) rows locals, state) =
      let (result, (post, state')) := (evalCarrier G F fuel e plan known).run (locals, state)
      (result, (scalarToModel (C := C) (H := H) rows post, state')) := by
  simp only [evalScalarCarrier, scalarOfModel_toModel]

/-- Explicit guard behavior, not an inferred raw-region or arithmetic mode.
Consumer dispatch must derive the policy at each actual check phase. -/
inductive GuardPolicy where
  | require | assert | panicData | assume

/-- Ordinary Source failures remain intact. Assumption rejection is neither
Source timeout nor revert, and does not fabricate a legacy refusal receipt. -/
inductive GuardFailure where
  | source (why : Source.Halt)
  | rejected (policy : GuardPolicy)

abbrev GuardM (E : Source.Env) (Γ : Source.RCtx) :=
  ExceptT GuardFailure (StateM (Source.Locals E.layout Γ × Source.St E))

/-- Transport an existing computation; this is not an expression admission rule. -/
def liftGuard {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (action : Source.EM E Γ α) : GuardM E Γ α :=
  ExceptT.mk fun initial =>
    let (result, post) := action.run initial
    (result.mapError GuardFailure.source, post)

/-- An operational check: evaluate once and keep every success/failure post-state. -/
def checkGuard {E : Source.Env} {Γ : Source.RCtx} (policy : GuardPolicy)
    (condition : Source.EM E Γ Bool) : GuardM E Γ Unit :=
  ExceptT.mk fun initial =>
    let (result, post) := condition.run initial
    (match result with
      | .error why => .error (.source why)
      | .ok true => .ok ()
      | .ok false => .error (.rejected policy), post)

/-- Extract the intrinsically Boolean value; there is no numeric truthiness cast. -/
def guardBool {D : Source.Layout} (v : Source.Val D .bool) : Bool := by
  cases v with
  | bool b => exact b
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual intrinsic condition evaluation, with no administrative fuel tick. -/
def evalGuard {E : Source.Env} {Γ : Ctx} (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Expr E Γ (.source .bool))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) : GuardM E (eraseCtx Γ) Unit :=
  checkGuard policy do
    let v ← Source.getV (← evalCarrier G F fuel e plan known)
    pure (guardBool v)

/-- Exact full run, without success, range or termination assumptions. -/
theorem checkGuard_run {E : Source.Env} {Γ : Source.RCtx} (policy : GuardPolicy)
    (condition : Source.EM E Γ Bool)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    (checkGuard policy condition).run initial =
      let (result, post) := condition.run initial
      (match result with
        | .error why => .error (.source why)
        | .ok true => .ok ()
        | .ok false => .error (.rejected policy), post) := rfl

/-- Explicit observation only for guard rejection. Ordinary Source stuck/timeout
are not silently mapped into target exhaustion or divergence. -/
def GuardPolicy.rejection : GuardPolicy → Solidity.THalt
  | .require => .revert
  | .assert => .panic
  | .panicData => .ofData (Solidity.Semantics.encodePanic 0x11)
  | .assume => .exhausted

/-- Actual intrinsic model statements; raw elaborator dispatch is downstream. -/
def GuardPolicy.target {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (policy : GuardPolicy) (condition : Solidity.Val C Γ .bool) : Solidity.Stmt C Γ Γ :=
  match policy with
  | .require => .require condition
  | .assert => .assert condition
  | .panicData => .ite condition .nil
      (.cons (.revertData [.bytes (Solidity.Semantics.encodePanic 0x11)]) .nil)
  | .assume => .ite condition .nil (.cons .assumeFalse .nil)

/-- Total behavior of the actual model guard, including condition errors.
No observation premise is added to an accepted-request contract. -/
theorem GuardPolicy.target_run {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (policy : GuardPolicy) (condition : Solidity.Val C Γ .bool) (state : Solidity.State C Γ) :
    (policy.target condition).runR state =
      match condition.evalT state with
      | .error why => .error why
      | .ok true => .ok ⟨state, List.prefix_refl _⟩
      | .ok false => .error policy.rejection := by
  rw [Solidity.Stmt.runR_eq]
  cases policy <;>
    simp only [GuardPolicy.target, Solidity.Stmt.runC, Solidity.TRun.require,
      Solidity.TRun.assert, Solidity.TRun.ite, Solidity.Prog.runC,
      Solidity.TRun.nil, Solidity.TRun.seq, Solidity.TRun.revertData]
  all_goals
    generalize h : condition.evalT state = result
    cases result with
    | error why => rfl
    | ok b => cases b <;> rfl

/-- Total two-level observation: ordinary Source errors remain outside the
model guard outcome instead of being assigned an invented target halt. -/
def observeGuard : Except GuardFailure Unit → Source.R (Solidity.TRes Unit)
  | .ok () => .ok (.ok ())
  | .error (.source why) => .error why
  | .error (.rejected policy) => .ok (.error policy.rejection)

theorem observeGuard_checkGuard {E : Source.Env} {Γ : Source.RCtx}
    (policy : GuardPolicy) (condition : Source.EM E Γ Bool)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    observeGuard ((checkGuard policy condition).run initial).1 =
      match (condition.run initial).1 with
      | .error why => .error why
      | .ok b => .ok (if b then .ok () else .error policy.rejection) := by
  rw [checkGuard_run]
  generalize h : condition.run initial = result
  rcases result with ⟨result, post⟩
  cases result with
  | error why => rfl
  | ok b => cases b <;> rfl

/-- The arithmetic payload is exactly the existing Source panic payload. -/
theorem guard_arithmetic_bytes :
    Source.panicData .arithmetic = Solidity.Semantics.encodePanic 0x11 := by decide

/-- Retraction is defined only for injected Source runs, not guard rejection. -/
def forgetGuard {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (result : Except GuardFailure α × (Source.Locals E.layout Γ × Source.St E)) :
    Option (Source.R α × (Source.Locals E.layout Γ × Source.St E)) :=
  match result with
  | (.ok value, post) => some (.ok value, post)
  | (.error (.source why), post) => some (.error why, post)
  | (.error (.rejected _), _) => none

theorem forgetGuard_liftGuard {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (action : Source.EM E Γ α) (initial : Source.Locals E.layout Γ × Source.St E) :
    forgetGuard ((liftGuard action).run initial) = some (action.run initial) := by
  change forgetGuard (let (result, post) := action.run initial;
    (result.mapError GuardFailure.source, post)) = some (action.run initial)
  generalize h : action.run initial = result
  rcases result with ⟨result, post⟩
  cases result <;> rfl

/-- Reverse positional lookup uses the actual model environment. -/
theorem scalarOfModel_get {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy}
    {rows : List ScalarRow} {r : ScalarRow} (i : ScalarIdx rows r)
    (vs : Solidity.TEnv C H (scalarModelCtx rows)) :
    (scalarOfModel (D := D) rows vs).get i.source.erase =
      r.ofModel (Solidity.TEnv.get i.model vs) := by
  induction i with
  | here => rfl
  | there i ih => exact ih vs.2

/-- A local guard retains the complete Source state in every policy outcome. -/
theorem evalGuard_local_run {E : Source.Env} {Γ : Ctx}
    (i : Idx Γ (.source .bool)) (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalGuard policy G F (n + 1) (.local i) plan known).run initial =
      (match guardBool (initial.1.get i.erase) with
        | true => .ok ()
        | false => .error (.rejected policy), initial) := by
  have localRun : (evalCarrier G F (n + 1) (.local i) plan known).run initial =
      (.ok (.val (initial.1.get i.erase)), initial) := by
    cases known <;> rfl
  unfold evalGuard
  rw [checkGuard_run]
  simp only [Source.Hoare.run_bind, localRun]
  change ((match (Except.ok (guardBool (initial.1.get i.erase)) : Source.R Bool) with
    | .error why => .error (.source why)
    | .ok true => .ok ()
    | .ok false => .error (.rejected policy) : Except GuardFailure Unit), initial) = _
  cases guardBool (initial.1.get i.erase) <;> rfl

/-- Actual Boolean-local condition correspondence, for every fuel and policy.
Only locals are transported here; no global model/Source state equivalence is claimed. -/
theorem evalGuard_local_model {E : Source.Env} {C : Solidity.Contract}
    {rows : List ScalarRow} {name : String} {bits : Nat} {shape : List (String × Nat)}
    (i : ScalarIdx rows ⟨name, .bool, bits, shape⟩)
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (model : Solidity.State C (scalarModelCtx rows)) (state : Source.St E) :
    observeGuard ((evalGuard policy G F fuel (.local i.source) plan known).run
      (scalarOfModel rows model.env, state)).1 =
      match fuel with
      | 0 => .error .timeout
      | _ + 1 => .ok (((policy.target (.simple (.local i.model))).runR model).map (fun _ => ())) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    rw [evalGuard_local_run, scalarOfModel_get, GuardPolicy.target_run]
    simp only [Solidity.Val.evalT, Solidity.Simple.evalT]
    generalize h : Solidity.TEnv.get i.model model.env = b
    cases b <;> rfl

/-- The actual model operator corresponding to each typed comparison family. -/
def Comparison.toModel : Comparison → Solidity.BinOp
  | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge | .eq => .eqB | .ne => .neB

theorem Comparison.model_accepts (op : Comparison) (t : Integer) :
    op.toModel.accepts t.prim = true := by
  cases t with | mk signed bits => cases signed <;> cases op <;> rfl

theorem Comparison.model_result (op : Comparison) (t : Integer) :
    op.toModel.ret t.prim = .bool := by cases op <;> rfl

/-- Actual model operation, with its intrinsic Boolean result transported. -/
def Comparison.evalModel (op : Comparison) (t : Integer) (a b : t.prim.Denote) : Option Bool :=
  cast (congrArg (fun p : Solidity.PrimTy => Option p.Denote) (op.model_result t))
    (op.toModel.evalT (op.model_accepts t) a b)

/-- Both actual endpoints return exactly the same Boolean for every carrier
value. Metadata widths impose no operand-range or spelling premise. -/
theorem comparison_agrees {D : Source.Layout} (op : Comparison) (t : Integer)
    (a b : Value D (.integer t)) :
    ∃ value : Bool, Source.cmpVal op.toSource a b = .ok value ∧
      op.evalModel t (toModel t a) (toModel t b) = some value := by
  cases a with
  | int x hx =>
    cases b with
    | int y hy =>
      cases t with
      | mk signed bits =>
        cases signed <;> cases op <;> refine ⟨_, rfl, ?_⟩ <;>
          first | rfl | exact congrArg some (decide_not (p := x = y)).symm
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Complete comparison evaluation: the real pair evaluator determines order,
fuel and child effects; errors retain its entire post-state. -/
theorem evalCarrier_compare_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : Comparison) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F (n + 1) (.compare op a b) plan known).run initial =
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (.error why, post)
      | .ok (.val x, .val y) =>
        ((Source.cmpVal op.toSource x y).map (fun v => Source.RVal.val (.bool v)), post) := by
  cases known <;>
    simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
      Source.STy.containsCalldata, Bool.false_eq_true, if_false]
  all_goals
    rw [Source.Hoare.run_bind]
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G F k a plan _) (fun k => evalCarrier G F k b plan _)).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hv, _⟩ := comparison_agrees op t x y
          simp only [Source.Hoare.run_bind]
          have readRun (z : Value E.layout (.integer t)) :
              (Source.getV (.val z) : Source.EM E (eraseCtx Γ) _).run post = (.ok z, post) := rfl
          simp only [readRun]
          have compareRun :
              (Source.EM.lift (Source.cmpVal op.toSource x y) :
                Source.EM E (eraseCtx Γ) Bool).run post = (.ok v, post) := by rw [hv]; rfl
          rw [compareRun, hv]
          rfl

/-- Complete actual expression-to-model-operator bridge. Child failures and
post-states are retained; successful comparison is derived, never assumed. -/
theorem evalCarrier_compare_model {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : Comparison) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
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
            (.ok (.val (.bool value)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    dsimp only
    have run := evalCarrier_compare_run op G F n a b plan known initial
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hv, hm⟩ := comparison_agrees op t x y
          exact ⟨v, hm, by simpa only [hv] using run⟩

/-- The comparison family also constructs an actual intrinsically typed model expression. -/
def Comparison.modelExpr {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (op : Comparison) (t : Integer) (a b : Solidity.Val C Γ t.prim) : Solidity.Val C Γ .bool :=
  .binop op.toModel (op.model_accepts t) (op.model_result t) a b

/-- Actual model expression evaluation, including either operand's error.
This does not assert correspondence of arbitrary Source/model operand effects. -/
theorem Comparison.modelExpr_run {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (op : Comparison) (t : Integer) (a b : Solidity.Val C Γ t.prim)
    (state : Solidity.State C Γ) :
    (op.modelExpr t a b).evalT state = (do
      let x ← a.evalT state
      let y ← b.evalT state
      Solidity.TRes.ofOpt (op.evalModel t x y)) := by
  cases op <;> rfl

/-- Metadata range test on an existing full carrier, with Nat subtraction at
signed width zero. This never narrows or replaces the input value. -/
def Integer.fits {D : Source.Layout} (t : Integer) (v : Value D (.integer t)) : Bool := by
  cases v with
  | int n _ => exact decide (Source.bitsLo t.signed t.bits ≤ n ∧ n ≤ Source.bitsHi t.signed t.bits)
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Unsigned callers already have the lower bound intrinsically; the metadata
check is exactly the upper-bound comparison, without a new input premise. -/
theorem Integer.fits_unsigned {D : Source.Layout} (bits : Nat) (n : Int)
    (range : (Integer.carrier ⟨false, bits⟩).lo ≤ n ∧ n ≤ (Integer.carrier ⟨false, bits⟩).hi) :
    Integer.fits (D := D) ⟨false, bits⟩ (.int n range) =
      decide (n ≤ Source.bitsHi false bits) := by
  have lower : (0 : Int) ≤ n := range.1
  simp only [Integer.fits, Source.bitsLo, Bool.false_eq_true, if_false, lower, true_and]

/-- Existing byte-aligned Source values fit their retained metadata after the
proved widening. This is derived from their constructors, not a caller restriction. -/
theorem legacyInteger_fits {D : Source.Layout} {t : Source.IntTy}
    (v : Source.Val D (.int t)) : (Integer.ofSource t).fits (legacyInteger v) = true := by
  cases v with
  | int n h =>
      change decide (Source.bitsLo t.signed t.bits ≤ n ∧ n ≤ Source.bitsHi t.signed t.bits) = true
      exact decide_eq_true h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- A guard-phase operation only. Widths at least 256 generate no guard and
therefore do not evaluate its expression; capture/write placement is downstream. -/
def evalWidthGuard {E : Source.Env} {Γ : Ctx} {t : Integer} (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) : GuardM E (eraseCtx Γ) Unit :=
  if 256 ≤ t.bits then pure () else
    checkGuard policy do
      let v ← Source.getV (← evalCarrier G F fuel e plan known)
      pure (t.fits v)

/-- Exact whole-run metadata check, with every native expression failure and
complete post-state retained. Width validity and successful evaluation are not premises. -/
theorem evalWidthGuard_run {E : Source.Env} {Γ : Ctx} {t : Integer} (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalWidthGuard policy G F fuel e plan known).run initial =
      if 256 ≤ t.bits then (.ok (), initial) else
        let (result, post) := (evalCarrier G F fuel e plan known).run initial
        match result with
        | .error why => (.error (.source why), post)
        | .ok (.val value) =>
          (if t.fits value then .ok () else .error (.rejected policy), post) := by
  unfold evalWidthGuard
  split
  · rfl
  · rw [checkGuard_run]
    simp only [Source.Hoare.run_bind]
    generalize h : (evalCarrier G F fuel e plan known).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok value => cases value with
      | val value =>
        have readRun : (Source.getV (.val value) : Source.EM E (eraseCtx Γ) _).run post =
            (.ok value, post) := rfl
        simp only [readRun]
        change ((match (Except.ok (t.fits value) : Source.R Bool) with
          | .error why => .error (.source why)
          | .ok true => .ok ()
          | .ok false => .error (.rejected policy) : Except GuardFailure Unit), post) = _
        cases t.fits value <;> rfl

/-- A captured integer local is read without effects; all fuel cases and the
no-guard branch retain the entire input state. -/
theorem evalWidthGuard_local_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (i : Idx Γ (.integer t)) (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalWidthGuard policy G F fuel (.local i) plan known).run initial =
      (if 256 ≤ t.bits then .ok () else
        match fuel with
        | 0 => .error (.source .timeout)
        | _ + 1 => if t.fits (initial.1.get i.erase) then .ok ()
          else .error (.rejected policy), initial) := by
  rw [evalWidthGuard_run]
  split
  · rfl
  · cases fuel with
    | zero => rfl
    | succ n =>
      have localRun : (evalCarrier G F (n + 1) (.local i) plan known).run initial =
          (.ok (.val (initial.1.get i.erase)), initial) := by
        cases known <;> rfl
      rw [localRun]

/-- Explicit post-write check sequence. This does not select raw mode dispatch
or equate its two fuel supplies with an elaborator execution horizon. -/
def evalAssignGuard {E : Source.Env} {Γ : Ctx} {t : Integer}
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr)
    (assignFuel guardFuel : Nat) (i : Idx Γ (.integer t)) (rhs : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) : GuardM E (eraseCtx Γ) Unit := do
  let _ ← liftGuard (evalCarrier G F assignFuel (.assign i rhs) plan known)
  evalWidthGuard policy G F guardFuel (.local i) plan known

/-- The guarded endpoint uses the same state-preserving exception bind. -/
theorem GuardM.run_bind {E : Source.Env} {Γ : Source.RCtx} {α β : Type}
    (m : GuardM E Γ α) (k : α → GuardM E Γ β)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    (m >>= k).run initial = match m.run initial with
      | (.ok a, post) => (k a).run post
      | (.error why, post) => (.error why, post) := by
  rw [ExceptT.run_bind]
  show StateT.bind (ExceptT.run m) _ initial = _
  simp only [StateT.bind]
  rcases ExceptT.run m initial with ⟨result, post⟩
  cases result <;> rfl

theorem liftGuard_run {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (action : Source.EM E Γ α) (initial : Source.Locals E.layout Γ × Source.St E) :
    (liftGuard action).run initial =
      let (result, post) := action.run initial
      (result.mapError GuardFailure.source, post) := rfl

/-- Sequence observation at every assignment and guard fuel, including an
assignment that fails after child effects. No successful-run premise. -/
theorem evalAssignGuard_sequence_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr)
    (assignFuel guardFuel : Nat) (i : Idx Γ (.integer t)) (rhs : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalAssignGuard policy G F assignFuel guardFuel i rhs plan known).run initial =
      let (result, post) := (evalCarrier G F assignFuel (.assign i rhs) plan known).run initial
      match result with
      | .error why => (.error (.source why), post)
      | .ok _ =>
        (if 256 ≤ t.bits then .ok () else
          match guardFuel with
          | 0 => .error (.source .timeout)
          | _ + 1 => if t.fits (post.1.get i.erase) then .ok ()
            else .error (.rejected policy), post) := by
  unfold evalAssignGuard
  rw [GuardM.run_bind, liftGuard_run]
  generalize h : (evalCarrier G F assignFuel (.assign i rhs) plan known).run initial = result
  rcases result with ⟨result, post⟩
  cases result with
  | error why => rfl
  | ok value => exact evalWidthGuard_local_run i policy G F guardFuel plan known post

/-- Complete post-write sequence law for any RHS, including its effects and
failures. A rejected or timed-out guard keeps the actual successful assignment. -/
theorem evalAssignGuard_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr)
    (n guardFuel : Nat) (i : Idx Γ (.integer t)) (rhs : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalAssignGuard policy G F (n + 2) guardFuel i rhs plan known).run initial =
      let (result, (locals, state)) := (evalCarrier G F (n + 1) rhs plan known).run initial
      match result with
      | .error why => (.error (.source why), (locals, state))
      | .ok (.val v) =>
        (if 256 ≤ t.bits then .ok () else
          match guardFuel with
          | 0 => .error (.source .timeout)
          | _ + 1 => if t.fits ((locals.set i.erase v).get i.erase) then .ok ()
            else .error (.rejected policy), (locals.set i.erase v, state)) := by
  unfold evalAssignGuard
  rw [GuardM.run_bind]
  rw [liftGuard_run, evalCarrier_assign_integer_run]
  generalize h : (evalCarrier G F (n + 1) rhs plan known).run initial = result
  rcases result with ⟨result, locals, state⟩
  cases result with
  | error why => rfl
  | ok value => cases value with
    | val v => exact evalWidthGuard_local_run i policy G F guardFuel plan known _

/-- Actual model range conversion and checked Source carrier conversion agree,
including the exact arithmetic panic. Metadata never restricts the operands. -/
theorem intRes_model {D : Source.Layout} (t : Integer) (n : Int) :
    Source.intRes (D := D) t.carrier true n =
      match t.prim.ofInt? n with
      | some v => .ok (ofModel t v)
      | none => .error (.revert (Source.panicData .arithmetic)) := by
  by_cases h : t.carrier.lo ≤ n ∧ n ≤ t.carrier.hi
  · have hm := (carrier_range_iff t n).mpr h
    have conversion : t.prim.ofInt? n = some (toModel (D := D) t (.int n h)) := by
      cases t with
      | mk signed bits => cases signed <;> exact dif_pos hm
    rw [conversion]
    simp only [Source.intRes, dif_pos h]
    exact congrArg Except.ok (ofModel_toModel t (.int n h)).symm
  · have hm : ¬ t.prim.inRange n = true := fun hr => h ((carrier_range_iff t n).mp hr)
    have conversion : t.prim.ofInt? n = none := by
      cases t with
      | mk signed bits => cases signed <;> exact dif_neg hm
    rw [conversion]
    simp only [Source.intRes, dif_neg h, if_true]
    rfl

/-- Checked native arithmetic family; this does not select ambient raw mode. -/
inductive CheckedArithmetic where
  | add | sub | mul | div | mod
  deriving DecidableEq

def CheckedArithmetic.toInteger : CheckedArithmetic → IntegerOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod

def CheckedArithmetic.toModel : CheckedArithmetic → Solidity.BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod

theorem CheckedArithmetic.model_accepts (op : CheckedArithmetic) (t : Integer) :
    op.toModel.accepts t.prim = true := by
  cases t with | mk signed bits => cases signed <;> cases op <;> rfl

theorem CheckedArithmetic.model_result (op : CheckedArithmetic) (t : Integer) :
    op.toModel.ret t.prim = t.prim := by cases op <;> rfl

def CheckedArithmetic.evalModel (op : CheckedArithmetic) (t : Integer)
    (a b : t.prim.Denote) : Option t.prim.Denote :=
  cast (congrArg (fun p : Solidity.PrimTy => Option p.Denote) (op.model_result t))
    (op.toModel.evalT (op.model_accepts t) a b)

/-- Expose the actual model arithmetic before its range conversion. -/
theorem CheckedArithmetic.evalModel_int {D : Source.Layout} (op : CheckedArithmetic)
    (t : Integer) (x y : Int)
    (hx : t.carrier.lo ≤ x ∧ x ≤ t.carrier.hi)
    (hy : t.carrier.lo ≤ y ∧ y ≤ t.carrier.hi) :
    op.evalModel t (ModelWidthV2.toModel (D := D) t (.int x hx)) (ModelWidthV2.toModel (D := D) t (.int y hy)) =
      (op.toModel.arithInt x y).bind t.prim.ofInt? := by
  cases t with | mk signed bits => cases signed <;> cases op <;> rfl

/-- The extra observation needed because the core operator's Option erases
which panic occurred. Only failed checked operations use this classifier. -/
def CheckedArithmetic.failure {D : Source.Layout} {t : Integer}
    (op : CheckedArithmetic) (b : Value D (.integer t)) : Source.Halt :=
  match op with
  | .div | .mod => .revert (Source.panicData (if b.key = some 0 then .divZero else .arithmetic))
  | .add | .sub | .mul => .revert (Source.panicData .arithmetic)

/-- Exact checked operation correspondence: every success and both failure
kinds, for every full carrier value and arbitrary metadata width. -/
theorem checkedArithmetic_agrees {D : Source.Layout} (op : CheckedArithmetic) (t : Integer)
    (a b : Value D (.integer t)) :
    Source.binVal true op.toInteger.toSource a b =
      match op.evalModel t (toModel t a) (toModel t b) with
      | some v => .ok (ofModel t v)
      | none => .error (op.failure b) := by
  cases a with
  | int x hx =>
    cases b with
    | int y hy =>
      change Source.intBin t.carrier true op.toInteger.toSource x y = _
      rw [CheckedArithmetic.evalModel_int]
      cases op
      all_goals
        first
        | exact intRes_model _ _
        | by_cases zero : y = 0
          · subst y; rfl
          · dsimp only [Source.intBin, CheckedArithmetic.toInteger, IntegerOp.toSource,
              CheckedArithmetic.toModel, Solidity.BinOp.arithInt,
              CheckedArithmetic.failure, Source.Val.key]
            simp only [zero, if_false, Option.some.injEq, Option.bind_some]
            exact intRes_model _ _
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual binary evaluation retains the pair evaluator's order, fuel, errors
and complete state, then applies the native Source operator exactly once. -/
theorem evalCarrier_binary_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : IntegerOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F (n + 1) (.binary op a b) plan known).run initial =
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (.error why, post)
      | .ok (.val x, .val y) =>
        ((Source.binVal F.checked op.toSource x y).map Source.RVal.val, post) := by
  cases known <;>
    simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
      Source.STy.containsCalldata, Bool.false_eq_true, if_false]
  all_goals
    rw [Source.Hoare.run_bind]
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G F k a plan _) (fun k => evalCarrier G F k b plan _)).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          simp only [Source.Hoare.run_bind]
          have readRun (z : Value E.layout (.integer t)) :
              (Source.getV (.val z) : Source.EM E (eraseCtx Γ) _).run post = (.ok z, post) := rfl
          simp only [readRun]
          have liftRun : (Source.EM.lift (Source.binVal F.checked op.toSource x y) :
              Source.EM E (eraseCtx Γ) _).run post =
              (Source.binVal F.checked op.toSource x y, post) := by
            cases Source.binVal F.checked op.toSource x y <;> rfl
          rw [liftRun]
          cases Source.binVal F.checked op.toSource x y <;> rfl

/-- Full checked arithmetic run related to actual model operators. Child
executions remain the actual Source computations; this is not a two-program
simulation or a derivation of the caller's ambient mode. -/
theorem evalCarrier_checkedArithmetic_model {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : CheckedArithmetic) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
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
            | none => .error (op.failure y), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    rw [evalCarrier_binary_run]
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G { F with checked := true } k a plan known)
      (fun k => evalCarrier G { F with checked := true } k b plan known)).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          simp only []
          rw [checkedArithmetic_agrees]
          cases op.evalModel t (toModel t x) (toModel t y) <;> rfl

/-- Unchecked unsigned carrier conversion always succeeds and agrees with
actual model range conversion after modulo 2^256, for every integer input. -/
theorem intRes_unsigned_wrapping {D : Source.Layout} (bits : Nat) (n : Int) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      Solidity.PrimTy.uint.ofInt? (n % Solidity.Semantics.uintBound) = some v ∧
      Source.intRes (D := D) (Integer.carrier ⟨false, bits⟩) false n =
        .ok (ofModel ⟨false, bits⟩ v) := by
  let t : Integer := ⟨false, bits⟩
  let w : Value D (.integer t) := .int (t.carrier.wrap n) (t.carrier.wrap_mem n)
  have wrapEq : t.carrier.wrap n = n % Solidity.Semantics.uintBound := rfl
  have range := (carrier_range_iff t (t.carrier.wrap n)).mpr (t.carrier.wrap_mem n)
  have conversion : Solidity.PrimTy.uint.ofInt? (n % Solidity.Semantics.uintBound) =
      some (toModel t w) := by
    rw [← wrapEq]
    exact dif_pos range
  have run : Source.intRes (D := D) t.carrier false n = .ok w := by
    unfold Source.intRes
    split
    · rename_i h
      have hm := (carrier_range_iff t n).mpr h
      have bounds : 0 ≤ n ∧ n < Solidity.Semantics.uintBound := of_decide_eq_true hm
      have eq := Int.emod_eq_of_lt bounds.1 bounds.2
      have fixed : t.carrier.wrap n = n := wrapEq.trans eq
      simp only [w, fixed]
      rfl
    · rfl
  refine ⟨toModel t w, conversion, ?_⟩
  rw [run, ofModel_toModel]

/-- The unsigned wrapping family, not a selection of raw unchecked scope. -/
inductive WrappingArithmetic where
  | add | sub | mul

def WrappingArithmetic.toInteger : WrappingArithmetic → IntegerOp
  | .add => .add | .sub => .sub | .mul => .mul

def WrappingArithmetic.toModel : WrappingArithmetic → Solidity.BinOp
  | .add => .addW | .sub => .subW | .mul => .mulW

theorem WrappingArithmetic.model_accepts (op : WrappingArithmetic) :
    op.toModel.accepts .uint = true := by cases op <;> rfl

theorem WrappingArithmetic.model_result (op : WrappingArithmetic) :
    op.toModel.ret .uint = .uint := by cases op <;> rfl

def WrappingArithmetic.evalModel (op : WrappingArithmetic)
    (a b : Solidity.PrimTy.uint.Denote) : Option Solidity.PrimTy.uint.Denote :=
  cast (congrArg (fun p : Solidity.PrimTy => Option p.Denote) op.model_result)
    (op.toModel.evalT op.model_accepts a b)

/-- Actual model wrapping operations and Source unchecked unsigned operations
both succeed with the same full carrier. No metadata range restriction. -/
theorem unsignedWrapping_agrees {D : Source.Layout} (op : WrappingArithmetic) (bits : Nat)
    (a b : Value D (.integer ⟨false, bits⟩)) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      op.evalModel (toModel ⟨false, bits⟩ a) (toModel ⟨false, bits⟩ b) = some v ∧
      Source.binVal false op.toInteger.toSource a b = .ok (ofModel ⟨false, bits⟩ v) := by
  cases a with
  | int x hx =>
    cases b with
    | int y hy =>
      cases op <;> exact intRes_unsigned_wrapping bits _
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual unchecked unsigned expression runs, including every fuel and
child failure. Successful children yield a total actual model wrapping result;
raw scope selection, narrow wrapping and child translation are not asserted. -/
theorem evalCarrier_unsignedWrapping_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (op : WrappingArithmetic) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer ⟨false, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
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
            plan known).run initial = (.ok (.val (ofModel ⟨false, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_binary_run op.toInteger G { F with checked := false }
      n a b plan known initial
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G { F with checked := false } k a plan known)
      (fun k => evalCarrier G { F with checked := false } k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hm, hs⟩ := unsignedWrapping_agrees op bits x y
          refine ⟨v, hm, ?_⟩
          simpa only [hs] using run

/-- Actual explicit Source integer cast at a full carrier, retaining metadata. -/
def carrierSignValue {D : Source.Layout} {t : Integer} (signed : Bool)
    (v : Value D (.integer t)) : Value D (.integer ⟨signed, t.bits⟩) := by
  cases v with
  | int n _ =>
    exact .int ((Integer.carrier ⟨signed, t.bits⟩).wrap n)
      ((Integer.carrier ⟨signed, t.bits⟩).wrap_mem n)
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Numeric observation of the actual sign cast, independent of proof fields. -/
theorem carrierSignValue_key {D : Source.Layout} {t : Integer} (signed : Bool)
    (v : Value D (.integer t)) :
    (carrierSignValue signed v).key = v.key.map (Integer.carrier ⟨signed, t.bits⟩).wrap := by
  cases v with
  | int n h => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

theorem carrierSignValue_explicit {D : Source.Layout} {t : Integer} (signed : Bool)
    (v : Value D (.integer t)) :
    Source.convExplicitVal (.int (Integer.carrier ⟨signed, t.bits⟩)) v =
      .ok (carrierSignValue signed v) := by
  cases v with
  | int n h => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- The signed interpretation of an unsigned carrier is exactly two's complement. -/
theorem signedCarrier_wrap (bits : Nat) (x : Int)
    (hx : 0 ≤ x ∧ x < Solidity.Semantics.uintBound) :
    (Integer.carrier ⟨true, bits⟩).wrap x =
      (if x < Solidity.Semantics.intBound then x else x - Solidity.Semantics.uintBound) := by
  unfold Solidity.Semantics.uintBound at hx
  simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits, Source.bitsHi,
    true_and, if_true]
  rw [Int.emod_eq_of_lt hx.1 hx.2]
  unfold Solidity.Semantics.intBound Solidity.Semantics.uintBound
  split <;> split <;> omega

/-- Actual model toInt and Source full-carrier explicit cast agree totally. -/
theorem carrierSign_toInt {D : Source.Layout} (bits : Nat)
    (v : Value D (.integer ⟨false, bits⟩)) :
    Solidity.UnOp.evalT .toInt rfl (toModel ⟨false, bits⟩ v) =
      some (toModel ⟨true, bits⟩ (carrierSignValue true v)) := by
  cases v with
  | int n h =>
    have hr := (carrier_range_iff ⟨false, bits⟩ n).mpr h
    have bounds : 0 ≤ n ∧ n < Solidity.Semantics.uintBound := of_decide_eq_true hr
    have outRange := (carrier_range_iff ⟨true, bits⟩ _).mpr
      ((Integer.carrier ⟨true, bits⟩).wrap_mem n)
    change Solidity.PrimTy.int.ofInt?
        (if n < Solidity.Semantics.intBound then n else n - Solidity.Semantics.uintBound) =
      some ⟨(Integer.carrier ⟨true, bits⟩).wrap n, outRange⟩
    rw [← signedCarrier_wrap bits n bounds]
    exact dif_pos outRange
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual model toUint and Source full-carrier explicit cast agree totally. -/
theorem carrierSign_toUint {D : Source.Layout} (bits : Nat)
    (v : Value D (.integer ⟨true, bits⟩)) :
    Solidity.UnOp.evalT .toUint rfl (toModel ⟨true, bits⟩ v) =
      some (toModel ⟨false, bits⟩ (carrierSignValue false v)) := by
  cases v with
  | int n h =>
    have outRange := (carrier_range_iff ⟨false, bits⟩ _).mpr
      ((Integer.carrier ⟨false, bits⟩).wrap_mem n)
    change Solidity.PrimTy.uint.ofInt? (n % Solidity.Semantics.uintBound) =
      some ⟨n % Solidity.Semantics.uintBound, outRange⟩
    exact dif_pos outRange
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Complete intrinsic carrier-sign cast execution: one constructor fuel tick,
then the actual child and explicit Source conversion, with no second evaluation. -/
theorem evalCarrier_sign_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (signed : Bool) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.carrierSign signed a) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (evalCarrier G F n a plan known).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val v) => (.ok (.val (carrierSignValue signed v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    cases known <;>
      simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
        Source.STy.containsCalldata, Bool.false_eq_true, if_false]
    all_goals
      rw [Source.Hoare.run_bind]
      generalize h : (evalCarrier G F n a plan _).run initial = result
      rcases result with ⟨result, post⟩
      cases result with
      | error why => rfl
      | ok value => cases value with
        | val v =>
          simp only [Source.Hoare.run_bind]
          have readRun : (Source.getV (.val v) : Source.EM E (eraseCtx Γ) _).run post =
              (.ok v, post) := rfl
          simp only [readRun]
          have castRun : (Source.EM.lift (Source.convExplicitVal
              (.int (Integer.carrier ⟨signed, t.bits⟩)) v) : Source.EM E (eraseCtx Γ) _).run post =
              (.ok (carrierSignValue signed v), post) := by
            rw [carrierSignValue_explicit]
            rfl
          rw [castRun]
          rfl

/-- Actual intrinsically typed model sign cast, including the child's own failure.
This does not identify arbitrary Source/model child executions or global states. -/
theorem carrierSign_toInt_modelRun {D : Source.Layout} {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (bits : Nat) (a : Solidity.Val C Γ .uint) (state : Solidity.State C Γ) :
    (Solidity.Val.unop .toInt rfl rfl a).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok v => .ok (toModel ⟨true, bits⟩
          (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ v))) := by
  rw [Solidity.Val.evalT]
  generalize h : a.evalT state = result
  cases result with
  | error why => rfl
  | ok v =>
    have cast := carrierSign_toInt bits (ofModel (D := D) ⟨false, bits⟩ v)
    rw [toModel_ofModel] at cast
    change Solidity.TRes.ofOpt (Solidity.UnOp.evalT .toInt rfl v) = _
    rw [cast]
    rfl

theorem carrierSign_toUint_modelRun {D : Source.Layout} {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (bits : Nat) (a : Solidity.Val C Γ .int) (state : Solidity.State C Γ) :
    (Solidity.Val.unop .toUint rfl rfl a).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok v => .ok (toModel ⟨false, bits⟩
          (carrierSignValue false (ofModel (D := D) ⟨true, bits⟩ v))) := by
  rw [Solidity.Val.evalT]
  generalize h : a.evalT state = result
  cases result with
  | error why => rfl
  | ok v =>
    have cast := carrierSign_toUint bits (ofModel (D := D) ⟨true, bits⟩ v)
    rw [toModel_ofModel] at cast
    change Solidity.TRes.ofOpt (Solidity.UnOp.evalT .toUint rfl v) = _
    rw [cast]
    rfl

end Solidity.Source.ModelWidthV2
