import Solidity.Source.ModelWidthV2
import Solidity.Source.Machine

/-!
Review prototype, not a frozen consumer interface.

Indices retain the new type, including width metadata. Erased Source indices
alone would allow a uint7 local to be relabelled uint8. Legacy expressions
are embedded only in wholly legacy contexts: arbitrary effectful Source
expressions over erased model contexts would bypass the new typing boundary.
Carrier evaluation lives in Evaluation; producer coverage and model-mode
compatibility remain separate obligations.
-/
namespace Solidity.Source.ModelWidthV2

abbrev Ctx := List Ty

def eraseCtx (Γ : Ctx) : Source.RCtx := Γ.map Ty.erase

/-- The selected slot retains its exact model type, before erasure. -/
inductive Idx : Ctx → Ty → Type where
  | here {Γ : Ctx} {τ : Ty} : Idx (τ :: Γ) τ
  | there {Γ : Ctx} {σ τ : Ty} : Idx Γ τ → Idx (σ :: Γ) τ

/-- Erasure is one-way; no inverse from an erased index is supplied. -/
def Idx.erase {Γ : Ctx} {τ : Ty} : Idx Γ τ → Source.Idx (eraseCtx Γ) τ.erase
  | .here => .here
  | .there i => .there i.erase

/-- An order-preserving selection of exactly typed slots. Erased type equality
cannot be used to select a model-width slot as a legacy slot. -/
inductive Embedding : Ctx → Ctx → Type where
  | nil : Embedding [] []
  | keep {Γ Δ : Ctx} {τ : Ty} : Embedding Γ Δ → Embedding (τ :: Γ) (τ :: Δ)
  | skip {Γ Δ : Ctx} {τ : Ty} : Embedding Γ Δ → Embedding Γ (τ :: Δ)

/-- Intrinsic review prototype with explicit legacy integer embedding.
The context index prevents legacy effects from accessing model-width slots
through a width-forgetting cast. Model assignments use the exact new index. -/
inductive Expr (E : Source.Env) : Ctx → Ty → Type where
  | legacy {Γ : Source.RCtx} {τ : Source.STy} (e : Source.RExpr E Γ τ) :
      Expr E (Γ.map Ty.source) (.source τ)
  /-- Exact-type context selection; no inverse from erased types is admitted. -/
  | embed {Γ Δ : Ctx} {τ : Ty} (selection : Embedding Γ Δ)
      (e : Expr E Γ τ) : Expr E Δ τ
  | local {Γ : Ctx} {τ : Ty} (i : Idx Γ τ) : Expr E Γ τ
  | integer {Γ : Ctx} {t : Integer} (v : Value E.layout (.integer t)) :
      Expr E Γ (.integer t)
  | fromSourceInteger {Γ : Ctx} {t : Source.IntTy}
      (e : Expr E Γ (.source (.int t))) :
      Expr E Γ (.integer (Integer.ofSource t))
  | binary {Γ : Ctx} {t : Integer} (op : IntegerOp)
      (a b : Expr E Γ (.integer t)) : Expr E Γ (.integer t)
  | boolean {Γ : Ctx} (b : Bool) : Expr E Γ (.source .bool)
  | compare {Γ : Ctx} {t : Integer} (op : Comparison)
      (a b : Expr E Γ (.integer t)) : Expr E Γ (.source .bool)
  | logical {Γ : Ctx} (op : Logical)
      (a b : Expr E Γ (.source .bool)) : Expr E Γ (.source .bool)
  | shift {Γ : Ctx} {t : Integer} {σ : Ty} (op : Shift)
      (a : Expr E Γ (.integer t)) (b : Expr E Γ σ)
      (amount : σ.erase.isAmount = true) : Expr E Γ (.integer t)
  | power {Γ : Ctx} {t : Integer} {σ : Ty}
      (a : Expr E Γ (.integer t)) (b : Expr E Γ σ)
      (amount : σ.erase.isAmount = true) : Expr E Γ (.integer t)
  | unary {Γ : Ctx} {t : Integer} (op : IntegerUnary)
      (a : Expr E Γ (.integer t)) : Expr E Γ (.integer t)
  /-- Full-carrier sign conversion; metadata width is retained, not narrowed. -/
  | carrierSign {Γ : Ctx} {t : Integer} (signed : Bool)
      (a : Expr E Γ (.integer t)) : Expr E Γ (.integer ⟨signed, t.bits⟩)
  | assign {Γ : Ctx} {τ : Ty} (i : Idx Γ τ) (e : Expr E Γ τ) : Expr E Γ τ

/-- Actual intrinsic Source typing enters through its existing resolver.
Evaluation and state transport for this embedding remain separate obligations. -/
def liftTyped {C : Source.Ctx} {e : Source.Syn .expr} {τ : Source.STy}
    (d : Source.Typed C e τ) : Expr C.env (C.tys.map Ty.source) (.source τ) :=
  .legacy d.toR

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

/-- Reverse positional lookup uses the actual model environment. -/
theorem scalarOfModel_get {D : Source.Layout} {C : Solidity.Contract} {H : Solidity.HTy}
    {rows : List ScalarRow} {r : ScalarRow} (i : ScalarIdx rows r)
    (vs : Solidity.TEnv C H (scalarModelCtx rows)) :
    (scalarOfModel (D := D) rows vs).get i.source.erase =
      r.ofModel (Solidity.TEnv.get i.model vs) := by
  induction i with
  | here => rfl
  | there i ih => exact ih vs.2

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

/-- Signed XOR through actual full-carrier model casts and unsigned XOR.
This does not select a raw elaborator mode or perform metadata narrowing. -/
def signedXorModel (a b : Solidity.PrimTy.int.Denote) : Option Solidity.PrimTy.int.Denote := do
  let x ← Solidity.UnOp.evalT .toUint rfl a
  let y ← Solidity.UnOp.evalT .toUint rfl b
  let z ← Bitwise.evalModel .xor x y
  Solidity.UnOp.evalT .toInt rfl z

/-- Interpreting a reduced unsigned word as signed ignores a repeated unsigned
reduction. This arithmetic identity holds without a carrier-range premise. -/
theorem signedUnsigned_wrap (bits : Nat) (x : Int) :
    (Integer.carrier ⟨true, bits⟩).wrap ((Integer.carrier ⟨false, bits⟩).wrap x) =
      (Integer.carrier ⟨true, bits⟩).wrap x := by
  simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits,
    Bool.false_eq_true, false_and, if_false, Int.emod_emod]

/-- Actual model cast/XOR/cast succeeds and agrees with native signed Source
XOR for every metadata width, intrinsic carrier pair and checkedness. -/
theorem signedXor_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a b : Value D (.integer ⟨true, bits⟩)) :
    ∃ v : Solidity.PrimTy.int.Denote,
      signedXorModel (toModel ⟨true, bits⟩ a) (toModel ⟨true, bits⟩ b) = some v ∧
      Source.binVal checked .bitXor a b = .ok (ofModel ⟨true, bits⟩ v) := by
  obtain ⟨w, hw, hs⟩ := unsignedBitwise_agrees .xor bits checked
    (carrierSignValue false a) (carrierSignValue false b)
  refine ⟨toModel ⟨true, bits⟩ (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ w)), ?_, ?_⟩
  · unfold signedXorModel
    rw [carrierSign_toUint bits a]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [carrierSign_toUint bits b]
    simp only [Option.bind_some]
    rw [hw]
    simp only [Option.bind_some]
    have h := carrierSign_toInt (D := D) bits (ofModel ⟨false, bits⟩ w)
    rw [toModel_ofModel] at h
    exact h
  · rw [ofModel_toModel]
    cases a with
    | int x hx =>
      cases b with
      | int y hy =>
        change Except.ok (Source.intWrap (Integer.carrier ⟨false, bits⟩)
          (Source.Int.bitXor ((Integer.carrier ⟨false, bits⟩).wrap x)
            ((Integer.carrier ⟨false, bits⟩).wrap y))) =
              Except.ok (ofModel ⟨false, bits⟩ w) at hs
        have value := Except.ok.inj hs
        rw [← value]
        change Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩) (Source.Int.bitXor x y)) =
          Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩)
            ((Integer.carrier ⟨false, bits⟩).wrap
              (Source.Int.bitXor ((Integer.carrier ⟨false, bits⟩).wrap x)
                ((Integer.carrier ⟨false, bits⟩).wrap y))))
        simp only [Source.intWrap, signedUnsigned_wrap, signedXor_word]
      | memRef h _ => cases h
      | storRef h _ => cases h
      | cdRef h _ _ => cases h
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h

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

end Solidity.Source.ModelWidthV2
