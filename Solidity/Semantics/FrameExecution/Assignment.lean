import Solidity.Semantics.Run

/-! First additive frame-execution checkpoint. This is a typed assignment step,
not a framed interpreter or a Source/compiler simulation theorem. -/
namespace Solidity.FrameExecution

variable {C : Contract} {Γ : Ctx} {T : Ty}

/-- Evaluate the actual RHS, then resolve the actual location. An inherited
static frame refuses the reached storage write, even if it would be a no-op.
Ordinary execution delegates literally to the existing typed assignment. -/
def assign (mode : CallMode) (l : Loc C Γ T) (r : Src C Γ T) : TStep C Γ Γ :=
  match mode with
  | .call => TRun.assign l r
  | .static => fun σ => do
      let _ ← r.valueT σ
      let _ ← l.resolveT σ
      .error .revert

/-- Ordinary assignment has the complete existing result, including halts. -/
theorem assign_call (l : Loc C Γ T) (r : Src C Γ T) :
    assign .call l r = TRun.assign l r := rfl

/-- Static refusal preserves either operand failure, in RHS-before-location order. -/
theorem assign_static (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    assign .static l r σ =
      (match r.valueT σ with
      | .error e => .error e
      | .ok _ => match l.resolveT σ with
        | .error e => .error e
        | .ok _ => .error .revert) := by
  cases rhs : r.valueT σ <;> cases loc : l.resolveT σ <;>
    simp only [assign, rhs, loc, Bind.bind, Except.bind]

/-- An attempted storage write is refused after both operands succeed. -/
theorem assign_static_reached (l : Loc C Γ T) (r : Src C Γ T)
    (σ : State C Γ) (v ref) (rhs : r.valueT σ = .ok v)
    (location : l.resolveT σ = .ok ref) :
    assign .static l r σ = .error .revert := by
  rw [assign_static, rhs, location]

/-- A failing RHS remains the result; no location or write is reached. -/
theorem assign_static_rhs_error (l : Loc C Γ T) (r : Src C Γ T)
    (σ : State C Γ) (e : THalt) (rhs : r.valueT σ = .error e) :
    assign .static l r σ = .error e := by
  rw [assign_static, rhs]

/-- A failing location remains the result after successful RHS evaluation. -/
theorem assign_static_location_error (l : Loc C Γ T) (r : Src C Γ T)
    (σ : State C Γ) (v) (e : THalt) (rhs : r.valueT σ = .ok v)
    (location : l.resolveT σ = .error e) :
    assign .static l r σ = .error e := by
  rw [assign_static, rhs, location]

/-- Same-shape memory copy in an ordinary frame agrees as a complete
state/error computation with the existing memory assignment step. -/
theorem assign_copyMem_call {R : RefTy} (l : Loc C Γ (.ref R))
    (p : MPath C Γ (.ref R)) :
    assign .call l (.copyMem p) = TRun.assignFromMem l p := by
  funext σ
  cases mem : p.mvalT σ <;>
    simp [assign, TRun.assign, TRun.assignFromMem, Src.valueT, mem]

/-- Static same-shape memory copy evaluates the actual source first, then
resolves the destination, preserving either failure before refusing the write. -/
theorem assign_copyMem_static {R : RefTy} (l : Loc C Γ (.ref R))
    (p : MPath C Γ (.ref R)) (σ : State C Γ) :
    assign .static l (.copyMem p) σ =
      (match p.mvalT σ with
      | .error e => .error e
      | .ok _ => match l.resolveT σ with
        | .error e => .error e
        | .ok _ => .error .revert) := by
  rw [assign_static]
  cases mem : p.mvalT σ <;> cases dest : l.resolveT σ <;>
    simp only [Src.valueT, mem, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Static same-shape storage copy resolves and reads the actual source before
resolving the destination. Missing source values revert; mapping-freedom is
exactly the existing `Src.copy` condition. No reached write is performed. -/
theorem assign_copy_static {R : RefTy} (l : Loc C Γ (.ref R))
    (p : SPath C Γ (.ref R)) (hm : (Ty.ref R).mapFree = true)
    (σ : State C Γ) :
    assign .static l (.copy p hm) σ =
      (match p.resolveT σ with
      | .error e => .error e
      | .ok ref => match σ.storage.find ref with
        | none => .error .revert
        | some _ => match l.resolveT σ with
          | .error e => .error e
          | .ok _ => .error .revert) := by
  rw [assign_static]
  cases source : p.resolveT σ with
  | error e => simp only [Src.valueT, source, Bind.bind, Except.bind]
  | ok ref =>
    cases value : σ.storage.find ref <;> cases dest : l.resolveT σ <;>
      simp only [Src.valueT, source, Bind.bind, Except.bind, TRes.ofOpt, value]

/-! Literal seed data extracted from the archived caller prototype. These are
core-read prerequisites only: no Source adapter, emitted statement, reached
prestate, public operand synthesis or pipeline synchronization is established. -/
namespace LiteralSeed

/-- The archived seed for each local kind; no execution step is inserted. -/
def seedLocal (C : Contract) : (t : LTy) → t.TDenote C []
  | .val p => PrimTy.dflt p
  | .alias _ => none
  | .mem _ => none
  | .old => Storage.init C
  | .oldNet => []
  | .kint => 0

/-- The archived seed retains arbitrary mixed local contexts. -/
def seedEnv (C : Contract) : (Γ : Ctx) → TEnv C [] Γ
  | [] => ()
  | t :: Γ => (seedLocal C t, seedEnv C Γ)

/-- Core fields of the archived initial projection. This data does not claim
that an actual compiled caller reaches this state. -/
def state (C : Contract) (Γ : Ctx) : State C Γ :=
  { storage := Storage.init C
    H := []
    heap := Heap.empty
    env := seedEnv C Γ
    net := []
    selfBalance := PrimTy.dflt .uint
    tx := {} }

/-- Every primitive slot in the unchanged seed is its typed default. -/
theorem seed_get_primitive (C : Contract) {Γ : Ctx} {p : PrimTy}
    (i : Idx Γ (.val p)) : TEnv.get i (seedEnv C Γ) = PrimTy.dflt p := by
  induction Γ with
  | nil => cases i
  | cons t Γ ih =>
    cases i with
    | here => rfl
    | there i => exact ih i

/-- The operand remains a local read, rather than a Boolean constant. -/
theorem literal_simple_bool (C : Contract) (Γ : Ctx) (i : Idx Γ (.val .bool)) :
    (Simple.local i).evalT (state C Γ) = false := by
  change TEnv.get i (seedEnv C Γ) = false
  rw [seed_get_primitive]
  rfl

/-- Complete successful result of the literal Val/Simple local read. -/
theorem literal_initial_bool (C : Contract) (Γ : Ctx) (i : Idx Γ (.val .bool)) :
    (Val.simple (Simple.local i)).evalT (state C Γ) = .ok false := by
  change Except.ok ((Simple.local i).evalT (state C Γ)) = _
  rw [literal_simple_bool]

/-- The seeded literal read cannot return true. -/
theorem literal_initial_not_true (C : Contract) (Γ : Ctx)
    (i : Idx Γ (.val .bool)) :
    (Val.simple (Simple.local i)).evalT (state C Γ) ≠ .ok true := by
  rw [literal_initial_bool]
  intro h
  cases h

/-- A necessary condition on a proposed agreement, not an admission premise.
The preceding read theorem does not assume any read equality. -/
theorem initial_agreement_forces_false (C : Contract) (Γ : Ctx)
    (i : Idx Γ (.val .bool)) (b : Bool)
    (agreement : (Val.simple (Simple.local i)).evalT (state C Γ) = .ok b) :
    b = false := by
  rw [literal_initial_bool] at agreement
  exact (Except.ok.inj agreement).symm

/-- A Boolean behind heterogeneous locals is still read through its real index. -/
theorem mixed_context_control (C : Contract) :
    (Val.simple (Simple.local (.there (.there .here)))).evalT
      (state C [.old, .kint, .val .bool, .oldNet]) = .ok false :=
  literal_initial_bool C _ _

/-- Exact obstruction to extending the seeded result to arbitrary states.
This does not refute the seed theorem or establish a compiler counterexample. -/
theorem arbitrary_local_true_control (C : Contract) :
    (Val.simple (Simple.local .here)).evalT
      ((State.init C).push (t := .val .bool) true) = .ok true := rfl

/-- Kernel controls jointly distinguish the seed from an arbitrary true local. -/
example (C : Contract) :
    (Val.simple (Simple.local .here)).evalT (state C [.val .bool]) ≠ .ok true ∧
    (Val.simple (Simple.local .here)).evalT
      ((State.init C).push (t := .val .bool) true) = .ok true :=
  ⟨literal_initial_not_true C _ _, arbitrary_local_true_control C⟩

/-- The non-head seed read supplies, rather than assumes, the agreement value. -/
example (C : Contract) :
    (Val.simple (Simple.local (.there (.there .here)))).evalT
      (state C [.old, .kint, .val .bool, .oldNet]) = .ok false ∧
    (∀ b : Bool, (Val.simple (Simple.local (.there (.there .here)))).evalT
      (state C [.old, .kint, .val .bool, .oldNet]) = .ok b → b = false) :=
  ⟨mixed_context_control C, fun b h => initial_agreement_forces_false C _ _ b h⟩

end LiteralSeed

end Solidity.FrameExecution
