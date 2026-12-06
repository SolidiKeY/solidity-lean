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

end Solidity.FrameExecution
