import Solidity.Syntax.Elab.Values

/-!
Exact indexed-reference synthesis branches, parameterized by child synthesis.
The original paths (including retained reference indices and map-free evidence)
are reused unchanged. These equations do not prove Source inference or capture
composition, and do not add premises to `Solidity.Goals.lowerLoopsCorrect`.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceIndex

variable (C : Contract) [FreshNames] (Γ : NCtx) (e k : RawExpr)

/-- Base failure precedes all key and bounds checks. -/
theorem base_error (err : String) (hb : synth C Γ e = .error err) :
    synth C Γ (.index e k) = .error err := by
  rw [synth, hb]
  rfl

/-- Exact mapping branch, including every key-check failure. -/
theorem mapping (kp : PrimTy) (E : Ty)
    (b : SPath C Γ.ctx (.ref (.mapping kp E)))
    (hb : synth C Γ e = .ok (.path (.ref (.mapping kp E)) b)) :
    synth C Γ (.index e k) = (do
      pure (.path E (.loc (.index .map b (← check C Γ kp k))))) := by
  rw [synth, hb]
  rfl

/-- Exact storage array branch, including every key-check failure. -/
theorem storage_array (E : Ty)
    (b : SPath C Γ.ctx (.ref (.array E)))
    (hb : synth C Γ e = .ok (.path (.ref (.array E)) b)) :
    synth C Γ (.index e k) = (do
      pure (.path E (.loc (.index (.arr .dyn) b (← check C Γ .uint k))))) := by
  rw [synth, hb]
  rfl

/-- Exact memory array branch, including every key-check failure. -/
theorem memory_array (E : Ty)
    (b : MPath C Γ.ctx (.ref (.array E)))
    (hb : synth C Γ e = .ok (.mpath (.ref (.array E)) b)) :
    synth C Γ (.index e k) = (do
      pure (.mpath E (.loc (.index .dyn b (← check C Γ .uint k))))) := by
  rw [synth, hb]
  rfl

/-- Exact storage fixed branch, including every key-check failure. -/
theorem storage_fixed (E : Ty) (n : Nat)
    (b : SPath C Γ.ctx (.ref (.fixed E n)))
    (hb : synth C Γ e = .ok (.path (.ref (.fixed E n)) b)) :
    synth C Γ (.index e k) = (do
      if let .num i := k then
        if n ≤ i then throw s!"index {i} out of bounds of a length-{n} array"
      pure (.path E (.loc (.index (.arr .fixed) b (← check C Γ .uint k))))) := by
  rw [synth, hb]
  rfl

/-- Exact memory fixed branch, including every key-check failure. -/
theorem memory_fixed (E : Ty) (n : Nat)
    (b : MPath C Γ.ctx (.ref (.fixed E n)))
    (hb : synth C Γ e = .ok (.mpath (.ref (.fixed E n)) b)) :
    synth C Γ (.index e k) = (do
      if let .num i := k then
        if n ≤ i then throw s!"index {i} out of bounds of a length-{n} array"
      pure (.mpath E (.loc (.index .fixed b (← check C Γ .uint k))))) := by
  rw [synth, hb]
  rfl

/-- The production dispatch recognizes precisely these five path shapes. -/
def Indexable : TExpr C Γ.ctx → Prop
  | .path (.ref (.mapping ..)) _ | .path (.ref (.array ..)) _
  | .path (.ref (.fixed ..)) _ | .mpath (.ref (.array ..)) _
  | .mpath (.ref (.fixed ..)) _ => True
  | _ => False

/-- Non-indexable synthesized results fail before inspecting the key. -/
theorem non_indexable (t : TExpr C Γ.ctx)
    (hb : synth C Γ e = .ok t) (hn : ¬ Indexable C Γ t) :
    synth C Γ (.index e k) =
      .error s!"{e.toStr} is indexed, but it is a {t.ty}, not a mapping or an array" := by
  rw [synth, hb]
  cases t with
  | val p v => rfl
  | path T b | mpath T b =>
    cases T with
    | prim p => rfl
    | ref R => cases R <;> first | exact (hn trivial).elim | rfl

/-- Literal bounds rejection has no key-check premise: it runs first. -/
theorem storage_bounds (E : Ty) (n i : Nat)
    (b : SPath C Γ.ctx (.ref (.fixed E n)))
    (hb : synth C Γ e = .ok (.path (.ref (.fixed E n)) b)) (hi : n ≤ i) :
    synth C Γ (.index e (.num i)) =
      .error s!"index {i} out of bounds of a length-{n} array" := by
  rw [storage_fixed C Γ e (.num i) E n b hb]
  simp only [hi, ↓reduceIte]
  rfl

/-- Once literal bounds pass, the complete key result determines synthesis. -/
theorem storage_fixed_checked (E : Ty) (n : Nat)
    (b : SPath C Γ.ctx (.ref (.fixed E n)))
    (hb : synth C Γ e = .ok (.path (.ref (.fixed E n)) b))
    (hi : ∀ i, k = .num i → i < n) :
    synth C Γ (.index e k) = (do
      pure (.path E (.loc (.index (.arr .fixed) b (← check C Γ .uint k))))) := by
  rw [storage_fixed C Γ e k E n b hb]
  cases k <;> try rfl
  rename_i i
  simp only [Nat.not_le.mpr (hi i rfl), ↓reduceIte]
  rfl

/-- Literal bounds rejection has no key-check premise: it runs first. -/
theorem memory_bounds (E : Ty) (n i : Nat)
    (b : MPath C Γ.ctx (.ref (.fixed E n)))
    (hb : synth C Γ e = .ok (.mpath (.ref (.fixed E n)) b)) (hi : n ≤ i) :
    synth C Γ (.index e (.num i)) =
      .error s!"index {i} out of bounds of a length-{n} array" := by
  rw [memory_fixed C Γ e (.num i) E n b hb]
  simp only [hi, ↓reduceIte]
  rfl

/-- Once literal bounds pass, the complete key result determines synthesis. -/
theorem memory_fixed_checked (E : Ty) (n : Nat)
    (b : MPath C Γ.ctx (.ref (.fixed E n)))
    (hb : synth C Γ e = .ok (.mpath (.ref (.fixed E n)) b))
    (hi : ∀ i, k = .num i → i < n) :
    synth C Γ (.index e k) = (do
      pure (.mpath E (.loc (.index .fixed b (← check C Γ .uint k))))) := by
  rw [memory_fixed C Γ e k E n b hb]
  cases k <;> try rfl
  rename_i i
  simp only [Nat.not_le.mpr (hi i rfl), ↓reduceIte]
  rfl

end Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceIndex
