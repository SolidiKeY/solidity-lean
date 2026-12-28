import Solidity.Syntax.Elab.SliceOpenTotal

/-!
# Inline slice opening

`inlineSliceOpen` opens the view an expression describes, at the expression's
evaluation position. It runs the partial `sliceOpen` and `sliceNode` of
`Syntax/Elab/Context.lean`. The import of `SliceOpenTotal.lean` only places the
definition above the depth-cut family; nothing here uses that family.
-/

namespace Solidity

open Semantics

/-- Open an inline view at the expression's evaluation position. -/
def inlineSliceOpen (t : String) (e : RawExpr) : Except String (SliceView × List RawStmt) := do
  if let .call "#sliceDesc" [.name base, off, fin] := e then
    return ({ base, off, fin }, [])
  let .call "#sliceRaw" [b, i, j] := e | throw "internal: a slice descriptor"
  let (v, (_, _, _, pre)) := ((ElabSliceOpen.openWith sliceOpen sliceNode t b i j).run' (false, false)).run ([], [], 0, #[])
  let some v := v | throw "an inline calldata slice cannot be opened"
  pure (v, pre.toList)

namespace ElabSliceOpen
/-- Opening a raw slice exposes exactly one existing producer step. -/
theorem inlineSliceOpen_raw_eq (t : String) (b i j : RawExpr) :
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = (do
      let (v, (_, _, _, pre)) :=
        ((openWith sliceOpen sliceNode t b i j).run' (false, false)).run ([], [], 0, #[])
      let some v := v | throw "an inline calldata slice cannot be opened"
      pure (v, pre.toList)) := by
  cases b <;> rfl

/-- The raw-slice path returns only bounds guaranteed by the final binding policy. -/
theorem inlineSliceOpen_raw_atoms
    (t : String) (b i j : RawExpr)
    (v : SliceView) (pre : List RawStmt)
    (h : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) :
    BoundAtom v.off ∧ BoundAtom v.fin := by
  unfold inlineSliceOpen at h
  generalize hf : openWith sliceOpen sliceNode = producer at h
  simp only [StateT.run', StateT.run] at h
  split at h
  · simp_all
  · simp only [Functor.map, StateT.map] at h
    generalize ho : producer t b i j (false, false) ([], [], 0, #[]) = out at h
    rcases out with ⟨⟨opt, u⟩, vs, origins, k, ss⟩
    cases opt with
    | none => cases h
    | some w =>
      have hb := openWith_atoms sliceOpen sliceNode t b i j (false, false) ([], [], 0, #[]) w (by rw [hf, ho])
      cases h
      exact hb


end ElabSliceOpen

end Solidity
