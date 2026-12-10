import Solidity.Syntax.Elab.Context

/-!
# Slice opening: why there is no total family with the same equations

Step `w1-kernel-total-v2-slice-open-defs` asked for a total mutual family
`sliceOpenT` / `sliceViewOfT?` / `sliceNodeT` whose bodies are the partial
bodies of `sliceOpen` / `sliceViewOf?` / `sliceNode` (`Syntax/Elab/Context.lean`)
with only the recursive references renamed, and with unconditional defining
equations. This module proves the obstruction instead, with a concrete input.

The ternary and `&&`/`||` arms of `sliceNode` recurse through
`c.mapM sliceNode`. `RawExpr.mapM` applies its callback to the expressions
inside what the callback *returned*, not to subterms of the input, and the
`.name` arm returns the view's stored offset (`slicePack`). With the view
`x ↦ {base := "b", off := cycleExpr, fin := 0}` and
`cycleExpr = .ternary (.name "x") 0 0`, the node at `cycleExpr` maps
`.name "x"`, whose copy contains `cycleExpr` again, at the same flags and the
same state (`sliceNode_cycle`). So no measure of the argument, flags and state
decreases on this call edge: `termination_by` cannot be given, and evaluating
the partial `sliceNode` there overflows the stack. Every hypothesis on the node
other than the ternary arm equation is checked against the partial `sliceNode`
by evaluation in `Examples/ElabTotal/SliceOpenTotal.lean`.

Helpers: none; the statements use only declarations of `Context.lean` that come
before the slice block (`RawExpr.mapM`, `RawExpr.mapMFuel`, `sliceCond`,
`SliceSt`, `SliceView`).
-/

namespace Solidity.SliceOpenTotal

/-- The conditional whose condition names a view holding the conditional. -/
def cycleExpr : RawExpr := .ternary (.name "x") (.num 0) (.num 0)

/-- What the `.name "x"` node returns at `cycleSt`: a copy of the view's descriptor. -/
def cycleCopy : RawExpr := .call "#sliceCopy" [.call "#sliceDesc" [.name "b", cycleExpr, .num 0]]

/-- The state: one view `x`, its offset `cycleExpr`. -/
def cycleSt : SliceSt := ([("x", { base := "b", off := cycleExpr, fin := .num 0 })], [], 0, #[])

/-- The depth `RawExpr.mapM` has left when it reaches `cycleExpr` inside `cycleCopy`. -/
def cycleFuel : Nat := RawExpr.mapMSlack + (RawExpr.name "x").fuel - 2

/-- `cycleFuel` is positive: the map at `cycleExpr` starts with the node there. -/
theorem cycleFuel_succ : cycleFuel = 4294967424 + 1 := by decide

/-- The node behaves on the leaves of `cycleCopy` as the partial `sliceNode` does
at `cycleSt` (checked by evaluation in the controls). -/
structure Leaves (node : RawExpr → SliceM RawExpr) : Prop where
  name : ∀ u, node (.name "x") u cycleSt = ((cycleCopy, u), cycleSt)
  desc : ∀ u, node (.call "#sliceDesc" [.name "b", cycleExpr, .num 0]) u cycleSt =
    ((.call "#sliceDesc" [.name "b", cycleExpr, .num 0], u), cycleSt)
  base : ∀ u, node (.name "b") u cycleSt = ((.name "b", u), cycleSt)

/-- Mapping `.name "x"` runs the map at `cycleExpr`, at the same flags and state. -/
theorem mapM_name_runs_cycle (node : RawExpr → SliceM RawExpr) (h : Leaves node)
    (u : Bool × Bool) :
    RawExpr.mapM node (.name "x") u cycleSt =
      (do
        let r ← RawExpr.mapMFuel node cycleFuel cycleExpr
        let z ← RawExpr.mapMFuel node cycleFuel (.num 0)
        pure (.call "#sliceCopy" [.call "#sliceDesc" [.name "b", r, z]]) :
        SliceM RawExpr) u cycleSt := by
  have hn : RawExpr.mapMSlack + (RawExpr.name "x").fuel = cycleFuel + 1 + 1 := by decide
  unfold RawExpr.mapM
  rw [hn, RawExpr.mapMFuel_succ]
  simp only [bind, StateT.bind, h.name, cycleCopy, List.mapM_cons, List.mapM_nil]
  rw [RawExpr.mapMFuel_succ]
  simp only [bind, StateT.bind, h.desc, List.mapM_cons, List.mapM_nil]
  rw [cycleFuel_succ, RawExpr.mapMFuel_succ]
  simp only [bind, StateT.bind, h.base]
  rfl

/-- **The obstruction.** For a node satisfying the ternary arm equation of
`sliceNode` and agreeing with it on `cycleCopy`'s leaves, the node at
(`cycleExpr`, `u`, `cycleSt`) first runs the map at (`cycleExpr`, `u`,
`cycleSt`), whose head (`RawExpr.mapMFuel_succ`, `cycleFuel` positive) is the
node at the same expression, flags and state. -/
theorem sliceNode_cycle (node : RawExpr → SliceM RawExpr)
    (arm : ∀ c a b, node (.ternary c a b) = (do
      let c ← c.mapM node
      let (a, b) ← sliceCond do pure (← a.mapM node, ← b.mapM node)
      return .ternary c a b))
    (h : Leaves node) (u : Bool × Bool) :
    node cycleExpr u cycleSt =
      (do
        let r ← RawExpr.mapMFuel node cycleFuel cycleExpr
        let z ← RawExpr.mapMFuel node cycleFuel (.num 0)
        let c := RawExpr.call "#sliceCopy" [.call "#sliceDesc" [.name "b", r, z]]
        let (a, b) ← sliceCond do
          pure (← (RawExpr.num 0).mapM node, ← (RawExpr.num 0).mapM node)
        return .ternary c a b : SliceM RawExpr) u cycleSt := by
  have e := arm (.name "x") (.num 0) (.num 0)
  rw [show cycleExpr = .ternary (.name "x") (.num 0) (.num 0) from rfl, e]
  simp only [bind, StateT.bind]
  rw [mapM_name_runs_cycle node h u]
  rfl

end Solidity.SliceOpenTotal
