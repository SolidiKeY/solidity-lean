import Solidity.Syntax.Elab.Context

/-!
# Slice opening: a total v2 family, and why v1's equations cannot hold

Step `w1-kernel-total-v2-slice-open-defs` asked for a total mutual family
`sliceOpenT` / `sliceViewOfT?` / `sliceNodeT` whose bodies are the partial
bodies of `sliceOpen` / `sliceViewOf?` / `sliceNode` (`Syntax/Elab/Context.lean`)
with only the recursive references renamed, and with unconditional defining
equations. No such family exists; this module proves why with a concrete input
(first part). Under standing rule R11 (an additive v2 beside the frozen v1), the
second part gives the total family as the partial bodies cut by a depth
(`sliceOpenF` / `sliceViewOfF?` / `sliceNodeF`, entries `sliceOpenT` /
`sliceViewOfT?` / `sliceNodeT`), with one unconditional equation per arm at
depth `n + 1`.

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

Helpers, all in this file: `sliceDepth` (the entries' depth, `RawExpr.fuel`)
and `NodeArm` (the nodes with an arm of their own, for the catch-all equation).
Everything else used comes from `Context.lean` before the slice block
(`ElabSliceOpen.openWith`, `slicePack`, `sliceCond`, `sliceRefuse`,
`sliceViewish`, `RawExpr.mapM`, `RawExpr.mapMFuel`, `RawExpr.fuel`, `SliceSt`,
`SliceView`) or from its imports (`lookupBy`).
-/

namespace Solidity.SliceOpenTotal

open Semantics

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

/-! ## The total v2 family: the partial bodies, cut by a depth

Additive beside the frozen partial family (standing rule R11): each body is
the partial body with its recursive references taken at one depth less;
depth `0` opens no view and refuses a node. Every arm's equation holds
unconditionally at depth `n + 1` (below). The controls show that the cut is not
reached at the elaborator's own inputs. At `cycleExpr` the kernel value is
defined, but evaluating it still exhausts the interpreter's stack: the
rewritten copies grow with the depth. -/

mutual

/-- `sliceOpen` to the depth `n`. -/
def sliceOpenF : Nat → String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView)
  | 0, _, _, _, _ => pure none
  | n + 1, t, b, i, j => ElabSliceOpen.openWith (sliceOpenF n) (sliceNodeF n) t b i j

/-- `sliceViewOf?` to the depth `n`. -/
def sliceViewOfF? : Nat → RawExpr → SliceM (Option SliceView)
  | 0, _ => pure none
  | _ + 1, .name x => return lookupBy x (← getThe SliceSt).1
  | n + 1, .call "#slice" [b, i, j] => do
    let (_, _, k, _) ← getThe SliceSt
    modifyThe SliceSt fun (vs, origins, _, pre) => (vs, origins, k + 1, pre)
    sliceOpenF n s!"slice{k}" b i j
  | _ + 1, _ => pure none

/-- `sliceNode` to the depth `n`. -/
def sliceNodeF : Nat → RawExpr → SliceM RawExpr
  | 0, _ => pure (sliceRefuse "nested past the elaborator's depth")
  | n + 1, e => do
  let views := (← getThe SliceSt).1
  match e with
  | .assign l r =>
    let descriptors := views.map (·.1)
    let origins := (← getThe SliceSt).2.1
    let readonly := descriptors ++ origins
    let forbidden := match l with
      | .name x => descriptors.contains x ||
          (origins.contains x && !r.calldataPlace origins)
      | _ => l.sliceTarget readonly
    if forbidden then return sliceRefuse "written or rebound through a calldata local"
    return e
  | .opAssign _ l _ | .incDec _ l =>
    if l.sliceTarget ((views.map (·.1)) ++ (← getThe SliceSt).2.1) then
      return sliceRefuse "written or rebound through a calldata local"
    return e
  | .index v k =>
    if !sliceViewish views v then return e
    if v matches .call "#slice" _ then
      return .call "#sliceAt" [slicePack views v, k]
    let some sv ← sliceViewOfF? n v | return sliceRefuse "whose base or bounds are not read here"
    return .index (.name sv.base) (.call "#sliceIndex" [sv.off, sv.len, k, .field (.name sv.base) "length"])
  | .ternary c a b => do
    let c ← c.mapM (sliceNodeF n)
    let (a, b) ← sliceCond do pure (← a.mapM (sliceNodeF n), ← b.mapM (sliceNodeF n))
    return .ternary c a b
  | .binop op a b =>
    if !(op matches .and | .or) then return e
    let a ← a.mapM (sliceNodeF n)
    let b ← sliceCond (b.mapM (sliceNodeF n))
    return .binop op a b
  | .field v "length" =>
    if !sliceViewish views v then return e
    if v matches .call "#slice" _ then return .call "#sliceLength" [slicePack views v]
    let some sv ← sliceViewOfF? n v | return sliceRefuse "whose base or bounds are not read here"
    return sv.len
  | .call "abi.decode" (v :: rest) =>
    if !sliceViewish views v then return e
    if v matches .call "#slice" _ then return .call "#sliceDecode" (slicePack views v :: rest)
    let some sv ← sliceViewOfF? n v | return sliceRefuse "whose base or bounds are not read here"
    return .call "abi.decode" (.call sliceViewName [.name sv.base, sv.off, sv.len] :: rest)
  | .call "#slice" _ => return .call "#sliceCopy" [slicePack views e]
  | .name x =>
    if (lookupBy x views).isSome then return .call "#sliceCopy" [slicePack views e]
    return e
  | e => pure e

end

/-- The depth of a run at `e`: `RawExpr.fuel`, past the nesting of its parts. -/
def sliceDepth (e : RawExpr) : Nat := e.fuel

/-- Total `sliceOpen`. -/
def sliceOpenT (t : String) (b i j : RawExpr) : SliceM (Option SliceView) :=
  sliceOpenF (sliceDepth b + sliceDepth i + sliceDepth j) t b i j

/-- Total `sliceViewOf?`. -/
def sliceViewOfT? (e : RawExpr) : SliceM (Option SliceView) := sliceViewOfF? (sliceDepth e) e

/-- Total `sliceNode`. -/
def sliceNodeT (e : RawExpr) : SliceM RawExpr := sliceNodeF (sliceDepth e) e

/-- The depth of a run is positive: the top call is never cut. -/
theorem sliceDepth_pos (e : RawExpr) : 0 < sliceDepth e := by
  unfold sliceDepth; cases e <;> simp only [RawExpr.fuel] <;> omega

/-! ### Defining equations, one per arm of the partial matches -/

section
variable (n : Nat)

theorem sliceOpenF_succ (t : String) (b i j : RawExpr) :
    sliceOpenF (n + 1) t b i j = ElabSliceOpen.openWith (sliceOpenF n) (sliceNodeF n) t b i j := by
  rw [sliceOpenF]

theorem sliceViewOfF?_name (x : String) :
    sliceViewOfF? (n + 1) (.name x) = (return lookupBy x (← getThe SliceSt).1) := by
  rw [sliceViewOfF?]

theorem sliceViewOfF?_slice (b i j : RawExpr) :
    sliceViewOfF? (n + 1) (.call "#slice" [b, i, j]) = (do
      let (_, _, k, _) ← getThe SliceSt
      modifyThe SliceSt fun (vs, origins, _, pre) => (vs, origins, k + 1, pre)
      sliceOpenF n s!"slice{k}" b i j) := by
  rw [sliceViewOfF?]

theorem sliceViewOfF?_other (e : RawExpr) (hn : ∀ x, e ≠ .name x)
    (hs : ∀ b i j, e ≠ .call "#slice" [b, i, j]) : sliceViewOfF? (n + 1) e = pure none := by
  rw [sliceViewOfF?]
  · intro x h; exact hn x h
  · intro b i j h; exact hs b i j h

theorem sliceNodeF_zero (e : RawExpr) :
    sliceNodeF 0 e = pure (sliceRefuse "nested past the elaborator's depth") := by
  rw [sliceNodeF]

theorem sliceNodeF_ternary (c a b : RawExpr) :
    sliceNodeF (n + 1) (.ternary c a b) = (do
      let _ := (← getThe SliceSt).1
      let c ← c.mapM (sliceNodeF n)
      let (a, b) ← sliceCond do pure (← a.mapM (sliceNodeF n), ← b.mapM (sliceNodeF n))
      return .ternary c a b) := by
  rw [sliceNodeF]

theorem sliceNodeF_binop (op : BinOp) (a b : RawExpr) :
    sliceNodeF (n + 1) (.binop op a b) = (do
      let _ := (← getThe SliceSt).1
      if !(op matches .and | .or) then return .binop op a b
      let a ← a.mapM (sliceNodeF n)
      let b ← sliceCond (b.mapM (sliceNodeF n))
      return .binop op a b) := by
  rw [sliceNodeF]

theorem sliceNodeF_assign (l r : RawExpr) :
    sliceNodeF (n + 1) (.assign l r) = (do
      let views := (← getThe SliceSt).1
      let descriptors := views.map (·.1)
      let origins := (← getThe SliceSt).2.1
      let readonly := descriptors ++ origins
      let forbidden := match l with
        | .name x => descriptors.contains x ||
            (origins.contains x && !r.calldataPlace origins)
        | _ => l.sliceTarget readonly
      if forbidden then return sliceRefuse "written or rebound through a calldata local"
      return .assign l r) := by
  rw [sliceNodeF]

theorem sliceNodeF_opAssign (op : BinOp) (l r : RawExpr) :
    sliceNodeF (n + 1) (.opAssign op l r) = (do
      let views := (← getThe SliceSt).1
      if l.sliceTarget ((views.map (·.1)) ++ (← getThe SliceSt).2.1) then
        return sliceRefuse "written or rebound through a calldata local"
      return .opAssign op l r) := by
  rw [sliceNodeF]

theorem sliceNodeF_incDec (op : IncDec) (l : RawExpr) :
    sliceNodeF (n + 1) (.incDec op l) = (do
      let views := (← getThe SliceSt).1
      if l.sliceTarget ((views.map (·.1)) ++ (← getThe SliceSt).2.1) then
        return sliceRefuse "written or rebound through a calldata local"
      return .incDec op l) := by
  rw [sliceNodeF]

theorem sliceNodeF_index (v k : RawExpr) :
    sliceNodeF (n + 1) (.index v k) = (do
      let views := (← getThe SliceSt).1
      if !sliceViewish views v then return .index v k
      if v matches .call "#slice" _ then
        return .call "#sliceAt" [slicePack views v, k]
      let some sv ← sliceViewOfF? n v | return sliceRefuse "whose base or bounds are not read here"
      return .index (.name sv.base)
        (.call "#sliceIndex" [sv.off, sv.len, k, .field (.name sv.base) "length"])) := by
  rw [sliceNodeF]

theorem sliceNodeF_length (v : RawExpr) :
    sliceNodeF (n + 1) (.field v "length") = (do
      let views := (← getThe SliceSt).1
      if !sliceViewish views v then return .field v "length"
      if v matches .call "#slice" _ then return .call "#sliceLength" [slicePack views v]
      let some sv ← sliceViewOfF? n v | return sliceRefuse "whose base or bounds are not read here"
      return sv.len) := by
  rw [sliceNodeF]; rfl

theorem sliceNodeF_decode (v : RawExpr) (rest : List RawExpr) :
    sliceNodeF (n + 1) (.call "abi.decode" (v :: rest)) = (do
      let views := (← getThe SliceSt).1
      if !sliceViewish views v then return .call "abi.decode" (v :: rest)
      if v matches .call "#slice" _ then return .call "#sliceDecode" (slicePack views v :: rest)
      let some sv ← sliceViewOfF? n v | return sliceRefuse "whose base or bounds are not read here"
      return .call "abi.decode" (.call sliceViewName [.name sv.base, sv.off, sv.len] :: rest)) := by
  rw [sliceNodeF]; rfl

theorem sliceNodeF_slice (as : List RawExpr) :
    sliceNodeF (n + 1) (.call "#slice" as) = (do
      let views := (← getThe SliceSt).1
      return .call "#sliceCopy" [slicePack views (.call "#slice" as)]) := by
  rw [sliceNodeF]; rfl

theorem sliceNodeF_name (x : String) :
    sliceNodeF (n + 1) (.name x) = (do
      let views := (← getThe SliceSt).1
      if (lookupBy x views).isSome then return .call "#sliceCopy" [slicePack views (.name x)]
      return .name x) := by
  rw [sliceNodeF]

/-- The nodes the partial `sliceNode` rewrites by an arm of its own. -/
def NodeArm : RawExpr → Prop
  | .assign .. | .opAssign .. | .incDec .. | .index .. | .ternary .. | .binop ..
  | .field _ "length" | .call "abi.decode" (_ :: _) | .call "#slice" _ | .name _ => True
  | _ => False

theorem sliceNodeF_other (e : RawExpr) (h : ¬ NodeArm e) :
    sliceNodeF (n + 1) e = (do let _ := (← getThe SliceSt).1; pure e) := by
  rw [sliceNodeF]
  split <;> first | (exfalso; exact h trivial) | rfl

end

end Solidity.SliceOpenTotal
