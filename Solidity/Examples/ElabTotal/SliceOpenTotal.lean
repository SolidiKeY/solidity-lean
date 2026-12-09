import Solidity.Syntax.Elab.SliceOpenTotal

/-!
# Checks: the slice-opening obstruction and the total v2 family

The partial `sliceNode` meets every `Leaves` hypothesis of
`SliceOpenTotal.sliceNode_cycle` at `cycleSt`, for each pair of flags, by
evaluation: outputs, flags and final state. Its ternary arm is the equation
the theorem assumes. So a total `sliceNodeT` with the partial bodies would, at
`cycleExpr`, first call itself at the same expression, flags and state;
evaluating the partial `sliceNode` at `cycleExpr` overflows the stack, so no
run of it is here.

The total v2 family agrees with the partial one, by evaluation, on a bytes
slice, a calldata slice, a nested slice, non-slice expressions, a
`#sliceDecode` tuple, refused writes through calldata locals and the
conditional arms. Three kernel examples apply its defining equations.
-/

namespace Solidity.Examples.ElabTotal.SliceOpenTotal

open Solidity Solidity.SliceOpenTotal

/-- An observation of a run: output, flags and the whole final state. -/
def obs (r : (RawExpr × (Bool × Bool)) × SliceSt) : String :=
  let ((e, u), (vs, origins, k, pre)) := r
  reprStr (e, u, vs.map (fun (x, v) => (x, v.base, v.off, v.fin)), origins, k, pre.size)

/-- The four flag pairs. -/
def flags : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

#guard flags.all fun u => obs (sliceNode (.name "x") u cycleSt) == obs ((cycleCopy, u), cycleSt)
#guard flags.all fun u =>
  obs (sliceNode (.call "#sliceDesc" [.name "b", cycleExpr, .num 0]) u cycleSt) ==
    obs ((.call "#sliceDesc" [.name "b", cycleExpr, .num 0], u), cycleSt)
#guard flags.all fun u => obs (sliceNode (.name "b") u cycleSt) == obs ((.name "b", u), cycleSt)

/-- The cycle, read at an arbitrary node meeting the hypotheses: mapping
`.name "x"` reaches `cycleExpr` with the depth `cycleFuel` left. -/
example (node : RawExpr → SliceM RawExpr) (h : Leaves node) :
    RawExpr.mapM node (.name "x") (false, false) cycleSt =
      (do
        let r ← RawExpr.mapMFuel node cycleFuel cycleExpr
        let z ← RawExpr.mapMFuel node cycleFuel (.num 0)
        pure (.call "#sliceCopy" [.call "#sliceDesc" [.name "b", r, z]]) :
        SliceM RawExpr) (false, false) cycleSt :=
  mapM_name_runs_cycle node h _

/-! ## The total v2 family against the partial one

Each input runs the partial `sliceNode` / `sliceViewOf?` and the total
`sliceNodeT` / `sliceViewOfT?` from the same flags and state; output, flags
and the whole final state (views, origins, the `slice{k}` counter, every
statement pushed before) agree. -/

/-- An observation of a view run. -/
def obsView (r : (Option SliceView × (Bool × Bool)) × SliceSt) : String :=
  let ((v, u), (vs, origins, k, pre)) := r
  reprStr (v.map (fun v => (v.base, v.off, v.fin)), u,
    vs.map (fun (x, v) => (x, v.base, v.off, v.fin)), origins, k, pre.size)

/-- No view open. -/
def st0 : SliceSt := ([], [], 0, #[])

/-- A calldata view `cd` and an ordinary calldata alias `p`. -/
def stCd : SliceSt :=
  ([("cd", { base := "cd$base", off := .num 1, fin := .name "#slice$e" })], ["p"], 2, #[])

/-- Nodes and their states: a calldata slice read, a non-slice expression, a
`#sliceDecode` tuple, two refused writes through calldata locals, and the
conditional arms. -/
def nodeInputs : List (RawExpr × SliceSt) :=
  [(.index (.name "cd") (.name "i"), stCd),
   (.field (.name "cd") "length", stCd),
   (.binop .add (.name "a") (.num 1), stCd),
   (.call "abi.decode" [.call "#slice" [.name "data", .num 4, .call "#sliceEnd" []],
      .tuple [.name "uint", .name "uint"]], st0),
   (.call "abi.decode" [.name "cd", .tuple [.name "uint"]], stCd),
   (.assign (.name "cd") (.num 0), stCd),
   (.assign (.index (.name "p") (.num 0)) (.num 1), stCd),
   (.ternary (.name "c") (.index (.name "cd") (.num 0)) (.field (.name "cd") "length"), stCd),
   (.binop .and (.name "c") (.binop .lt (.index (.name "cd") (.num 0)) (.num 1)), stCd),
   (.name "cd", stCd)]

/-- Views: a bytes slice, a nested slice, a name, a non-slice expression. -/
def viewInputs : List (RawExpr × SliceSt) :=
  [(.call "#slice" [.name "data", .num 1, .num 3], st0),
   (.call "#slice" [.call "#slice" [.name "data", .num 1, .name "n"], .num 1, .name "m"], st0),
   (.name "cd", stCd),
   (.binop .add (.name "a") (.num 1), stCd)]

#guard nodeInputs.all fun (e, s) => flags.all fun u =>
  obs (sliceNode e u s) == obs (sliceNodeT e u s)
#guard viewInputs.all fun (e, s) => flags.all fun u =>
  obsView (sliceViewOf? e u s) == obsView (sliceViewOfT? e u s)
#guard [(st0, "data"), (stCd, "cd")].all fun (s, b) => flags.all fun u =>
  obsView (sliceOpen "v" (.name b) (.num 1) (.num 2) u s) ==
    obsView (sliceOpenT "v" (.name b) (.num 1) (.num 2) u s)
-- Not vacuous: the refusal and the opened view are what the runs return.
#guard obs (sliceNodeT (.assign (.name "cd") (.num 0)) (false, false) stCd) ==
  obs ((sliceRefuse "written or rebound through a calldata local", (false, false)), stCd)
#guard (((sliceViewOfT? (.call "#slice" [.name "data", .num 1, .num 3])).run' (false, false)).run st0).2.2.2.2.size == 2

/-! ## The defining equations, applied in the kernel -/

/-- `a + b` is not a conditional operator: the node returns it, state untouched. -/
example (n : Nat) (a b : RawExpr) (u : Bool × Bool) (s : SliceSt) :
    sliceNodeF (n + 1) (.binop .add a b) u s = ((.binop .add a b, u), s) := by
  rw [sliceNodeF_binop]; rfl

/-- A name with no view open is returned unchanged. -/
example (n : Nat) (x : String) (u : Bool × Bool) (o : List String) (k : Nat)
    (pre : Array RawStmt) :
    sliceNodeF (n + 1) (.name x) u ([], o, k, pre) = ((.name x, u), ([], o, k, pre)) := by
  rw [sliceNodeF_name]; rfl

/-- A literal is no view. -/
example (n m : Nat) (u : Bool × Bool) (s : SliceSt) :
    sliceViewOfF? (n + 1) (.num m) u s = ((none, u), s) := by
  rw [sliceViewOfF?_other _ _ (fun _ h => by cases h) (fun _ _ _ h => by cases h)]; rfl

/-- `x[0] = 0`, `x[0] += 1`, `x[0]++` through the view `cd` are refused; depth `0` refuses any node. -/
example (n : Nat) (u : Bool × Bool) (e : RawExpr) :
    let x := RawExpr.index (.name "cd") (.num 0)
    let no := sliceRefuse "written or rebound through a calldata local"
    sliceNodeF (n + 1) (.assign (.name "cd") (.num 0)) u stCd = ((no, u), stCd) ∧
    sliceNodeF (n + 1) (.opAssign .add x (.num 1)) u stCd = ((no, u), stCd) ∧
    sliceNodeF (n + 1) (.incDec .postInc x) u stCd = ((no, u), stCd) ∧
    sliceNodeF 0 e u stCd = ((sliceRefuse "nested past the elaborator's depth", u), stCd) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sliceNodeF_assign]; rfl
  · rw [sliceNodeF_opAssign]; rfl
  · rw [sliceNodeF_incDec]; rfl
  · rw [sliceNodeF_zero]; rfl

/-- With no view open: `a.length`, `abi.decode(a)`, `5` and `1 ? 2 : 3` are kept;
`b[i:j][k]` and `b[i:j]` read through `slicePack`. -/
example (n : Nat) (u : Bool × Bool) (b i j k : RawExpr) :
    let v := RawExpr.call "#slice" [b, i, j]
    sliceNodeF (n + 1) (.field (.name "a") "length") u st0 = ((.field (.name "a") "length", u), st0) ∧
    sliceNodeF (n + 1) (.call "abi.decode" [.name "a"]) u st0 = ((.call "abi.decode" [.name "a"], u), st0) ∧
    sliceNodeF (n + 1) (.num 5) u st0 = ((.num 5, u), st0) ∧
    sliceNodeF 2 (.ternary (.num 1) (.num 2) (.num 3)) u st0 = ((.ternary (.num 1) (.num 2) (.num 3), u), st0) ∧
    sliceNodeF (n + 1) (.index v k) u st0 = ((.call "#sliceAt" [slicePack [] v, k], u), st0) ∧
    sliceNodeF (n + 1) v u st0 = ((.call "#sliceCopy" [slicePack [] v], u), st0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sliceNodeF_length]; rfl
  · rw [sliceNodeF_decode]; rfl
  · rw [sliceNodeF_other _ _ (fun h : NodeArm (.num 5) => h)]; rfl
  · rw [sliceNodeF_ternary]; rfl
  · rw [sliceNodeF_index]; rfl
  · rw [sliceNodeF_slice]; rfl

/-- The name `cd` is its view; `b[i:j]` takes the counter's name and opens at one depth less;
the entries never start at the cut; `cycleFuel` is a literal. -/
example (n : Nat) (u : Bool × Bool) (s : SliceSt) (b i j e : RawExpr) :
    sliceViewOfF? (n + 1) (.name "cd") u stCd = ((Semantics.lookupBy "cd" stCd.1, u), stCd) ∧
    sliceViewOfF? (n + 2) (.call "#slice" [b, i, j]) u s =
      (do let (_, _, k, _) ← getThe SliceSt
          modifyThe SliceSt fun (vs, origins, _, pre) => (vs, origins, k + 1, pre)
          ElabSliceOpen.openWith (sliceOpenF n) (sliceNodeF n) s!"slice{k}" b i j) u s ∧
    sliceNodeT e = sliceNodeF (sliceDepth e - 1 + 1) e ∧ cycleFuel = 4294967425 := by
  refine ⟨by rw [sliceViewOfF?_name]; rfl, by rw [sliceViewOfF?_slice]; simp only [sliceOpenF_succ], ?_, cycleFuel_succ⟩
  rw [Nat.sub_add_cancel (sliceDepth_pos e)]; rfl

end Solidity.Examples.ElabTotal.SliceOpenTotal
