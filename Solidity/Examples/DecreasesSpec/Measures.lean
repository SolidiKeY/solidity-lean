import Solidity.DecreasesSpec.Group
import Solidity.Examples.TotalRecursion.Sum
import Solidity.Examples.TotalRecursion.Walk
import Solidity.Examples.TotalRecursion.Mutual

/-!
# `decreases` clauses as data, translated and refused

The clauses of `add`, `walk`, `down` and `step` (`TotalRecursion/Functions.lean`)
translate to the measures written by hand there; each check refuses an input.
-/

namespace Solidity.Examples.DecreasesSpec

open Solidity.DecreasesSpec
open TotalRecursion (Decreasing)

def decls : List Clause := [
  ⟨"add", [⟨spec!(y), none⟩]⟩,
  ⟨"walk", [⟨spec!(m), some 101⟩, ⟨spec!(n), some 6⟩]⟩,
  ⟨"down", [⟨spec!(n), some 101⟩, ⟨spec!(1), some 2⟩]⟩,
  ⟨"step", [⟨spec!(n), some 101⟩, ⟨spec!(0), some 2⟩]⟩]

theorem decreasing_graph : graph Decreasing = ⟨[("add", ["add"]), ("walk", ["walk", "walk"]),
    ("down", ["step"]), ("step", ["down"]), ("stay", ["stay"])], []⟩ := by
  decreases_graph Decreasing

example : group (graph Decreasing).calls "step" = ["down", "step"] ∧
    group (graph Decreasing).calls "walk" = ["walk"] := by
  rw [decreasing_graph]; decide +kernel

/-! ## The measures written by hand -/

theorem add_measure : (translate Decreasing decls "add").map Measure.tuple =
    .ok ⟨_, _, TotalRecursion.Sum.Add.measure ()⟩ := by
  decreases_measure Decreasing decls "add" decreasing_graph

theorem walk_measure : (translate Decreasing decls "walk").map Measure.tuple =
    .ok ⟨_, _, TotalRecursion.Walk.Walk.measure ()⟩ := by
  decreases_measure Decreasing decls "walk" decreasing_graph

theorem down_measure : (translate Decreasing decls "down").map Measure.tuple =
    .ok ⟨_, _, TotalRecursion.Mutual.Down.measure .down⟩ := by
  decreases_measure Decreasing decls "down" decreasing_graph

theorem step_measure : (translate Decreasing decls "step").map Measure.tuple =
    .ok ⟨_, _, TotalRecursion.Mutual.Down.measure .step⟩ := by
  decreases_measure Decreasing decls "step" decreasing_graph

/-! ## Accepted and refused -/

def read (C : Contract) (D : List Clause) (f : String) : String :=
  match translate C D f with
  | .ok M => M.toStr
  | .error e => e.toStr

/-- info: ["(y)", "(m, n)", "(n, 1)", "(n, 0)", "stay has no `decreases` clause"] -/
#guard_msgs in
#eval ["add", "walk", "down", "step", "stay"].map (read Decreasing decls)

/-- `add`, decreasing the components `es`. -/
def add (es : List SpecExpr) : String := read Decreasing [⟨"add", es.map (⟨·, none⟩)⟩] "add"

/--
info: decreases: nope is not a function of the contract
add has two `decreases` clauses
add: a `decreases` clause needs a component
add: component 1 of `decreases` is a bool, not a uint
add: component 2 of `decreases` is a int, not a uint
add: component 2 of `decreases` reads the return variable r
add: component 1 of `decreases` reads the return variable \result
add: component 1 of `decreases` reads `\old`; it is read at entry
add: component 1 of `decreases`: unknown name q
step is mutually recursive with down, and has no `decreases` clause
down decreases 1 component(s), step of the same recursive group 2
-/
#guard_msgs in
#eval IO.println <| "\n".intercalate [
  read Decreasing [⟨"nope", [⟨spec!(y), none⟩]⟩] "nope",
  read Decreasing [⟨"add", [⟨spec!(y), none⟩]⟩, ⟨"add", [⟨spec!(x), none⟩]⟩] "add",
  add [], add [spec!(y == 0)], add [spec!(y), spec!(-1)], add [spec!(x), spec!(r)],
  add [spec!(\result)], add [spec!(\old(y))], add [spec!(q)],
  read Decreasing [⟨"down", [⟨spec!(n), none⟩]⟩] "down",
  read Decreasing [⟨"down", [⟨spec!(n), none⟩]⟩, ⟨"step", [⟨spec!(n), none⟩, ⟨spec!(0), none⟩]⟩]
    "down"]

def Calls : Contract := contract!{
  uint total; mapping(address => uint) bal;
  function f(uint i) returns (uint r) { if (i == 0) { return 0; } return g(i - 1); }
  function g(uint i) returns (uint r) { try this.f(i) returns (uint q) { r = q; } catch { } }
  function h(uint[] memory xs, uint i) returns (uint r) {
    if (i == xs.length) { return 0; }
    return h(xs, i + 1);
  }
  function k(function(uint) returns (uint) fp, uint i) returns (uint r) { r = fp(i); r = k(fp, i); }
  function l(uint i) returns (function(uint) returns (uint) fp) { fp = m; uint z = fp(i - 1); }
  function m(uint i) returns (uint r) { function(uint) returns (uint) q = l(i); return m(i - 1); }
  function once(uint[] memory xs) returns (uint r) { return h(xs, 0); }
}

/--
info: (xs.length - i, total + bal[i], msg.value)
g: try .f(…) names no function, so the recursive group cannot be read
k: the call through the variable fp names no function, so the recursive group cannot be read
l: the call through the variable fp names no function, so the recursive group cannot be read
once is not recursive: it takes no `decreases` clause
h: reference parameter xs needs a data location
-/
#guard_msgs in
#eval IO.println <| "\n".intercalate [
  read Calls [⟨"h", [⟨spec!(xs.length - i), none⟩, ⟨spec!(total + bal[i]), none⟩,
    ⟨spec!(msg.value), none⟩]⟩] "h",
  read Calls [⟨"f", [⟨spec!(i), none⟩]⟩] "f",
  read Calls [⟨"k", [⟨spec!(i), none⟩]⟩] "k",
  read Calls [⟨"m", [⟨spec!(i), none⟩]⟩] "m",
  read Calls [⟨"once", [⟨spec!(1), none⟩]⟩] "once",
  read { Calls with funs := Calls.funs.map fun (f, d) => (f, { d with paramLocs := [] }) }
    [⟨"h", [⟨spec!(i), none⟩]⟩] "h"]

/-- info: 'Solidity.DecreasesSpec.translate_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translate_eval

/-- info: 'Solidity.DecreasesSpec.translate_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translate_group

end Solidity.Examples.DecreasesSpec
