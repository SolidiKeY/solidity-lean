import Solidity.Correctness.Lowering.Total.Decode.Calls

namespace Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
/-- Checkedness at each structural typed-expression path. -/
abbrev Mode := List Nat → Bool
/-- Descend a structural slot independently of evaluation order. -/
def Mode.child (m : Mode) (i : Nat) : Mode := fun path => m (i :: path)
/-- Assemble a node without imposing its mode on any structural child. -/
def Mode.node (checked : Bool) (children : Nat → Mode) : Mode | [] => checked | i :: path => children i path
theorem Mode.node_root (b : Bool) (cs : Nat → Mode) : Mode.node b cs [] = b := rfl
theorem Mode.child_node (b : Bool) (cs : Nat → Mode) (i : Nat) : (Mode.node b cs).child i = cs i := rfl
/-- A subtree retains all of its own descendant modes, independent of its parent. -/
def Mode.at (m : Mode) (path : List Nat) : Mode := fun suffix => m (path ++ suffix)
/-- Install an entire child mode at a structural path, retaining every sibling branch.
This constructs mode data only; an actual occurrence is still required for placement. -/
def Mode.replace (m : Mode) (path : List Nat) (subtree : Mode) : Mode :=
  match path with
  | [] => subtree
  | i :: rest => Mode.node (m []) fun j =>
      if j = i then (m.child i).replace rest subtree else m.child j
/-- The selected suffix is exactly the supplied complete mode, including all descendants. -/
theorem Mode.replace_at (m : Mode) (path : List Nat) (subtree : Mode) :
    (m.replace path subtree).at path = subtree := by
  induction path generalizing m with
  | nil => rfl
  | cons i rest ih =>
    funext suffix
    simpa [Mode.replace, Mode.at, Mode.node] using congrFun (ih (m.child i)) suffix
/-- Installing below a child leaves the current node flag unchanged. -/
theorem Mode.replace_root (m : Mode) (i : Nat) (path : List Nat) (subtree : Mode) :
    m.replace (i :: path) subtree [] = m [] := rfl
/-- A different immediate branch retains its entire mode, not merely its root flag. -/
theorem Mode.replace_child_ne (m : Mode) (i j : Nat) (path : List Nat) (subtree : Mode)
    (different : j ≠ i) : (m.replace (i :: path) subtree).child j = m.child j := by
  funext suffix
  simp [Mode.replace, Mode.child, Mode.node, different]
/-- Installation below a shared prefix is exactly local installation in that suffix mode. -/
theorem Mode.replace_at_prefix (m : Mode) (stem path : List Nat) (subtree : Mode) :
    (m.replace (stem ++ path) subtree).at stem = (m.at stem).replace path subtree := by
  induction stem generalizing m with
  | nil => rfl
  | cons i rest ih =>
    funext suffix
    simpa [Mode.replace, Mode.at, Mode.node] using congrFun (ih (m.child i)) suffix
/-- Divergent branches below any common stem retain complete modes independently.
No claim is made for overlapping paths or for existence of a typed occurrence. -/
theorem Mode.replace_at_diverge (m : Mode) (stem left right : List Nat)
    (i j : Nat) (subtree : Mode) (different : j ≠ i) :
    (m.replace (stem ++ i :: left) subtree).at (stem ++ j :: right) =
      m.at (stem ++ j :: right) := by
  induction stem generalizing m with
  | nil =>
    exact congrArg (fun mode => mode.at right) (Mode.replace_child_ne m i j left subtree different)
  | cons k rest ih =>
    funext suffix
    simpa [Mode.replace, Mode.at, Mode.node] using congrFun (ih (m.child k)) suffix
end Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
