import Solidity.Tools.RefuteFirst.Gen

/-!
# Testers built by hand

A planted falsehood for each combinator and each generator of `Gen`, beside true statements:
`true` says that `Tester.check` refuted it. The last test tells an instance that held from
one with an untested part.
-/

namespace Solidity.Tools.RefuteFirst.GenTest

open Solidity

/-- Whether 200 cases refute `p`. -/
def refutes {p : Prop} (t : Tester p) : Bool := (t.check 1 200 6).witness.isSome

/-- info: [true, false, true, false, true] -/
#guard_msgs in
#eval [
  refutes (p := ∀ a b : Nat, a - b + b = a) (.all fun _ => .all fun _ => .leaf _),
  refutes (p := ∀ a b : Nat, a + b = b + a) (.all fun _ => .all fun _ => .leaf _),
  refutes (p := ∀ a : Nat, a < 100 → a * 2 < 3) (.all fun _ => .imp fun _ => .leaf _),
  -- the premise is never drawn, so nothing is claimed
  refutes (p := ∀ a : Nat, a = 12345678901 → False) (.all fun _ => .imp fun _ => .leaf _),
  refutes (p := (fun a : Nat => a + 1) = fun a => a * 2) (.eqFun fun _ => .eqObs _ _)]

/-- info: [true, true, true, false] -/
#guard_msgs in
#eval [
  refutes (p := ∀ xs : List Int, xs.length < 3) (.all fun _ => .leaf _),
  refutes (p := ∀ v : PrimTy.bool.Denote, v = true) (.all fun v => .leaf (@Eq Bool v true)),
  refutes (p := ∀ (H : HTy) (_ : Heap H), H.length ≤ 2) (.all fun _ => .all fun _ => .leaf _),
  refutes (p := ∀ xs : List Nat, xs.reverse.reverse = xs) (.all fun _ => .leaf _)]

/-- Whether 200 cases refute that all values of `α` print the same. -/
def varies (α : Type) [Arb α] : Bool :=
  refutes (p := ∀ a b : α, Arb.text a = Arb.text b) (.all fun _ => .all fun _ => .leaf _)

/-- One state variable. -/
def one : Contract := { vars := [("x", .prim .uint)] }
/-- Three arrays in memory. -/
def arrays : HTy := [.array (.prim .uint), .array (.prim .uint), .array (.prim .uint)]

/-- info: [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval [varies Nat, varies Int, varies Bool, varies String, varies PrimTy, varies (Fin 4),
  varies PrimTy.uint.Denote, varies PrimTy.int.Denote, varies (Nat × Bool), varies (Option Bool),
  varies (List Nat), varies (Array Nat), varies Ty, varies RefTy, varies (Storage one),
  varies (State one []), varies (HRef arrays (.array (.prim .uint)))]

/-- info: [true, true, false] -/
#guard_msgs in
#eval [
  varies (MVal arrays (.prim .uint)), varies (MVal arrays (.ref (.array (.prim .uint)))),
  -- there is only one
  varies Unit]

/-- Numbers above 2, drawn with the proof. -/
local instance : Arb {n : Nat // 2 < n} where
  gen n := do return some ⟨3 + (← randBelow (n + 1)), by omega⟩
  text n := toString n.1

/-- info: [true, true, true, false, true, false, true, false, true, false] -/
#guard_msgs in
#eval [
  -- `and`: the right side, the left side, and the right side when the left is discarded
  refutes (p := ∀ a : Nat, a ≤ a + 1 ∧ a < 3) (.all fun _ => .and (.leaf _) (.leaf _)),
  refutes (p := ∀ a : Nat, a < 3 ∧ a ≤ a + 1) (.all fun _ => .and (.leaf _) (.leaf _)),
  refutes (p := ∀ a : Nat, (a = 12345678901 → False) ∧ a < 3)
    (.all fun _ => .and (.imp fun _ => .leaf _) (.leaf _)),
  refutes (p := ∀ a : Nat, a ≤ a + 1 ∧ 0 ≤ a) (.all fun _ => .and (.leaf _) (.leaf _)),
  refutes (p := ∀ a : Nat, a < 2 ∨ a = 3) (.all fun _ => .or (.leaf _) (.leaf _)),
  refutes (p := ∀ a : Nat, a < 2 ∨ 2 ≤ a) (.all fun _ => .or (.leaf _) (.leaf _)),
  refutes (p := ∀ a : Nat, a < 5 → a < 3) (.leafAll _ (.all fun _ => .imp fun _ => .leaf _)),
  refutes (p := ∀ a : Nat, a < 5 → a < 9) (.leafAll _ (.all fun _ => .imp fun _ => .leaf _)),
  refutes (p := ∀ a : Nat, 2 < a → a = 3) (.allSub fun _ _ => .leaf _),
  refutes (p := ∀ a : Nat, 2 < a → a ≠ 0) (.allSub fun _ _ => .leaf _)]

/-- How many of 200 cases held, with none refuted. -/
def held {p : Prop} (t : Tester p) : Option Nat :=
  let r := t.check 1 200 6
  if r.witness.isSome then none else some (r.tried - r.discarded)

/-- info: [some 200, some 0, some 0, some 0, some 200] -/
#guard_msgs in
#eval [
  held (p := ∀ a : Nat, a ≤ a + 1 ∧ 0 ≤ a) (.all fun _ => .and (.leaf _) (.leaf _)),
  -- a side that was never tested, on the left, on the right, on both
  held (p := ∀ a : Nat, (a = 12345678901 → a = 0) ∧ 0 ≤ a)
    (.all fun _ => .and (.imp fun _ => .leaf _) (.leaf _)),
  held (p := ∀ a : Nat, 0 ≤ a ∧ (a = 12345678901 → a = 0))
    (.all fun _ => .and (.leaf _) (.imp fun _ => .leaf _)),
  held (p := ∀ a : Nat, (a = 12345678901 → a = 0) ∧ (a = 12345678901 → a = 0))
    (.all fun _ => .and (.imp fun _ => .leaf _) (.imp fun _ => .leaf _)),
  -- one side is enough for a disjunction
  held (p := ∀ a : Nat, a < 2 ∨ 2 ≤ a) (.all fun _ => .or (.leaf _) (.leaf _))]

end Solidity.Tools.RefuteFirst.GenTest
