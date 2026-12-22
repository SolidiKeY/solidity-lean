import Solidity.Tools.RefuteFirst.Gen

/-!
# Testers built by hand

A planted falsehood for each combinator and each family of values, beside true statements:
`true` says that `Tester.check` refuted it.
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

end Solidity.Tools.RefuteFirst.GenTest
