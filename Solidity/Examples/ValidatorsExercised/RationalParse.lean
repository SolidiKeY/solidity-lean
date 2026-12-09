import Solidity.Correctness.Frontend.ValidatorsExercised.RationalParse

/-! Controls for `parseRational_spec` and `sourceLiterals`: accepted spellings
(hex, underscores, fractions, `E`/`e` and negative exponents), refusals, and the
`YulLiteral`/`Literal` node readers. The readers run on well-founded string
loops, so value controls are evaluated (`#guard`); the theorems are used below. -/
namespace Solidity.Examples.ValidatorsExercised.RationalParse
open Lean Solidity.Frontend Solidity.Frontend.ValidatorsExercised
open TryPanicSourcePlan (unsignedText? literal?)

def val (s : String) : Option (Int × Nat) := (parseRational s).map fun q => (q.num, q.den)
def node (kind sort value : String) : Json :=
  Json.mkObj [("nodeType", kind), ("kind", sort), ("value", value)]

-- hex, underscores
#guard val "0x1F" == some (31, 1) && val "0X_ff" == some (255, 1) && val "1_000" == some (1000, 1)
-- a bare `0x` is NOT refused by `parseRational` (empty digit list, value 0); `unsignedText?` refuses it
#guard val "0x" == some (0, 1)
-- fractions, `E`/`e`, negative exponents, the zero mantissa before the bound
#guard val "1.5" == some (3, 2) && val "2.50" == some (5, 2) && val "1e3" == some (1000, 1)
#guard val "25E-1" == some (5, 2) && val "1.5e1" == some (15, 1) && val "0e5000" == some (0, 1)
-- refusals: empty, bad digits, oversized exponent, repeated point or exponent
#guard val "" == none && val "0xg" == none && val "12a" == none && val "." == none
#guard val "1e4097" == none && val "1e-4097" == none && val "1.2.3" == none && val "1e2e3" == none
-- the narrow reader: even-width hex or plain decimal only
#guard unsignedText? "42" == some 42 && unsignedText? "0x01" == some 1
#guard unsignedText? "" == none && unsignedText? "0x" == none && unsignedText? "0x1" == none
#guard unsignedText? "1_0" == none && unsignedText? "1e3" == none && unsignedText? "0xzz" == none
-- `YulLiteral` and `Literal` nodes: kind, sort and spelling are all checked
#guard (literal? (node "YulLiteral" "number" "0x11")).map (·.val) == some 17
#guard (TryPanicSourceCaller.argument? (node "Literal" "number" "7")).map (·.val) == some 7
#guard (literal? (node "Literal" "number" "7")).isNone
#guard (TryPanicSourceCaller.argument? (node "YulLiteral" "number" "7")).isNone
#guard (literal? (node "YulLiteral" "string" "7")).isNone
#guard (literal? (node "YulLiteral" "number" "1.5")).isNone

/-- `parseRational_spec` is clause 9 of `RationalChecks`, word for word. -/
example (h : Interfaces.FrontendValidation.RationalChecks) : Interfaces.FrontendValidation.RationalChecks :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    parseRational_spec⟩
example {s : String} {q : Q} (h : parseRational s = some q) : 0 < q.den ∧ 0 ≤ q.num :=
  ⟨(parseRational_spec s q h).1.1, (parseRational_spec s q h).2.1⟩
example {s : String} {n : Nat} (h : unsignedText? s = some n) : parseRational s = some (Q.ofInt n) :=
  (sourceLiterals.1 s n h).1
example {j : Json} {v} (h : literal? j = some v) : J.kind j = "YulLiteral" :=
  (sourceLiterals.2 _ _ (.head _) j v h).1

/-- info: 'Solidity.Frontend.ValidatorsExercised.parseRational_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms parseRational_spec
/-- info: 'Solidity.Frontend.ValidatorsExercised.sourceLiterals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sourceLiterals

end Solidity.Examples.ValidatorsExercised.RationalParse
