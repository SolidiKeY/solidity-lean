import Solidity.Frontend.SolcJson.ConstValTotal

/-! Agreement of the total `ConstValTotal.constVal` with the partial
`Frontend.constVal` on inline nodes of every kind, operator and refusal, and
kernel-checked uses of the defining equations and canonicality lemmas. The
partial definition is opaque to the kernel, so agreement is evaluated. -/
namespace Solidity.Examples.FrontendValidation.ConstValTotal
open Lean (Json)
open Solidity.Frontend
open Solidity.Frontend.SolcJson (ConstValTotal.constVal)
open Solidity.Frontend.SolcJson.ConstValTotal hiding constVal

def lit (v : String) : Json := Json.mkObj [("nodeType", "Literal"), ("value", .str v)]
def unit (v u : String) : Json :=
  Json.mkObj [("nodeType", "Literal"), ("value", .str v), ("subdenomination", .str u)]
def tup (cs : Array Json) : Json := Json.mkObj [("nodeType", "TupleExpression"), ("components", .arr cs)]
def un (op : String) (a : Json) : Json :=
  Json.mkObj [("nodeType", "UnaryOperation"), ("operator", .str op), ("subExpression", a)]
def bin (op : String) (a b : Json) : Json :=
  Json.mkObj [("nodeType", "BinaryOperation"), ("operator", .str op), ("leftExpression", a), ("rightExpression", b)]

/-- Both definitions on each node: do they agree, and the total result. -/
def both (js : List Json) : List (Bool × Option (Int × Nat)) :=
  js.map fun j => (Frontend.constVal j == ConstValTotal.constVal j,
    (ConstValTotal.constVal j).map fun q => (q.num, q.den))

/-- info: [(true, some (5, 1)), (true, some (255, 1)), (true, some (3, 2)), (true, some (1, 500)), (true, some (1000, 1)), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [lit "5", lit "0xff", lit "1.5", lit "2e-3", lit "1_000", lit "x"]

/-- info: [(true, some (2000000000, 1)), (true, some (172800, 1)), (true, some (1500000000000000000, 1)), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [unit "2" "gwei", unit "2" "days", unit "1.5" "ether", unit "2" "parsecs"]

/-- info: [(true, some (7, 1)), (true, some (7, 1)), (true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [tup #[lit "7"], tup #[tup #[lit "7"]], tup #[], tup #[lit "1", lit "2"],
  Json.mkObj [("nodeType", "TupleExpression")]]

/-- info: [(true, some (-5, 1)), (true, some (-3, 2)), (true, some (-6, 1)), (true, some (4, 1)), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [un "-" (lit "5"), un "-" (lit "1.5"), un "~" (lit "5"),
  un "~" (un "-" (lit "5")), un "~" (lit "1.5"), un "!" (lit "5")]

/-- info: [(true, some (5, 1)), (true, some (-1, 1)), (true, some (6, 1)), (true, some (7, 2)), (true, some (7, 1)), (true, some (1, 2)), (true, some (-1, 1)), (true, some (1, 1))] -/
#guard_msgs (whitespace := lax) in #eval both [bin "+" (lit "2") (lit "3"), bin "-" (lit "2") (lit "3"),
  bin "*" (lit "2") (lit "3"), bin "/" (lit "7") (lit "2"),
  bin "*" (bin "/" (lit "7") (lit "2")) (lit "2"), bin "%" (lit "7.5") (lit "1"),
  bin "%" (un "-" (lit "7")) (lit "3"), bin "%" (lit "7") (un "-" (lit "3"))]

/-- info: [(true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [bin "/" (lit "1") (lit "0"), bin "%" (lit "1") (lit "0"),
  bin "%" (lit "1.5") (lit "0")]

/-- info: [(true, some (1024, 1)), (true, some (1, 8)), (true, some (9, 4)), (true, some (1, 1)), (true, some (0, 1)), (true, some (-1, 1)), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [bin "**" (lit "2") (lit "10"), bin "**" (lit "2") (un "-" (lit "3")),
  bin "**" (lit "1.5") (lit "2"), bin "**" (lit "7") (lit "0"), bin "**" (lit "0") (un "-" (lit "1")),
  bin "**" (un "-" (lit "1")) (lit "3"), bin "**" (lit "2") (lit "4097"), bin "**" (lit "2") (lit "0.5")]

/-- info: [(true, some (8, 1)), (true, some (14, 1)), (true, some (6, 1)), (true, some (10, 1)), (true, some (-2, 1)), (true, some (-11, 1)), (true, some (6, 1)), (true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [bin "&" (lit "12") (lit "10"), bin "|" (lit "12") (lit "10"),
  bin "^" (lit "12") (lit "10"), bin "&" (un "-" (lit "2")) (lit "10"),
  bin "|" (un "-" (lit "4")) (lit "10"), bin "^" (un "-" (lit "2")) (lit "11"),
  bin "^" (un "-" (lit "3")) (un "-" (lit "5")), bin "&" (lit "1.5") (lit "1"),
  bin "|" (lit "1") (lit "1.5"), bin "^" (lit "1.5") (lit "1.5")]

/-- info: [(true, some (8, 1)), (true, some (-8, 1)), (true, some (0, 1)), (true, none), (true, none), (true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [bin "<<" (lit "1") (lit "3"), bin "<<" (un "-" (lit "1")) (lit "3"),
  bin "<<" (lit "0") (lit "5000"), bin "<<" (lit "1") (lit "4097"),
  bin "<<" (lit "1") (lit "4294967296"), bin "<<" (lit "0") (lit "4294967296"),
  bin "<<" (lit "1") (un "-" (lit "1")), bin "<<" (lit "1.5") (lit "1")]

/-- info: [(true, some (2, 1)), (true, some (-3, 1)), (true, some (0, 1)), (true, some (-1, 1)), (true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [bin ">>" (lit "8") (lit "2"), bin ">>" (un "-" (lit "9")) (lit "2"),
  bin ">>" (lit "8") (lit "5000"), bin ">>" (un "-" (lit "8")) (lit "5000"),
  bin ">>" (lit "8") (lit "4294967296"), bin ">>" (lit "8") (un "-" (lit "1")),
  bin ">>" (lit "8") (lit "0.5")]

/-- info: [(true, none), (true, none), (true, none), (true, none), (true, none), (true, none), (true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [.null, .str "Literal", Json.mkObj [], Json.mkObj [("nodeType", "Identifier")],
  Json.mkObj [("nodeType", "Literal")], Json.mkObj [("nodeType", "UnaryOperation"), ("operator", "-")],
  Json.mkObj [("nodeType", "BinaryOperation"), ("operator", "+"), ("leftExpression", lit "1")],
  bin "==" (lit "1") (lit "1"), Json.mkObj [("nodeType", "UnaryOperation"), ("subExpression", lit "1")]]

/-- info: [(true, some (10, 1)), (true, some (-2, 1)), (true, some (-11, 1)), (true, some (-8, 1)), (true, some (-1, 1)), (true, none), (true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [bin "&" (lit "10") (un "-" (lit "2")),
  bin "|" (lit "10") (un "-" (lit "4")), bin "^" (lit "11") (un "-" (lit "2")),
  bin "&" (un "-" (lit "3")) (un "-" (lit "6")), bin "|" (un "-" (lit "3")) (un "-" (lit "6")),
  bin ">>" (lit "1.5") (lit "1"), un "-" (lit "x"), bin "+" (lit "1") (lit "x"), bin "+" (lit "x") (lit "1")]

#guard Frontend.constVal (bin "<<" (lit "1") (lit "4096")) == ConstValTotal.constVal (bin "<<" (lit "1") (lit "4096"))
#guard (ConstValTotal.constVal (bin "<<" (lit "1") (lit "4096"))).any fun q => q.num == 2 ^ 4096 && q.den == 1

/-- info: [(true, some (1, 1)), (true, some (0, 1)), (true, some (7, 1)), (true, none), (true, none), (true, none), (true, none)] -/
#guard_msgs (whitespace := lax) in #eval both [bin ">>" (lit "8") (lit "3"), bin ">>" (lit "8") (lit "4"),
  Json.mkObj [("nodeType", "Literal"), ("value", "7"), ("subdenomination", .null)],
  Json.mkObj [("nodeType", "BinaryOperation"), ("operator", "+"), ("rightExpression", lit "1")],
  Json.mkObj [("nodeType", "BinaryOperation"), ("leftExpression", lit "1"), ("rightExpression", lit "1")],
  Json.mkObj [("nodeType", "TupleExpression"), ("components", .null)],
  Json.mkObj [("nodeType", "TupleExpression"), ("components", lit "1")]]

/-! Kernel-checked uses. -/

example {j : Json} {q : Q} (h : ConstValTotal.constVal j = some q) :
    0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := constVal_canonical h
example {j : Json} {q : Q} (h : ConstValTotal.constVal j = some q) : q.den ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (constVal_canonical h).1
example {j : Json} {q : Q} (h : constLiteral j = some q) : Nat.gcd q.num.natAbs q.den = 1 :=
  (constLiteral_canonical h).2
example {a q : Q} (ha : 0 < a.den ∧ Nat.gcd a.num.natAbs a.den = 1)
    (h : constUnary (some "-") a = some q) : Nat.gcd q.num.natAbs q.den = 1 :=
  (constUnary_canonical ha h).2
example {a b q : Q} (ha : 0 < a.den ∧ Nat.gcd a.num.natAbs a.den = 1)
    (h : constBinary (some "**") a b = some q) : Nat.gcd q.num.natAbs q.den = 1 :=
  (constBinary_canonical ha h).2
example {a e q : Q} (ha : 0 < a.den ∧ Nat.gcd a.num.natAbs a.den = 1) (h : Q.pow a e = some q) :
    0 < q.den := (pow_canonical ha h).1
example {n d : Int} {q : Q} (h : Q.make n d = some q) : d ≠ 0 := (make_canonical h).1
example {s : String} {q : Q} (h : parseRational s = some q) : 0 < q.den :=
  (parseRational_canonical h).1
example : Nat.gcd (Q.ofInt (-6)).num.natAbs (Q.ofInt (-6)).den = 1 := (ofInt_canonical _).2

example {j : Json} (h : J.kind j = "Literal") : ConstValTotal.constVal j = constLiteral j :=
  constVal_literal h
example {j : Json} (h : J.kind j = "TupleExpression") (hc : J.arr? j "components" = some #[]) :
    ConstValTotal.constVal j = none := by
  rw [constVal_tuple h, constComponent?_eq, hc]; rfl
example {j c : Json} (h : J.kind j = "TupleExpression") (hc : J.arr? j "components" = some #[c]) :
    ConstValTotal.constVal j = ConstValTotal.constVal c := by
  rw [constVal_tuple h, constComponent?_eq, hc]; rfl
example {j : Json} (h : J.kind j = "UnaryOperation") (hs : j.getObjVal? "subExpression" = .error "x") :
    ConstValTotal.constVal j = none := by
  rw [constVal_unary h, hs]; rfl
example {j l : Json} (h : J.kind j = "BinaryOperation") (hl : j.getObjVal? "leftExpression" = .ok l)
    (hv : ConstValTotal.constVal l = none) : ConstValTotal.constVal j = none := by
  rw [constVal_binary h, hl]; simp [Except.toOption, hv]
example {j : Json} (h : J.kind j = "Identifier") : ConstValTotal.constVal j = none :=
  constVal_other (by simp [h]) (by simp [h]) (by simp [h]) (by simp [h])
example {j c : Json} (h : constComponent? j = some c) : sizeOf c < sizeOf j :=
  constComponent_sizeOf_lt h
example {j c : Json} {xs : Array Json} (h : J.arr? j "nodes" = some xs) (hm : c ∈ xs) :
    sizeOf c < sizeOf j := arr_sizeOf_lt h hm
example {j v : Json} (h : j.getObjVal? "body" = .ok v) : sizeOf v < sizeOf j := getObjVal_sizeOf_lt h
example (P : Nat → Prop) (s : String) (h : P 0) (hf : ∀ n (c : Char), P n → P (n + c.toNat)) :
    P (String.foldlAux (fun n c => n + c.toNat) s s.endPos 0 0) := foldlAux_inv P _ hf _ _ _ _ h
example : constAnd (-2) 10 = 10 ∧ constOr (-4) 10 = -2 ∧ constXor (-3) (-5) = 6 := by decide

/--
info: 'Solidity.Frontend.SolcJson.ConstValTotal.constVal_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms constVal_canonical

end Solidity.Examples.FrontendValidation.ConstValTotal
