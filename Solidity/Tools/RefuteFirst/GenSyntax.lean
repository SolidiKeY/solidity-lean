import Solidity.Tools.RefuteFirst.Gen

/-!
# Refute-first: generators of syntax

Syntax is drawn to a bounded depth over a few names, so that programs read and write the
same variables.
-/

namespace Solidity.Tools.RefuteFirst

/-! ## Syntax -/

/-- The value variables of the contracts drawn, and their types. -/
def varPool : List (String × PrimTy) := [("x", .uint), ("y", .uint), ("b", .bool), ("z", .int)]

/-- A literal of `p`. -/
def genLit (p : PrimTy) : Gen RawExpr := do
  match p with
  | .bool => return .bool ((← randBelow 2) = 0)
  | _ => return .num (← pickD 0 [0, 1, 2, 3, 7, 255, 2 ^ 255 - 1])

/-- An expression of type `p` over the variables `vs`, at most `n` levels deep. -/
def genTyped (vs : List (String × PrimTy)) : Nat → PrimTy → Gen RawExpr
  | 0, p => do
    let names := (vs.filter (·.2 = p)).map (·.1)
    if names.isEmpty || (← randBelow 3) = 0 then genLit p
    else return .name (← pickD "x" names)
  | n + 1, p => do
    if (← randBelow 3) = 0 then genTyped vs 0 p else
    match p with
    | .bool =>
      match ← randBelow 4 with
      | 0 => return .unop .not (← genTyped vs n .bool)
      | 1 => return .binop (← pickD .and [.and, .or]) (← genTyped vs n .bool) (← genTyped vs n .bool)
      | _ =>
        return .binop (← pickD .lt [.lt, .le, .gt, .ge, .eqB, .neB])
          (← genTyped vs n .uint) (← genTyped vs n .uint)
    | _ =>
      return .binop (← pickD .add [.add, .sub, .mul, .div, .mod])
        (← genTyped vs n p) (← genTyped vs n p)

/-- A statement of the scalar fragment without blocks: an assignment, a guard, a revert. -/
def genSimple (vs : List (String × PrimTy)) (n : Nat) : Gen RawStmt := do
  let (x, p) ← pickD ("x", .uint) vs
  match ← randBelow 7 with
  | 0 => return .require (← genTyped vs 1 .bool)
  | 1 => return .assert (← genTyped vs 1 .bool)
  | 2 => return .revert
  | 3 => return .delete (.name x)
  | _ => return .assign (.name x) (← genTyped vs (min n 2) p)

/-- A statement of the scalar fragment, its branches and blocks at most `n` levels deep. -/
def genStmt (vs : List (String × PrimTy)) : Nat → Gen RawStmt
  | 0 => genSimple vs 1
  | n + 1 => do
    match ← randBelow 6 with
    | 0 =>
      let t ← times 1 (genStmt vs n)
      let e ← times (← randBelow 2) (genStmt vs n)
      return .ite (← genTyped vs 1 .bool) t e
    | 1 => return .block (← times 2 (genStmt vs n))
    | _ => genSimple vs (n + 1)

/-- Any expression at most `n` levels deep, typed or not: every constructor. -/
def genRaw : Nat → Gen RawExpr
  | 0 => do
    match ← randBelow 4 with
    | 0 => return .num (← randBelow 4)
    | 1 => return .bool true
    | 2 => return .env .msgSender
    | _ => return .name (← pickD "x" ["x", "y", "b", "se1"])
  | n + 1 => do
    match ← randBelow 14 with
    | 0 => return .field (← genRaw n) "f"
    | 1 => return .index (← genRaw n) (← genRaw n)
    | 2 => return .binop (← pickD .add [.add, .and, .lt, .addW]) (← genRaw n) (← genRaw n)
    | 3 => return .unop (← pickD .neg [.neg, .not, .toInt]) (← genRaw n)
    | 4 => return .ternary (← genRaw n) (← genRaw n) (← genRaw n)
    | 5 => return .incDec (← pickD .preInc [.preInc, .postDec]) (← genRaw n)
    | 6 => return .newArr (.array (.named "uint")) (← genRaw n)
    | 7 => return .call "f" (← upTo3 (genRaw n))
    | 8 => return .modular .addmod (← genRaw n) (← genRaw n) (← genRaw n)
    | 9 => return .named "f" ["p", "q"] (← upTo3 (genRaw n))
    | 10 => return .tuple (← upTo3 (genRaw n))
    | 11 => return .assign (← genRaw n) (← genRaw n)
    | 12 => return .opAssign .add (← genRaw n) (← genRaw n)
    | _ => genRaw n

/-- The direct subexpressions. -/
def subExprs : RawExpr → List RawExpr
  | .field e _ | .unop _ e | .incDec _ e | .newArr _ e => [e]
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => [a, b]
  | .ternary a b c | .modular _ a b c => [a, b, c]
  | .call _ es | .named _ _ es | .tuple es => es
  | _ => []

instance : Arb RawExpr := .ofGen (fun n => genRaw (min n 3)) subExprs

/-- Any statement at most `n` levels deep, with the constructors the elaborator's helpers
distinguish: declarations, blocks, branches, returns, `try` and loops. -/
def genRawStmt : Nat → Gen RawStmt
  | 0 => do
    let x ← pickD "x" ["x", "y", "se1"]
    let e ← genRaw 1
    match ← randBelow 12 with
    | 0 => return .ret none
    | 1 | 2 => return .ret (some e)
    | 3 => return .decl (.named "uint") x (some e)
    | 4 => return .declStorage (.array (.named "uint")) x (some e)
    | 5 => return .declMemory (.array (.named "uint")) x none
    | 6 => return .declPush (.named "uint") x e
    | 7 => return .send (some (.named "bool")) (.name x) e (.num 1) false
    | 8 => return .tupleDecl [some (.named "uint", x), none, some (.named "uint", "y")] e
    | 9 => return .require e
    | 10 => return .call (.name "f") [e]
    | _ => return .assign (.name x) e
  | n + 1 => do
    let e ← genRaw 1
    match ← randBelow 9 with
    | 0 | 1 => return .ite e (← upTo3 (genRawStmt n)) (← upTo3 (genRawStmt n))
    | 2 | 3 => return .block (← upTo3 (genRawStmt n))
    | 4 => return .unchecked (← upTo3 (genRawStmt n))
    | 5 => return .checked .checking (← upTo3 (genRawStmt n))
    | 6 =>
      return .tryCall e "g" [e] [(.named "uint", "v")] (← upTo3 (genRawStmt n)) (← upTo3 (genRawStmt n))
        (some "c") (← upTo3 (genRawStmt n)) (← upTo3 (genRawStmt n))
    | 7 => return .whileLoop {} e (← upTo3 (genRawStmt n))
    | _ => genRawStmt n

/-- The statement's own blocks as shorter statements, then its expressions shrunk. -/
def shrinkStmt : RawStmt → List RawStmt
  | .ite c t e => t ++ e ++ (shrinkList (fun _ => []) t).map (.ite c · e) ++
      (shrinkList (fun _ => []) e).map (.ite c t ·) ++ (subExprs c).map (.ite · t e)
  | .block b => b ++ (shrinkList (fun _ => []) b).map .block
  | .unchecked b => b ++ (shrinkList (fun _ => []) b).map .unchecked
  | .checked o b => b ++ (shrinkList (fun _ => []) b).map (.checked o)
  | .whileLoop s c b => b ++ (shrinkList (fun _ => []) b).map (.whileLoop s c)
  | .assign l r => (subExprs r).map (.assign l)
  | .require c => .require (.bool false) :: (subExprs c).map .require
  | .assert c => .assert (.bool false) :: (subExprs c).map .assert
  | .ret (some e) => .ret none :: (subExprs e).map (.ret <| some ·)
  | _ => []

instance : Arb RawStmt := .ofGen (fun n => genRawStmt (min n 2)) shrinkStmt

/-! ## Contracts and the elaborator's inputs -/

/-- A function without parameters, returns or modifiers. -/
def plainFun (body : List RawStmt) : FunDecl := { params := [], body }

/-- The contract of these variables and functions, if its well-formedness checks pass. -/
def contractOf (vars : List (Name × Ty)) (funs : List (Name × FunDecl)) : Option Contract :=
  if ok : (vars.all fun nt => nt.2.okDeep) = true then
    if nodup : Semantics.nodupKeysB vars = true then
      some { vars, funs, vars_ok := ok, vars_nodup := nodup }
    else none
  else none

/-- A contract with some of the pooled variables and up to two functions of random
scalar bodies, `f` and `g`. -/
def genContract (n : Nat) : Gen Contract := do
  let k ← randBelow varPool.length
  let vs := varPool.take (k + 1)
  let bodies ← times (1 + (← randBelow 2)) (do times (1 + (← randBelow 3)) (genStmt vs (min n 2)))
  return (contractOf (vs.map fun (x, p) => (x, .prim p))
    (["f", "g"].zip (bodies.map plainFun))).getD { vars := [] }

instance : Arb Contract where
  gen n := do return some (← genContract n)
  shrink C := (shrinkList (fun (f, d) => (shrinkList shrinkStmt d.body).map (f, plainFun ·)) C.funs).map
    fun fs => { C with funs := fs }
  text C := s!"contract of {(repr C.vars).pretty 200} with " ++
    "; ".intercalate (C.funs.map fun (f, d) => s!"{f}: {(repr d.body).pretty 200}")

/-- A function with an optional parameter and return, and any body. -/
instance : Arb FunDecl where
  gen n := do
    let params ← pickD [] [[], [("p", .prim .uint)]]
    let rets ← pickD [] [[], [("r", .prim .uint)]]
    return some { params, rets, body := ← upTo3 (genRawStmt (min n 2)) }
  shrink d := (shrinkList shrinkStmt d.body).map fun b => { d with body := b }
  text d := s!"function({(repr d.params).pretty 200}) returns ({(repr d.rets).pretty 200}) " ++
    (repr d.body).pretty 200

instance : Arb LocalTy := .ofList [.val .uint, .val .bool, .val .int, .val .uint 8, .mem (.array (.prim .uint))]

/-- A scope over the contract's functions `funs`. -/
instance : Arb ElabScope where
  gen n := do
    let funs := (← genContract n).funs
    return some { funs, top := (← randBelow 2) = 0, unchecked := (← randBelow 4) = 0 }
  text sc := s!"scope top := {sc.top}, unchecked := {sc.unchecked}, functions {sc.funs.map (·.1)}"

instance : Arb CallMemo where
  gen _ := pure (some {})
  text _ := "the empty memo"
/-- The memo by the keys of its bodies; the bodies are not printed. -/
instance : Obs CallMemo := ⟨fun m => (repr (m.starts, m.bodies.map (·.1))).pretty 200⟩

/-- The production fresh names, or a file's own. -/
instance : Arb FreshNames where
  gen _ := oneOf [.ofPrefixes "se" "sp" "ie" "mv", .ofPrefixes "tmp" "ref" "idx" "mref"]
  text N := s!"fresh names like {N.name "se" 1}"

end Solidity.Tools.RefuteFirst
