import Solidity.Calculus.Spec
import Solidity.Calculus.CallPatterns.ERC20Ledger

/-! # Token clauses: the data and what each clause says

`token T M supply S` declares the contract's own token: balances in the mapping `M`, supply
in the `uint S`, invariant `sum(M) == S`. `token T at I(a), held H, …` declares another
contract's token, of which this contract holds `H`. A function names its operation on a
token, or none; `Token.ensures` is what it then owes, its operands read on entry. -/
namespace Solidity.TokenSpec
open Semantics CallPatterns
/-- `token T M supply S`. -/
structure OwnToken where (name balances supply : Name)
/-- `token T at I(a), held H, …`. Its line names what is assumed of the other contract. -/
structure ExtToken where
  (name interface : Name) (address : SpecExpr) (held : Name) (assumes : List ProtocolAssumption)
inductive Token where | own (t : OwnToken) | ext (t : ExtToken)
def Token.name : Token → Name | .own t => t.name | .ext t => t.name
/-- The state variables its clauses read. -/
def Token.vars : Token → List Name | .own t => [t.balances, t.supply] | .ext t => [t.held]
inductive Op where
  | moves (amount src dst : SpecExpr) | mints (amount dst : SpecExpr) | burns (amount src : SpecExpr)
structure Clause where (token : Name) (op : Op)
/-- A function's clauses. `abi` is `none` for one no transaction can enter: a native
`FunDecl` drops its visibility, so there it is trusted. An imported one is checked. -/
structure FnClauses where (fn : Name) (abi : Option SourceAbiVisibility) (clauses : List Clause)
def FnClauses.op? (f : FnClauses) (token : Name) : Option Op :=
  (f.clauses.find? (·.token == token)).map (·.op)
structure TokenData where (tokens : List Token) (fns : List FnClauses)
def TokenData.find (s : TokenData) (n : Name) : Option Token := s.tokens.find? (·.name == n)
/-! ## Operands -/
/-- Nothing named `x` is declared, so `this` and `msg` keep their Solidity meaning. -/
def undeclared (C : Contract) (d : FunDecl) (x : Name) : Bool :=
  (C.rootType x).isNone && (d.params ++ d.rets).all (·.1 != x)
def isThis (C : Contract) (d : FunDecl) : SpecExpr → Bool
  | .name x => x == "this" && undeclared C d x
  | _ => false
/-- The value on entry, read in an `ensures`: `\old(e)` unless no statement can change `e`. -/
def atEntry (C : Contract) (d : FunDecl) (e : SpecExpr) : SpecExpr :=
  match e with
  | .num _ | .uintLit _ => e
  | .name x => if d.params.any (·.1 == x) || isThis C d e then e else .old e
  | .field (.name "msg") _ => if undeclared C d "msg" then e else .old e
  | _ => .old e
/-! ## What a clause means -/
private abbrev same (a b : SpecExpr) : SpecExpr := .binop .eqB a b
private abbrev differ (a b : SpecExpr) : SpecExpr := .binop .neB a b
private abbrev both (a b : SpecExpr) : SpecExpr := .binop .and a b
/-- `e == \old(e)`. -/
def kept (e : SpecExpr) : SpecExpr := same e (.old e)
/-- `\forall uint k; k != x₁ && … -> M[k] == \old(M[k])`, for parties `xs`. The binder is
longer than every name it must not capture. -/
def othersKept (M : Name) (xs : List SpecExpr) : SpecExpr :=
  let used := M :: xs.filterMap fun | .name x | .old (.name x) => some x | _ => none
  let k := if "a" ∈ used then "a" ++ String.join used else "a"
  .all .uint k (match xs.map (differ (.name k)) with
    | [] => kept (.index (.name M) (.name k))
    | c :: cs => .imp (cs.foldl both c) (kept (.index (.name M) (.name k))))
/-- An own token's clauses, `v` reading an operand on entry. -/
def OwnToken.ensures (t : OwnToken) (v : SpecExpr → SpecExpr) : Option Op → List SpecExpr
  | some (.moves a x y) =>
    [.binop .le (v a) (was x),
     .imp (differ (v x) (v y))
       (both (same (now x) (.binop .sub (was x) (v a))) (same (now y) (.binop .add (was y) (v a)))),
     .imp (same (v x) (v y)) (same (now x) (was x)),
     othersKept t.balances [v x, v y], kept (.name t.supply)]
  | some (.mints a x) =>
    [same (now x) (.binop .add (was x) (v a)), othersKept t.balances [v x], supply .add a]
  | some (.burns a x) =>
    [.binop .le (v a) (was x), same (now x) (.binop .sub (was x) (v a)),
     othersKept t.balances [v x], supply .sub a]
  | none => [othersKept t.balances [], kept (.name t.supply)]
where
  now (k : SpecExpr) : SpecExpr := .index (.name t.balances) (v k)
  was (k : SpecExpr) : SpecExpr := .old (.index (.name t.balances) k)
  supply (op : BinOp) (a : SpecExpr) : SpecExpr :=
    same (.name t.supply) (.binop op (.old (.name t.supply)) (v a))
/-- The call a move of an external token owes: `safeTransferFrom(party, this, amount)`
when `inbound`, else `safeTransfer(party, amount)`. It is data: that the body makes this
call is not part of the function's obligation, whose clauses for this token speak only of the
held variable and of the party not being `this`. -/
structure CallOb where (token : ExtToken) (inbound : Bool) (party amount : SpecExpr)
/-- The move that owes the call, with `this` on its other side. -/
def CallOb.op (o : CallOb) : Op :=
  if o.inbound then .moves o.amount o.party (.name "this") else .moves o.amount (.name "this") o.party
/-- What `standard` on a token line assumes. -/
def standard : List ProtocolAssumption := [.standardERC20, .balanceAccounting]
/-- What a move needs assumed: only a receiver depends on there being no fee. -/
def needs (inbound : Bool) : List ProtocolAssumption :=
  standard ++ if inbound then [.noFeeOnTransfer] else []
/-- The call a function owes for its operation on the token, by which side `this` is. -/
def Token.call? (C : Contract) (d : FunDecl) : Token → Option Op → Option CallOb
  | .ext t, some (.moves a x y) => if isThis C d x == isThis C d y then none else
      some ⟨t, isThis C d y, if isThis C d y then x else y, a⟩
  | _, _ => none
/-- What a function owes of the token: its clause, or that nothing changes. A move of an
external token owes too that the other party is not `this`: a move to oneself changes nothing. -/
def Token.ensures (C : Contract) (d : FunDecl) (op : Option Op) : Token → List SpecExpr
  | .own t => t.ensures (atEntry C d) op
  | .ext t => match (Token.ext t).call? C d op with
    | none => [kept (.name t.held)]
    | some c => [differ (atEntry C d c.party) (.name "this"), same (.name t.held) (.binop (if c.inbound then .add else .sub)
        (.old (.name t.held)) (atEntry C d c.amount))]
structure FnSpec where (fn : Name) (spec : FunSpec) (calls : List CallOb)
/-- One specification per public or external function, with no `requires`: every
successful run owes its clauses. -/
def TokenData.specs (C : Contract) (s : TokenData) : List FnSpec :=
  s.fns.filterMap fun f => if f.abi.isNone then none else
    (lookupBy f.fn C.funs).map fun d =>
      ⟨f.fn, { ensures := s.tokens.flatMap fun t => t.ensures C d (f.op? t.name) },
        f.clauses.filterMap fun c => (s.find c.token).bind (·.call? C d c.op)⟩
end Solidity.TokenSpec
