import Solidity.Syntax.Raw

/-!
# Ghost declarations, as data

What a contract's author writes of ghost state (`Calculus/GhostState/`), untyped:
ghost fields, ghost locals, ghost assignments, and where they stand in a
function's body.  The runtime statements are the raw ones of the contract and
are not touched: a ghost line stands beside them at a position (`GhostPos`),
so the body without its ghost code is the body.
-/

namespace Solidity.GhostSpec

/-- A ghost type as written: `int` the mathematical integer, `ty T` a type of
the language (`ty (named "int")` is Solidity's `int256`). -/
inductive GhostTy where
  | int
  | ty (T : RawTy)
  | seq (T : GhostTy)
  | map (K : RawTy) (T : GhostTy)
  | pair (S T : GhostTy)
  deriving Repr, Inhabited

/-- `s.length`, `sum(s)`, the map that is `a` everywhere, a pair's parts. -/
inductive GhostFn1 where
  | len | sum | const | fst | snd
  deriving Repr, DecidableEq

/-- `s + [a]`, `s[i]` or `m[k]`, `(a, b)`, an operator. -/
inductive GhostFn2 where
  | snoc | at | pair
  | bin (op : BinOp)
  deriving Repr, DecidableEq

/-- `c ? a : b`, and `m` with `k` set to `a`. -/
inductive GhostFn3 where
  | ite | store
  deriving Repr, DecidableEq

/-- A ghost expression as written.  `raw e` is a Solidity expression over
runtime and ghost variables; the other forms have no Solidity spelling. -/
inductive GhostExpr where
  | raw (e : RawExpr)
  /-- `[]` -/
  | empty
  | app1 (f : GhostFn1) (a : GhostExpr)
  | app2 (f : GhostFn2) (a b : GhostExpr)
  | app3 (f : GhostFn3) (a b c : GhostExpr)
  deriving Repr, Inhabited

/-- A line of ghost code as written. -/
inductive GhostCmd where
  /-- `ghost T x := e;`, `ghost T x;` -/
  | decl (T : GhostTy) (x : String) (init : Option GhostExpr)
  /-- `ghost x := e;` -/
  | assign (x : String) (e : GhostExpr)
  /-- Any other statement marked ghost: always refused, by its name. -/
  | stmt (s : RawStmt)
  deriving Repr, Inhabited

/-- Where a ghost line stands: `inside` descends from the body, each `(i, j)`
into the `j`th block of statement `i` (`if`: then, else; `try`: the success,
`Error`, `Panic` and other clauses; a loop or a block: `0`, its body), and
`before` is the statement of that block it stands before, its length for the
end.  Lines at one position run in the order of the list.

The body is the raw one: `catch (bytes memory b) { … }` is three clauses there
(`Error`, `Panic`, other), each opening with the statement that binds `b`, so a
line of its source needs one line in each, from position `1` on. -/
structure GhostPos where
  inside : List (Nat × Nat) := []
  before : Nat
  deriving Repr, DecidableEq, Inhabited

structure GhostLine where
  pos : GhostPos
  cmd : GhostCmd
  deriving Repr, Inhabited

/-- The ghost code of a contract: its ghost fields, and the ghost lines of its
functions' bodies, by the function's name. -/
structure GhostDecls where
  fields : List (String × GhostTy) := []
  funs : List (Name × List GhostLine) := []
  deriving Repr, Inhabited

/-- What an error is about.  `fn` is the function, `none` the block that is
translated itself. -/
inductive GhostSite where
  /-- The `i`th ghost field. -/
  | field (i : Nat)
  /-- The ghost lines of the function `fn`, as a whole. -/
  | code (fn : Name)
  /-- The `i`th ghost line of `fn`. -/
  | line (fn : Option Name) (i : Nat)
  /-- The `i`th statement of the runtime body of `fn`. -/
  | runtime (fn : Option Name) (i : Nat)
  /-- The runtime code outside the bodies: a modifier, the constructor. -/
  | contract
  deriving Repr, DecidableEq, Inhabited

/-- Why ghost code is refused, and where. -/
structure GhostError where
  site : GhostSite
  msg : String
  deriving Repr, DecidableEq, Inhabited

def GhostSite.toStr : GhostSite → String
  | .field i => s!"ghost field {i + 1}"
  | .code f => s!"ghost code of {f}"
  | .line f i => s!"ghost line {i + 1} of {f.getD "the block"}"
  | .runtime f i => s!"statement {i + 1} of {f.getD "the block"}"
  | .contract => "the contract"

instance : ToString GhostError := ⟨fun e => s!"{e.site.toStr}: {e.msg}"⟩

end Solidity.GhostSpec
