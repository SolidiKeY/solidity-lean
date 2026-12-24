import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.LabelledOld.Rules

/-!
# Named predicates, as read

What a specification with named predicates says, before it is typed: `SpecExpr`
for all it can express, and around it the calls.  `Translate.lean` gives each
its formula, or a `SpecError`.
-/

namespace Solidity.PredicateSpec

open Solidity.LabelledOld (Label)

/-- **A clause with predicate calls.**  Only the connectives a call may stand
under are here; the rest of a clause is an `expr`. -/
inductive Clause where
  /-- A clause without calls; its `\old` reads the entry. -/
  | expr (e : SpecExpr)
  /-- `P(args)`; the `\old` of a two-state `P` is the caller's. -/
  | call (P : String) (args : List SpecExpr)
  | not (φ : Clause)
  | and (φ ψ : Clause)
  | imp (φ ψ : Clause)
  | all (p : PrimTy) (x : String) (φ : Clause)
  deriving Repr, Inhabited

/-- The predicates a clause calls. -/
def Clause.calls : Clause → List String
  | .expr _ => []
  | .call P _ => [P]
  | .not φ | .all _ _ φ => φ.calls
  | .and φ ψ | .imp φ ψ => φ.calls ++ ψ.calls

/-- `predicate` or `twostate predicate`. -/
inductive Kind where
  | one | two
  deriving DecidableEq, Repr

/-- `predicate name(params) { body }`, its parameters of the types a
specification's quantifiers range over. -/
structure PredDecl where
  name : String
  params : List (String × PrimTy)
  kind : Kind := .one
  body : Clause
  deriving Repr

/-- Why a specification has no translation. -/
inductive SpecError where
  | unknownPredicate (P : String)
  | duplicate (P : String)
  /-- A parameter or bound name declared twice or reserved for the obligation. -/
  | badName (x : String)
  | arity (P : String) (want got : Nat)
  | argument (P x msg : String)
  /-- The calls that lead from a predicate back to itself. -/
  | recursive (cycle : List String)
  /-- A two-state predicate where there is only one state. -/
  | oneState (P : String)
  | unknownLabel (L : Label)
  /-- What the compiler of `SpecExpr` says. -/
  | expr (msg : String)
  | inPredicate (P : String) (e : SpecError)
  deriving DecidableEq, Repr

/-- `\old`'s label is written `entry`. -/
def labelText : Label → String
  | .entry => "entry"
  | .named L => L

def SpecError.text : SpecError → String
  | .unknownPredicate P => s!"unknown predicate {P}"
  | .duplicate P => s!"predicate {P} is declared twice"
  | .badName x => s!"the name {x} is already used or reserved"
  | .arity P m n => s!"predicate {P} takes {m} argument(s), not {n}"
  | .argument P x msg => s!"argument {x} of predicate {P}: {msg}"
  | .recursive c => s!"recursive predicate: {" calls ".intercalate c}"
  | .oneState P => s!"two-state predicate {P} is called where there is only one state"
  | .unknownLabel L => s!"unknown label {labelText L}"
  | .expr msg => msg
  | .inPredicate P e => s!"in predicate {P}: {e.text}"

instance : ToString SpecError := ⟨SpecError.text⟩

end Solidity.PredicateSpec
