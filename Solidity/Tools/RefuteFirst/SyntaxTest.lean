import Solidity.Tools.RefuteFirst.All
import Solidity.Tools.RefuteFirst.GenTest
import Solidity.Tools.RefuteFirst.SelfTest

/-!
# Planted statements over drawn syntax, the elaborator and tables of obligations

Every generator of `GenSyntax` and `Elab` draws different values, and a planted falsehood is
found over contracts, statements, functions into `ElabM`, callbacks and obligations.
-/

namespace Solidity.Tools.RefuteFirst.SelfTest

open Solidity GenTest

/-- info: [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval [varies RawExpr, varies RawStmt, varies Contract, varies FunDecl, varies LocalTy, varies ElabScope,
  varies FreshNames, varies Var, varies BinOp, varies OFMode, varies LTy, varies ByteSrc, varies AbiKind,
  varies {f : RawExpr → Except String RawExpr // ∀ e e', f e = .ok e' → sizeOf e' ≤ sizeOf e},
  -- the one memo drawn is empty
  !varies CallMemo]

/-- Contracts have up to two functions. -/
def contracts : Prop := ∀ C : Contract, C.funs.length ≤ 1
/-- A drawn statement need not be a block. -/
def blocks : Prop := ∀ s : RawStmt, s.mapBlocks (fun _ => []) = s
/-- True: `lowerReturns` leaves an empty body. -/
def empty : Prop := ∀ r : List String, (lowerReturns r []).toOption.map (·.length) = some 0
/-- Not every statement elaborates to nothing. -/
def elaborated : Prop := ∀ [FreshNames] (C : Contract), elabStmtP C = fun _ => pure []
/-- A callback that never grows an expression can still change it. -/
def callback : Prop := ∀ f : RawExpr → Except String RawExpr,
  (∀ e e', f e = .ok e' → sizeOf e' ≤ sizeOf e) → ∀ e, RawExpr.mapM f e = pure e
/-- One true obligation and one false one, which must be listed. -/
def obligations : List (Fml one []) := [.tt, .not .tt]
def settled : Prop := Taclets.Settled obligations []
def listed : Prop := Taclets.Settled obligations [.not .tt]
/-- An obligation that no candidate decides: a quantifier over memory objects. -/
def undecided : Prop := Taclets.Settled (C := one) [.allocAll (.user "m") (.array (.prim .uint)) .tt] []

/--
info: statement-false contracts
statement-false blocks
no-counterexample empty
statement-false elaborated
statement-false callback
statement-false settled
partly-tested listed
untested undecided
-/
#guard_msgs in
#refute_verdicts contracts blocks empty elaborated callback settled listed undecided

end Solidity.Tools.RefuteFirst.SelfTest
