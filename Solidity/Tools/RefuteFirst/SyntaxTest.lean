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
def memory {Γ : Ctx} : Fml one Γ := .allocAll (.user "m") (.array (.prim .uint)) .tt
def undecided : Prop := Taclets.Settled (C := one) [memory] []
/-- An obligation decided only where two parameters differ, beside one always decided. -/
def twoFlags : Prop := Taclets.Settled (C := one) [.tt, .all (.user "a") .bool (.all (.user "b") .bool
  (.imp (.eq (.pvV .here) (.pvV (.there .here))) memory))] []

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

/--
info: partly-tested Solidity.Tools.RefuteFirst.SelfTest.twoFlags
  ok (evaluated, 2 of 2 cases): Taclets.Settled [Fml.tt, dl{ ∀ bool a; ∀ bool b; b = a → ∀ fresh bytes m; true }] []
    gap: only truth is tested: an obligation with no false state found may have no derivation
    gap: 1 obligations are not decided at every candidate
-/
#guard_msgs in
#refute_first twoFlags

end Solidity.Tools.RefuteFirst.SelfTest
