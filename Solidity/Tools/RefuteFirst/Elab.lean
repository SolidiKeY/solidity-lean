import Solidity.Tools.RefuteFirst.GenSyntax
import Solidity.Tools.RefuteFirst.Statement
import Solidity.Syntax.Elab.Stmt

/-!
# Refute-first: generators for statements about the elaborator

`elabKernelTotal` and its successors equate functions into `ElabM`. With a printer for
elaborated programs and generators for the arguments, `buildTester` runs both sides on a
random contract, scope and argument, and compares how the programs, the state and the errors
print (`Obs`).
-/

namespace Solidity.Tools.RefuteFirst

/-- An elaborated statement, with the names in scope. -/
instance {C : Contract} : Obs (SStmt C) :=
  ⟨fun s => s!"{s.Γ.names.map toString} {s.s.toStr s.Γ.names}"⟩

instance : Arb Var := .ofList [.user "x", .user "y", .fresh "se" 1]
instance : Arb BinOp := .ofList [.add, .sub, .div, .lt, .eqB, .and, .or, .shl, .addW]
instance : Arb OFMode := .ofList [.checking, .ignoring]
instance : Arb LTy := .ofList [.val .uint, .val .bool, .mem (.array (.prim .uint))]
instance : Arb ByteSrc where
  gen _ := oneOf ["x", { d := "x", len? := some (.num 32) }]
  text d := s!"bytes {d.d}{if d.len?.isSome then ", 32 long" else ""}"
instance : Arb AbiKind where
  gen _ := oneOf [.uint 256, .uint 8, .bool, .dyn, .arr (.uint 256), .fixed (.uint 256) 2]
  text
    | .uint n => s!"uint{n}" | .int n => s!"int{n}" | .bool => "bool" | .bytesN n => s!"bytes{n}"
    | .dyn => "bytes" | .arr _ => "array" | .fixed _ n => s!"array of {n}" | .tuple s => s

/-- Callbacks that never grow an expression: the premise of the `RawExpr.mapM` equation
of `ElabKernelHelpers`, which no procedure decides for an arbitrary function. -/
def callbacks : List (String × {f : RawExpr → Except String RawExpr //
    ∀ e e', f e = .ok e' → sizeOf e' ≤ sizeOf e}) := [
  ("return the expression", ⟨.ok, fun e e' h => by cases h; exact Nat.le_refl _⟩),
  ("fail everywhere", ⟨fun _ => .error "stop", fun _ _ h => by cases h⟩),
  ("fail at a call", ⟨fun | .call .. => .error "call" | e => .ok e, fun e e' h => by
    dsimp only at h; split at h
    · cases h
    · cases h; exact Nat.le_refl _⟩),
  ("the left operand of a binary operation", ⟨fun | .binop _ a _ => .ok a | e => .ok e,
    fun e e' h => by
      dsimp only at h; split at h
      · cases h; simp only [RawExpr.binop.sizeOf_spec]; omega
      · cases h; exact Nat.le_refl _⟩)]

instance : Arb {f : RawExpr → Except String RawExpr // ∀ e e', f e = .ok e' → sizeOf e' ≤ sizeOf e} where
  gen _ := do return (← oneOf callbacks).map (·.2)
  text f := match f.1 (.call "f" []), f.1 (.binop .add (.num 1) (.num 2)), f.1 (.num 0) with
    | _, _, .error _ => "callback: fail everywhere"
    | .error _, _, _ => "callback: fail at a call"
    | _, .ok (.num _), _ => "callback: the left operand of a binary operation"
    | _, _, _ => "callback: return the expression"

end Solidity.Tools.RefuteFirst
