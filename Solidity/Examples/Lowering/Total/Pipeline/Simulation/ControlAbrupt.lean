import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlAbrupt

/-! Controls for the abrupt-statement executions: literal operands on the
Source side, emitted statements on the target side. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlAbrupt

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlAbrupt
open Solidity.Source

variable {E : Env} {Γ : RCtx} (G : Glob E) (F : Fr) (n : Nat) (x : EMState E Γ)

/-- A passing `require(true)`. -/
example : (evalBuiltin G F (n + 3) .require (.cons (.bool true) .nil) (.tuple [])).run x =
    (.ok RVal.unit, x) :=
  (Src.require_eq G F n none true (.bool true) (b := true) rfl rfl).trans rfl

/-- A failing `require(false)`: empty data. -/
example : (evalBuiltin G F (n + 3) .require (.cons (.bool false) .nil) (.tuple [])).run x =
    (.error (.revert []), x) :=
  (Src.require_eq G F n none true (.bool false) (b := false) rfl rfl).trans rfl

/-- A passing `require(true, "m")`. -/
example (bs : Roadmap.Bytes) :
    (evalBuiltin G F (n + 4) .require (.cons (.bool true) (.cons (.str bs) .nil)) (.tuple [])).run x =
      (.ok RVal.unit, x) :=
  (Src.requireMsg_eq G F n none true (.bool true) (.str bs) (b := true) rfl rfl rfl).trans rfl

/-- A failing `require(false, "m")`: `Error(m)`. -/
example (bs : Roadmap.Bytes) :
    (evalBuiltin G F (n + 4) .require (.cons (.bool false) (.cons (.str bs) .nil)) (.tuple [])).run x =
      (.error (.revert (errorData bs)), x) :=
  Src.requireMsg_fail G F n none true (.bool false) (.str bs) rfl rfl rfl rfl

/-- A failing `assert(false)`: `Panic(0x01)`. -/
example : (evalBuiltin G F (n + 3) .assert (.cons (.bool false) .nil) (.tuple [])).run x =
      (.error (.revert (panicData .assert)), x) ∧ PanicCode.assert.code = 0x01 :=
  ⟨(Src.assert_eq G F n none true (.bool false) (b := false) rfl rfl).trans rfl, rfl⟩

/-- A reverting operand: `require(true, revert())` reverts while reading the
reason, although the condition holds. -/
example (h : Builtin.revert.callTy E.isBase E.mapFree [] = some (.tuple [])) :
    (evalBuiltin G F (n + 6) .require
      (.cons (.bool true) (.cons (.builtin .revert .nil h) .nil)) (.tuple [])).run x =
      (.error (.revert []), x) :=
  Src.requireMsg_msg_operand G F (n + 2) none true (.bool true) _ rfl rfl

/-- A custom-error revert without arguments: the selector, then no words. -/
example {R : List STy} {M : Bool} {k : SCtx} (er : Decl) (h : er.paramTys E = some [])
    (l : Locals E.layout Γ) (lo : Locals E.layout []) (s : St E) :
    (execS G F (n + 2) 0 none (.revertError er h .nil : RStmt E R M k Γ Γ) l).run (lo, s) =
      (.error (.revert (G.selector (sigOf E.layout er.name []) ++ [])), (lo, s)) :=
  Src.revertError_eq G F (n + 1) none true 0 none er h .nil l l lo rfl rfl

section Target
variable {C : Contract} {Γ : Ctx} (t : State C Γ)

/-- The emitted `require`, passing and failing, `assert` and `revert`. -/
example : Stmt.run t (.require (.simple (.bool true))) = .ok ⟨t, List.prefix_refl _⟩ ∧
    Stmt.run t (.require (.simple (.bool false))) = .error .revert ∧
    Stmt.run t (.assert (.simple (.bool false))) = .error .panic ∧
    Stmt.run t (.revert : Stmt C Γ Γ) = .error .revert :=
  ⟨(Tgt.require_eq _ t (v := true) rfl).trans rfl, (Tgt.require_eq _ t (v := false) rfl).trans rfl, (Tgt.assert_eq _ t (v := false) rfl).trans rfl, rfl⟩

/-- The emitted custom-error data, selector first. -/
example (sig : String) : Stmt.run t (.revertData [.sel sig]) =
    .error (THalt.ofData (Semantics.selectorBytes (Semantics.customSelector sig))) := by
  rw [Tgt.revertData_eq _ t (bss := [_]) rfl]; rfl

/-- The self-call `assert(false)` guard halts with `Panic(0x01)`, agreeing with the Source. -/
example : Stmt.run t (.ite (.simple (.bool false)) .nil
      (.cons (.revertData [.bytes (Semantics.encodePanic 1)]) .nil)) =
      .error (THalt.ofData (Semantics.encodePanic 1)) ∧
    Agree.HaltAgrees (panicData .assert) (THalt.ofData (Semantics.encodePanic 1)) :=
  ⟨(Tgt.guard_revertData_fail _ _ t (v := false) rfl rfl (bss := [Semantics.encodePanic 1]) rfl).trans
    (by rw [List.flatten_cons, List.flatten_nil, List.append_nil]), Agree.assert_self⟩

/-- `assume(false)` exhausts; it does not diverge. -/
example : Stmt.run t (.assumeFalse : Stmt C Γ Γ) ≠ .error .diverge := (Tgt.assumeFalse_eq t).2

end Target

/-- The recorded counterexample: a data-less revert for `require(c, "m")`. -/
example : ¬ Agree.HaltAgrees (errorData [0x6d]) .revert := Agree.requireMsg_unretained _

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlAbrupt
