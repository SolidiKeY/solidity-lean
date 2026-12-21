import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps.ExternalCatch

/-! Concrete production-selection and exact-result controls. Shadowing distinguishes
reversed success bindings, outer plain-catch bindings, and bytes-catch bindings.
These checks concern inference only, not lowering or execution. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps.ExternalCatch
open Source
open Correctness.Lowering.Total.Decode.SuccessfulStmt

private def uint : Syn .typeName := .elem (.int false 256 (by decide))
private def params : Syn (.list .param) := .cons (.param (.elem .bool) none none) .nil
private def returns : Syn (.list .param) :=
  .cons (.param (.elem .bool) none (some "shadow"))
    (.cons (.param uint none (some "shadow")) .nil)
private def fn : Decl :=
  { kind := .function, name := "f", scope := some "T", top := false,
    node := .function (.ident "f") params (some .external) none .nil false none
      returns (.some (.block .nil)) }
private def C : Ctx := { env := ⟨[fn]⟩, scope := none, locals := [] }
private def L : List (String × STy) := [("shadow", .bool), ("target", .contract ⟨none, "T"⟩)]
private def rs : List STy := [.bool, .int IntTy.u256]
private def successL := (tryLocals returns.paramNames rs).reverse ++ L
private def body (x : String) : Syn (.list (.item .body)) :=
  .cons (.stmtItem (.simpleStmt (.exprStmt (.ident x)))) .nil
private def args : Syn (.list .expr) := .cons (.ident "shadow") .nil
private def receiver : Typed (C.at L) (.ident "target") (.contract ⟨none, "T"⟩) :=
  .loc (i := 1) rfl rfl
private def arguments : TypedArgs (C.at L) args [.bool] :=
  .cons (.loc (i := 0) rfl rfl) .nil
private def success : ItemsD C successL (body "shadow") successL :=
  .stmt (.expr (.loc (i := 0) (τ := .int IntTy.u256) rfl rfl) rfl) .nil
private def plain : ItemsD C L (body "shadow") L :=
  .stmt (.expr (.loc (i := 0) (τ := .bool) rfl rfl) rfl) .nil
private def bytes (y : Option String) : ItemsD C (catchLocals (some (y.getD "")) L)
    (body (y.getD "")) (catchLocals (some (y.getD "")) L) :=
  .stmt (.expr (.loc (i := 0) (τ := .bytes .memory) (by simp [Ctx.resolve, Ctx.at, Env.resolve, catchLocals, List.idxOf?_cons]) rfl) rfl) .nil

-- All selection premises hold for a real external declaration and a positional argument.
example : extOverloads C.env C.isBase C.mapFree ⟨none, "T"⟩ "f" [.bool] = [fn] := rfl
example : fn.fnSig C.env = some ([.bool], rs) := rfl
example : Typed.infer (C.at successL) (.ident "shadow") =
    some ⟨.int IntTy.u256, .loc (i := 0) rfl rfl⟩ := rfl
example : Typed.infer (C.at (catchLocals none L)) (.ident "shadow") =
    some ⟨.bool, .loc (i := 0) rfl rfl⟩ := rfl
example : Typed.infer (C.at (catchLocals (some "shadow") L)) (.ident "shadow") =
    some ⟨.bytes .memory, .loc (i := 0) rfl rfl⟩ := rfl
example : catchLocals (some ((none : Option String).getD "")) L =
    ("", .bytes .memory) :: L := rfl

-- Full returned derivations, outer locals and exact predecessor fuel are pinned.
example : StmtD.inferN 3 C L
    (.tryStmt (.call (.member (.ident "target") "f") (.positional args)) returns
      (.block (body "shadow")) (.catchPlain (.block (body "shadow"))) .nil) =
    some ⟨L, .tryCall receiver arguments (d := fn) rfl rfl rfl rfl rfl
      success (.plain (body "shadow")) plain⟩ :=
  inferN_tryCall_plain rfl rfl rfl rfl rfl rfl rfl rfl rfl

example : StmtD.inferN 3 C L
    (.tryStmt (.call (.member (.ident "target") "f") (.positional args)) returns
      (.block (body "shadow"))
      (.catchSig none (.param (.elem .bytes) (some .memory) (some "shadow")) .nil
        (.block (body "shadow"))) .nil) =
    some ⟨L, .tryCall receiver arguments (d := fn) rfl rfl rfl rfl rfl
      success (.bytes (some "shadow") (body "shadow")) (bytes (some "shadow"))⟩ :=
  inferN_tryCall_bytes rfl rfl rfl rfl rfl rfl rfl rfl rfl

example : StmtD.inferN 3 C L
    (.tryStmt (.call (.member (.ident "target") "f") (.positional args)) returns
      (.block (body "shadow"))
      (.catchSig none (.param (.elem .bytes) (some .memory) none) .nil
        (.block (body ""))) .nil) =
    some ⟨L, .tryCall receiver arguments (d := fn) rfl rfl rfl rfl rfl
      success (.bytes none (body "")) (bytes none)⟩ :=
  inferN_tryCall_bytes rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps.ExternalCatch
