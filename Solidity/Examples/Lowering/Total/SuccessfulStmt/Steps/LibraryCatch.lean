import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps.LibraryCatch

/-! Source inference controls only; no external execution agreement is asserted. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps.LibraryCatch
open Source
open Correctness.Lowering.Total.Decode.SuccessfulStmt

private def returns : Syn (.list .param) :=
  .cons (.param (.elem .bool) none (some "first"))
    (.cons (.param (.elem .bool) none (some "second")) .nil)
private def fn : Decl := ⟨.function, "f", some "Lib", false,
  .function (.ident "f") .nil (some .external) none .nil false none returns .none⟩
private def lib : Decl := ⟨.library, "Lib", none, true, .library "Lib" .nil⟩
private def C : Ctx := { env := ⟨[lib, fn]⟩, scope := none, locals := [] }
private def outer : List (String × STy) := [("saved", .bool)]
private def read (s : String) : Syn (.list (.item ⟨false, false⟩)) :=
  .cons (.stmtItem (.simpleStmt (.exprStmt (.ident s)))) .nil
private def stmt (okb cb : Syn (.list (.item ⟨false, false⟩)))
    (catchName : Option String := some "reason") (method : String := "f") :
    Syn (.stmt ⟨false, false⟩) :=
  .tryStmt (.call (.member (.ident "Lib") method) (.positional .nil)) returns
    (.block okb) (.catchSig (some "Error")
      (.param (.elem .string) (some .memory) catchName) .nil (.block cb)) .nil

-- A library qualifier has no implicit receiver argument; an extension receiver does.
example : (C.at outer).libraryArgs (.ident "Lib") .nil = .nil := by rfl
example : (C.at outer).libraryArgs (.ident "saved") .nil =
    .cons (.ident "saved") .nil := by rfl
example : (C.at outer).libraryOverloads (.ident "Lib") "f" [] = [fn] := by rfl

-- Reversal puts the second return binder at index zero. The Error binder is a
-- string, not the bytes local used by other catch forms, and outer locals survive.
example : (C.at ((tryLocals returns.paramNames [.bool, .bool]).reverse ++ outer)).resolve
    "second" = some (.loc 0) := by rfl
example : (C.at ((tryLocals returns.paramNames [.bool, .bool]).reverse ++ outer)).resolve
    "first" = some (.loc 1) := by rfl
example : (Typed.infer (C.at (("reason", .string .memory) :: outer)) (.ident "reason")).map
    (fun p => p.1.same (.string .memory)) = some true := by rfl

#guard (StmtD.inferN 4 C outer (stmt (read "second") (read "reason"))).isSome
#guard (StmtD.inferN 4 C outer (stmt (read "saved") (read "saved"))).isSome
#guard !(StmtD.inferN 4 C outer (stmt (read "reason") (read "reason"))).isSome
#guard !(StmtD.inferN 4 C outer (stmt (read "first") (read "first"))).isSome
#guard !(StmtD.inferN 4 C outer (stmt (read "first") (read "reason") none)).isSome
#guard !(StmtD.inferN 4 C outer (stmt (read "first") (read "reason") (some "reason") "missing")).isSome
-- An ambiguous production overload list cannot select the unique route.
#guard !(StmtD.inferN 4 { C with env := ⟨[lib, fn, fn]⟩ } outer
  (stmt (read "first") (read "reason"))).isSome
#guard !(StmtD.inferN 1 C outer (stmt (read "first") (read "reason"))).isSome

-- Exercise the exported equation with complete concrete predecessor-fuel children.
example : (StmtD.inferN 4 C outer (stmt (read "second") (read "reason"))).isSome = true := by
  have equation := inferN_libraryCatch (C := C) (k := ⟨false, false⟩) (n := 3)
    (L := outer) (c := .ident "Lib") (f := "f") (args := .nil)
    (rets := returns) (okb := read "second") (cb := read "reason") (name := some "reason")
    (ha := rfl) (ho := rfl) (hs := rfl) (hf := rfl) (hb := rfl) (ht := rfl)
    (same := rfl) (hok := rfl) (hcatch := rfl)
  exact congrArg Option.isSome equation

-- Inspect the selected constructor, rather than only testing that inference succeeds.
private def libraryRoute : Bool :=
  match StmtD.inferN 4 C outer (stmt (read "second") (read "reason")) with
  | some ⟨_, .tryLibrary ..⟩ => true
  | _ => false
#guard libraryRoute

example : (StmtD.inferN 4 C outer (stmt (read "second") (read "reason"))).map
    (fun p => p.1.map Prod.fst) = some ["saved"] := by rfl

end Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps.LibraryCatch
