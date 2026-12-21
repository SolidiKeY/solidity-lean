import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-! Array-index declarations exercise target resolution and both Source refusal guards. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.IndexedDeclaration
open Solidity Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture Source
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def child : Syn .expr := .index (.ident "a") (.some (.lit (.num (.dec 0 0 0))))
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def arrayTy : Syn .typeName := .array (.elem (.int false 8 (by decide))) .none

/-- Source refuses `Missing x = a[0]` when the environment has no such type. -/
theorem unresolved_type : StmtD.inferSimple S (k := .body)
    [("a", .array .storage .bool none)]
    (.declVar (.varDecl (.userType ⟨"Missing", []⟩) none "x") (.some child)) = none := by
  have h := array_head_zero_decl_resolution S [] "a" "x" .storage .bool
    (.userType ⟨"Missing", []⟩) none
  rcases h with ⟨_, refused⟩ | ⟨τ, bad, _⟩
  · exact refused
  · cases bad

/-- Source accepts `uint8[] storage x = a[0]` from `uint8[][] storage a`. -/
theorem accepted_declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("a", .array .storage (.array .storage u8 none) none)]
    (.declVar (.varDecl arrayTy (some .storage) "x") (.some child)) =
    some ⟨[("x", .array .storage u8 none),
      ("a", .array .storage (.array .storage u8 none) none)], d⟩ := by
  have h := array_head_zero_decl_resolution S [] "a" "x" .storage
    (.array .storage u8 none) arrayTy (some .storage)
  rcases h with ⟨bad, _⟩ | ⟨τ, typed, h⟩
  · cases bad
  · have eq : .array .storage u8 none = τ := Option.some.inj typed
    subst τ
    rcases h with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
    · cases bad
    · cases bad
    · exact ⟨d, inferred⟩

/-- Source refuses `uint8 x = a[0]` when `a` contains Boolean elements. -/
theorem conversion_refused : StmtD.inferSimple S (k := .body)
    [("a", .array .storage .bool none)]
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "x") (.some child)) = none := by
  have h := array_head_zero_decl_resolution S [] "a" "x" .storage .bool
    (.elem (.int false 8 (by decide))) none
  rcases h with ⟨bad, _⟩ | ⟨τ, typed, h⟩
  · cases bad
  · have eq : u8 = τ := Option.some.inj typed
    subst τ
    rcases h with ⟨bad, _⟩ | ⟨_, ⟨_, refused⟩ | ⟨bad, _⟩⟩
    · cases bad
    · exact refused
    · cases bad

/-- Source refuses the value-type location in `bool storage x = a[0]`. -/
theorem location_refused : StmtD.inferSimple S (k := .body)
    [("a", .array .storage .bool none)]
    (.declVar (.varDecl (.elem .bool) (some .storage) "x") (.some child)) = none := by
  have h := array_head_zero_decl_resolution S [] "a" "x" .storage .bool
    (.elem .bool) (some .storage)
  rcases h with ⟨bad, _⟩ | ⟨τ, typed, h⟩
  · cases bad
  · have eq : STy.bool = τ := Option.some.inj typed
    subst τ
    rcases h with ⟨_, refused⟩ | ⟨bad, _⟩
    · exact refused
    · cases bad
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.IndexedDeclaration
